//! What a statement declares relates to what it says it relates to: the
//! payload of an `accept`, the variable of a `for`, a transition and an
//! action node, none of which is written as a usage of its own.

use sysml_model::{ElementId, ElementKind, Value};
use sysml_semantics::Workspace;

const DESK: &str = "item def Placed { attribute n; }\n\
    item def Put :> Placed;\n\
    state def Tray {\n\
      entry action begins accept put : Placed; then lying;\n\
      state lying;\n\
      transition t first lying accept k : Placed then lying;\n\
    }\n";

/// The redefinitions and subsettings somebody wrote on `feature`, each by
/// its kind and what it names.
fn relates(ws: &Workspace, feature: ElementId) -> Vec<(ElementKind, String)> {
    let model = ws.model();
    let owned = model.owned(feature).iter().copied();
    owned
        .filter(|&it| !model.flag(it, "isImplied"))
        .filter_map(|it| {
            let to = match model.kind(it) {
                ElementKind::Redefinition => "redefinedFeature",
                ElementKind::Subsetting => "subsettedFeature",
                _ => return None,
            };
            let to = model.maybe(it, to).and_then(Value::as_id)?;
            Some((model.kind(it), ws.qualified_name_of(to)))
        })
        .collect()
}

fn named(ws: &Workspace, name: &str) -> ElementId {
    let model = ws.model();
    let mut all = model.ids();
    all.find(|&it| ws.qualified_name_of(it) == name)
        .unwrap_or_else(|| panic!("no `{name}`"))
}

#[test]
fn a_payload_a_transition_and_an_action_node_redefine_what_they_name() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        &format!(
            "{DESK}state def Special :> Tray {{\n\
               entry action starts :>> begins accept placed :>> put : Put; then resting;\n\
               state resting;\n\
               transition u :>> t first resting accept r :> Tray::t::k : Put then resting;\n\
             }}\n"
        ),
    );
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    let redefines = |of: &str, to: &str| {
        let said = relates(&ws, named(&ws, of));
        assert_eq!(said, [(ElementKind::Redefinition, to.to_string())], "{of}");
    };
    redefines("Special::starts", "Tray::begins");
    redefines("Special::starts::placed", "Tray::begins::put");
    redefines("Special::u", "Tray::t");
    let model = ws.model();
    let Some(Value::RefList(trigger)) = model.maybe(named(&ws, "Special::u"), "triggerAction")
    else {
        panic!("no trigger")
    };
    let payload = sysml_model::payload_parameter(model, trigger[0]).unwrap();
    // `k` of a transition is its parameter that takes what its trigger
    // accepted (`TransitionUsage::namingFeature`). The one of `u` stands at
    // its place and is called `r`, so the other has to be named whole
    let [subsetting] = model
        .owned(payload)
        .iter()
        .copied()
        .filter(|&it| model.kind(it) == ElementKind::Subsetting)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one subsetting")
    };
    let to = model.maybe(subsetting, "subsettedFeature");
    let to = to.and_then(Value::as_id).unwrap();
    assert_eq!(model.owner(to), Some(named(&ws, "Tray::t")));
}

#[test]
fn a_name_of_nothing_is_told_wherever_a_statement_writes_it() {
    for statement in [
        "state def S { entry accept s :>> nowhere : Put; then a; state a; }",
        "state def S { entry accept :>> nowhere; then a; state a; }",
        "state def S { entry action s :>> nowhere accept Put; then a; state a; }",
        "state def S { entry; then a; state a; transition t :>> nowhere first a then a; }",
        "state def S { entry; then a; state a; transition t : nowhere first a then a; }",
        "state def S { entry; then a; state a; transition t first a accept s :> nowhere : Put then a; }",
        "action def A { action w accept s :> nowhere : Put; }",
        "action def A { for i : Put :> nowhere in (1, 2) { } }",
        "action def A { merge m :> nowhere; }",
    ] {
        let mut ws = Workspace::new();
        ws.add_file("m.sysml", &format!("{DESK}{statement}\n"));
        ws.resolve_all();
        let missed: Vec<_> = ws.unresolved().iter().map(|it| it.name.clone()).collect();
        assert_eq!(missed, ["nowhere"], "{statement}");
    }
}

/// `entry` and `do` without a name in a general and in a special are two
/// actions, and neither inherits what the other declares: the payload of the
/// one has no name in the other.
#[test]
fn a_nameless_entry_has_nothing_of_another() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "item def Put; state def T { entry accept put : Put; then a; state a; }\n\
         state def S :> T { entry accept placed :>> put : Put; then b; state b; }\n",
    );
    ws.resolve_all();
    let missed: Vec<_> = ws.unresolved().iter().map(|it| it.name.clone()).collect();
    assert_eq!(missed, ["put"]);
}
