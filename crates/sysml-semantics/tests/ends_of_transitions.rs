//! What a transition leads to is one element, whoever is asked: the succession that relates it, and the end that
//! refers to it. The name is looked up where the statement stands, not in the transition, which is an action and
//! inherits a `done` of its own.

use sysml_model::{ElementId, ElementKind, Value};
use sysml_semantics::Workspace;

#[test]
fn a_transition_leads_where_its_succession_does() {
    let texts = [
        "state def L { entry; then a; state a; transition t first a then done; }",
        "state def L { entry; then a; state a; accept K then done; } item def K;",
        "state def L { entry; then a; state a { entry; then b; state b; transition u first b then done; } }",
        "state def L { entry; then a; state a; state z { state y; } transition t first a then z.y; }",
        "action def A { action start_here; action done_here; first start_here then done_here; }",
    ];
    for text in texts {
        let mut workspace = Workspace::new();
        workspace
            .load_dir(std::path::Path::new("../sysml-stdlib/library"))
            .unwrap();
        workspace.add_file("t.sysml", &format!("package Tested {{ {text} }}"));
        workspace.resolve_all();
        let model = workspace.model();
        let mut held = 0;
        for connector in model.ids() {
            if !model.kind(connector).is_a(ElementKind::Succession) || !own(&workspace, connector) {
                continue;
            }
            let Some(related) = model
                .maybe(connector, "relatedFeature")
                .and_then(Value::as_ids)
            else {
                continue;
            };
            let ends = model
                .owned(connector)
                .iter()
                .filter(|it| model.flag(**it, "isEnd"));
            for (end, related) in ends.zip(related) {
                let refers = model
                    .owned(*end)
                    .iter()
                    .find_map(|it| model.maybe(*it, "referencedFeature").and_then(Value::as_id));
                let reaches = match model.maybe(*end, "chainingFeature").and_then(Value::as_ids) {
                    Some(steps) => steps.last().copied(),
                    None => refers,
                };
                assert_eq!(
                    reaches.map(|it| workspace.qualified_name_of(it)),
                    Some(workspace.qualified_name_of(*related)),
                    "{text}"
                );
                held += 1;
            }
        }
        assert!(held > 1, "{text}: {held}");
    }
}

/// Whether an element stands in the package of the test.
fn own(workspace: &Workspace, element: ElementId) -> bool {
    let model = workspace.model();
    let mut at = Some(element);
    while let Some(it) = at {
        if model.maybe(it, "declaredName").and_then(Value::as_str) == Some("Tested") {
            return true;
        }
        at = model.owner(it);
    }
    false
}
