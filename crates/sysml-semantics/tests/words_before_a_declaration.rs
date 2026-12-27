//! A word written before a declaration is said of what it declares, whatever stands between the two; and a declaration
//! is of the kind its production makes, whatever words stand before it.

use sysml_model::{ElementId, ElementKind as K, Role, Value, Vis};
use sysml_semantics::Workspace;

fn read(text: &str) -> Workspace {
    let mut ws = Workspace::new();
    ws.add_file("m.sysml", text);
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
    ws
}

/// The one element of a kind.
fn one(ws: &Workspace, kind: K) -> ElementId {
    let model = ws.model();
    let mut all = model.ids().filter(|&it| model.kind(it) == kind);
    let found = all.next();
    assert!(all.next().is_none(), "more than one {kind:?}");
    found.unwrap_or_else(|| panic!("no {kind:?}"))
}

fn named(ws: &Workspace, name: &str) -> ElementId {
    let model = ws.model();
    let mut all = model.ids().filter(|&it| model.name(it) == Some(name));
    all.next().unwrap_or_else(|| panic!("no `{name}`"))
}

fn says(ws: &Workspace, element: ElementId, feature: &str) -> Option<String> {
    let value = ws.model().maybe(element, feature)?;
    value.as_str().map(str::to_owned)
}

/// `SourceSuccessionMember = 'then' SourceSuccession` says nothing else (SysML 8.2.2.9.3).
#[test]
fn what_stands_behind_then_is_said_of_the_step() {
    let ws = read("action def A { action a; then private abstract derived ref action b; }");
    let (model, b, flow) = (ws.model(), named(&ws, "b"), one(&ws, K::SuccessionAsUsage));
    for flag in ["isAbstract", "isDerived"] {
        assert!(model.flag(b, flag), "{flag}");
        assert!(!model.flag(flow, flag), "{flag}");
    }
    assert!(!model.flag(b, "isComposite"));
    assert!(model.flag(flow, "isComposite"));
    assert_eq!(model.member_visibility(b), Some(Vis::Private));
    assert_eq!(model.member_visibility(flow), None);
    let ws = read("action def A { action a; then in action b; then merge m; }");
    assert_eq!(
        says(&ws, named(&ws, "b"), "direction").as_deref(),
        Some("in")
    );
    let model = ws.model();
    for flow in model
        .ids()
        .filter(|&it| model.kind(it) == K::SuccessionAsUsage)
    {
        assert!(model.flag(flow, "isComposite"));
        assert!(model.maybe(flow, "direction").is_none());
    }
}

/// `ControlNodePrefix`, `ActionNodePrefix`, and `UsagePrefix` before a word that relates (8.2.2.17.3, 8.2.2.17.2,
/// 8.2.2.13).
#[test]
fn a_prefix_does_not_hide_the_kind() {
    for (text, kind) in [
        ("constant merge m;", K::MergeNode),
        ("derived fork m;", K::ForkNode),
        ("abstract first a then b;", K::SuccessionAsUsage),
        ("derived connect a to b;", K::ConnectionUsage),
        ("ref bind a = b;", K::BindingConnectorAsUsage),
        ("abstract allocate a to b;", K::AllocationUsage),
    ] {
        let text = format!("action def A {{ action a; action b; {text} }}");
        let ws = read(&text);
        let made = one(&ws, kind);
        if kind.is_a(K::Connector) {
            let related = ws.model().maybe(made, "relatedFeature");
            let both = Value::RefList(vec![named(&ws, "a"), named(&ws, "b")]);
            assert_eq!(related, Some(&both), "{text}");
        }
    }
}

/// `ExtendedUsage : Usage = UnextendedUsagePrefix UsageExtensionKeyword+ Usage` (8.2.2.27).
#[test]
fn a_usage_of_no_kind_but_a_keyword_of_ones_own_is_a_usage() {
    for prefix in ["", "ref ", "abstract "] {
        let ws = read(&format!(
            "metadata def M; part def P; {prefix}#M x : P; ref y : P; "
        ));
        assert_eq!(ws.model().kind(named(&ws, "x")), K::Usage);
        assert_eq!(ws.model().kind(named(&ws, "y")), K::ReferenceUsage);
    }
}

/// `in for`: the direction is the loop's, and its variable and what it walks are behind the `for`.
#[test]
fn the_direction_of_a_loop_is_not_the_in_of_what_it_walks() {
    let ws = read("action def A { in for n in 1..3 { } }");
    let of = one(&ws, K::ForLoopActionUsage);
    assert_eq!(says(&ws, of, "direction").as_deref(), Some("in"));
    assert_eq!(ws.model().owner(named(&ws, "n")), Some(of));
    one(&ws, K::OperatorExpression);
}

/// `TransitionUsage = 'transition' ( UsageDeclaration 'first' )? FeatureChainMember ...` (8.2.2.18.3): a name stands
/// before a `first` alone, and braces are its body.
#[test]
fn a_transition_without_a_first_names_what_it_leaves() {
    for guard in ["", "if true "] {
        for body in [";", " { }"] {
            let text =
                format!("state def S {{ state s; state t; transition s {guard}then t{body} }}");
            let ws = read(&text);
            let of = one(&ws, K::TransitionUsage);
            assert_eq!(ws.model().name(of), None, "{text}");
            let related = ws.model().maybe(one(&ws, K::Succession), "relatedFeature");
            let both = Value::RefList(vec![named(&ws, "s"), named(&ws, "t")]);
            assert_eq!(related, Some(&both), "{text}");
        }
    }
}

/// `ConnectorEnd = ... ( declaredName = NAME REFERENCES )? OwnedReferenceSubsetting` behind a `then` (8.2.2.17.8).
#[test]
fn a_succession_may_name_the_end_it_runs_to() {
    let ws = read("action def A { action a; action b; action c; then n references b; }");
    let flow = one(&ws, K::SuccessionAsUsage);
    let end = named(&ws, "n");
    assert_eq!(ws.model().owner(end), Some(flow));
    assert_eq!(ws.model().member_role(end), Some(Role::End));
    let both = Value::RefList(vec![named(&ws, "c"), named(&ws, "b")]);
    assert_eq!(ws.model().maybe(flow, "relatedFeature"), Some(&both));
}

/// `MemberPrefix` before a subaction of a state and before a result (8.2.2.18.1, 8.2.2.19).
#[test]
fn a_visibility_stays_with_what_it_stands_before() {
    let ws = read(
        "action w; state def S { private entry w; private do action d; private exit; } \
         calc def C { in x; private x }",
    );
    let model = ws.model();
    for role in [Role::Entry, Role::Do, Role::Exit, Role::Result] {
        let of = model.ids().find(|&it| model.member_role(it) == Some(role));
        let of = of.unwrap_or_else(|| panic!("no {role:?}"));
        assert_eq!(model.member_visibility(of), Some(Vis::Private), "{role:?}");
    }
}

/// `OwnedCrossFeature = BasicUsagePrefix UsageDeclaration` has no word of the end's behind it (8.2.2.6.2).
#[test]
fn a_word_behind_a_cross_feature_is_the_ends() {
    let ws = read("action def A { end x [1] perform action b; }");
    assert_eq!(ws.model().kind(named(&ws, "b")), K::PerformActionUsage);
    assert_eq!(ws.model().kind(named(&ws, "x")), K::ReferenceUsage);
    let ws = read("action def A { end action b if true { } else action { } }");
    let of = named(&ws, "b");
    assert_eq!(ws.model().kind(of), K::IfActionUsage);
    assert!(ws.model().flag(of, "isEnd"));
}

/// What is always there stands where its production has it (8.2.2.12, 8.2.2.9.1).
#[test]
fn what_nobody_writes_stands_in_its_place() {
    let ws =
        read("part def P; port def Q :> P; individual def I :> P; individual part def J :> P;");
    let model = ws.model();
    let kinds = |name: &str| -> Vec<K> {
        let owned = model.owned(named(&ws, name));
        owned.iter().map(|&it| model.kind(it)).collect()
    };
    let general = K::Subclassification;
    assert_eq!(kinds("Q"), [general, K::ConjugatedPortDefinition]);
    assert_eq!(kinds("I"), [general, K::Multiplicity]);
    assert_eq!(kinds("J"), [K::Multiplicity, general]);
}

/// A bare `then b;` behind a state is a transition out of it; behind the `entry` it is a succession (8.2.2.18.1).
#[test]
fn a_then_behind_a_state_is_a_transition() {
    let ws = read(
        "state def S { entry; then a; state a; then b; state b; accept x : S then a; then a; }",
    );
    let model = ws.model();
    let of = |kind| model.ids().filter(move |&it| model.kind(it) == kind);
    assert_eq!(of(K::SuccessionAsUsage).count(), 1);
    assert_eq!(of(K::TransitionUsage).count(), 3);
}

/// `end [1] part :> p;` crosses one, and says nothing of how many the end has (8.2.2.6.2).
#[test]
fn what_stands_before_the_kind_of_an_end_is_its_cross_feature() {
    for end in [
        "end [1] part :> p;",
        "end x [1] part :> p;",
        "end [1] part q;",
    ] {
        let ws = read(&format!("part p; connection def C {{ {end} }}"));
        let model = ws.model();
        let range = one(&ws, K::MultiplicityRange);
        let cross = model.owner(range).unwrap();
        assert_eq!(model.kind(cross), K::ReferenceUsage, "{end}");
        let of = model.owner(cross).unwrap();
        assert_eq!(model.kind(of), K::PartUsage, "{end}");
        assert!(model.flag(of, "isEnd"), "{end}");
    }
}

/// `DefaultInterfaceEnd : PortUsage`, a portion of a control node, and what goes on behind braces (8.2.2.14.1, 8.2.2.17).
#[test]
fn the_kind_is_the_one_of_the_production() {
    let ws = read("port def P; interface def I { end a : P; end ref b : P; }");
    assert_eq!(ws.model().kind(named(&ws, "a")), K::PortUsage);
    assert_eq!(ws.model().kind(named(&ws, "b")), K::ReferenceUsage);
    let ws = read("action def A { timeslice fork f; }");
    assert_eq!(ws.model().kind(named(&ws, "f")), K::ForkNode);
    let ws = read("action def A { ref c; action a for n references c [3] in 1..3 { } }");
    let variable = named(&ws, "n");
    assert_eq!(ws.model().owner(variable), Some(named(&ws, "a")));
    assert_eq!(ws.model().owned(variable).len(), 2);
    let ws = read("action def A { action b; action c; then action terminate { } else b; }");
    one(&ws, K::TransitionUsage);
}

/// `GeneralType : Specialization = general = [QualifiedName] | general += OwnedFeatureChain`, and the operands like it
/// (KerML 8.2.4.1).
#[test]
fn a_dotted_operand_is_a_chain_wherever_one_may_stand() {
    for text in [
        "type T specializes b.f;",
        "type T specializes A unions b.f, A;",
        "type T conjugates b.f;",
        "feature t typed by b.f;",
        "specialization subtype b.f specializes A;",
        "specialization subtype A specializes b.f;",
        "conjugate A conjugates b.f;",
    ] {
        let mut ws = Workspace::new();
        let all = format!("type A specializes A; feature b {{ feature f; }} {text}");
        ws.add_file("m.kerml", &all);
        ws.resolve_all();
        let model = ws.model();
        let steps = model
            .ids()
            .filter(|&it| model.kind(it) == K::FeatureChaining);
        assert_eq!(steps.count(), 2, "{text}");
    }
}

/// `ConnectorEnd = ... ( declaredName = NAME REFERENCES )? ...` before the `to` (KerML 8.2.5.5.1).
#[test]
fn the_first_end_of_a_connector_keeps_its_name() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.kerml",
        "feature a; feature b; connector n references a to b;",
    );
    ws.resolve_all();
    let model = ws.model();
    let of = one(&ws, K::Connector);
    assert_eq!(model.name(of), None);
    let end = named(&ws, "n");
    assert_eq!(
        (model.owner(end), model.flag(end, "isEnd")),
        (Some(of), true)
    );
}
