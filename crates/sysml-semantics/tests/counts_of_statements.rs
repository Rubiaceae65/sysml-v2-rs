//! How many there are, in what order and of what type: said of the element a
//! statement writes it of, where one statement declares two. An `accept`
//! declares its payload, a `for` its variable, and a transition the payload
//! of its trigger.

use sysml_model::{ElementId, Model, Value};
use sysml_semantics::Workspace;

/// What is said of an element: its type, the numbers of its multiplicity,
/// and whether it is ordered and unique.
type Said = (Option<String>, Vec<i64>, bool, bool);

fn said(ws: &Workspace, it: ElementId) -> Said {
    let model = ws.model();
    let range = model.maybe(it, "multiplicity").and_then(Value::as_id);
    let numbers = |range: ElementId| -> Vec<i64> {
        let within = model.descendants(range).into_iter();
        within
            .filter_map(|it| match model.maybe(it, "value") {
                Some(Value::Int(number)) => Some(*number),
                _ => None,
            })
            .collect()
    };
    (
        model.type_of(it).map(|of| ws.qualified_name_of(of)),
        range.map(numbers).unwrap_or_default(),
        model.flag(it, "isOrdered"),
        model.maybe(it, "isUnique") != Some(&Value::Bool(false)),
    )
}

fn of(ty: &str, numbers: &[i64], ordered: bool, unique: bool) -> Said {
    let ty = (!ty.is_empty()).then(|| ty.to_string());
    (ty, numbers.to_vec(), ordered, unique)
}

/// The element a statement declares and the one it declares within: the
/// payload of an accept or of a trigger, or the variable of a loop.
fn both(statement: &str) -> (Said, Said) {
    let mut ws = Workspace::new();
    let file = ws.add_file("m.sysml", &format!("item def K; port q; {statement}\n"));
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{statement}");
    let model: &Model = ws.model();
    let holder = *ws.file_roots(file).last().unwrap();
    let is_statement = |it: &ElementId| {
        let kind = model.kind(*it).name();
        ["AcceptActionUsage", "ForLoopActionUsage", "TransitionUsage"].contains(&kind)
    };
    let within = model.descendants(holder);
    let outer = within.into_iter().find(is_statement).expect(statement);
    let accept = match model.maybe(outer, "triggerAction") {
        Some(Value::RefList(trigger)) => trigger[0],
        _ => outer,
    };
    // the variable is the first a loop owns that has a name
    let inner = match model.kind(outer).name() {
        "ForLoopActionUsage" => {
            let mut owned = model.owned(outer).iter().copied();
            owned.find(|&it| model.name(it) == Some("n")).unwrap()
        }
        _ => sysml_model::payload_parameter(model, accept).unwrap(),
    };
    (said(&ws, outer), said(&ws, inner))
}

#[test]
fn each_of_two_declared_in_one_statement_has_its_own() {
    let none = || of("", &[], false, true);
    for (statement, outer, inner) in [
        ("action def A { action a accept g : K [2]; }", none(), of("K", &[2], false, true)),
        ("action def A { action a [7] accept g : K via q; }", of("", &[7], false, true), of("K", &[], false, true)),
        ("action def A { action a [7] ordered accept g : K [2] nonunique via q; }", of("", &[7], true, true), of("K", &[2], false, false)),
        ("action def A { accept g : K [3] ordered; }", none(), of("K", &[3], true, true)),
        ("action def A { for n : K [4] in q { } }", none(), of("K", &[4], false, true)),
        ("action def A { action x [9] for n : K [4] ordered in q { } }", of("", &[9], false, true), of("K", &[4], true, true)),
        ("state def S { entry; then s; state s; transition t [5] first s accept g : K [6] ordered then s; }", of("", &[5], false, true), of("K", &[6], true, true)),
        // a type may be counted without a name, and a name is one only
        // where a type or another relationship follows
        ("action def A { action a accept K [3]; }", none(), of("K", &[3], false, true)),
        ("action def A { action a accept g [3] ordered : K; }", none(), of("K", &[3], true, true)),
    ] {
        assert_eq!(both(statement), (outer, inner), "{statement}");
    }
}

/// `return ref r : K;` declares `r`: `ref` says how it is.
#[test]
fn a_name_behind_how_a_usage_is_is_its_name() {
    for written in [
        "return ref r : K;",
        "return ref r[0..*] { }",
        "subject ref r : K;",
    ] {
        let mut ws = Workspace::new();
        ws.add_file(
            "m.sysml",
            &format!("item def K; case def C {{ {written} }}\n"),
        );
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{written}");
        let model = ws.model();
        let named = model.ids().filter(|&it| model.name(it) == Some("r"));
        assert_eq!(named.count(), 1, "{written}");
    }
}

/// `accept [3] S;` (`PayloadFeature = .. | OwnedMultiplicity OwnedFeatureTyping`), and what is performed, exhibited or
/// satisfied behind a `#M`: the count was in the tree and in no model.
#[test]
fn a_count_before_a_type_and_behind_a_keyword_of_the_model_is_read() {
    use sysml_model::{ElementKind as K, Value};
    for (text, kind) in [
        ("action a accept [3] S;", K::ReferenceUsage),
        ("action def A { accept [3] S via x; }", K::ReferenceUsage),
        (
            "state def B { state s; transition t first s accept [3] S then s; }",
            K::ReferenceUsage,
        ),
        ("action def A { #M perform x [3]; }", K::PerformActionUsage),
        ("action def A { #M event oc [3]; }", K::EventOccurrenceUsage),
        (
            "part def R { #M satisfy rq [3] by p; }",
            K::SatisfyRequirementUsage,
        ),
    ] {
        let mut ws = sysml_semantics::Workspace::new();
        let text = format!(
            "package P {{ metadata def M; item def S; action x; occurrence oc; requirement rq; part p; {text} }}"
        );
        ws.add_file("m.sysml", &text);
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
        let model = ws.model();
        let three = model
            .ids()
            .find(|&it| model.maybe(it, "value") == Some(&Value::Int(3)));
        let range = model
            .owner(three.unwrap_or_else(|| panic!("{text}")))
            .unwrap();
        assert_eq!(model.kind(range), K::MultiplicityRange, "{text}");
        assert_eq!(model.kind(model.owner(range).unwrap()), kind, "{text}");
    }
}
