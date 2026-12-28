//! Every name a declaration gives is the name of an element, with a count
//! behind it or not, and with whatever words stand before the kind.

use sysml_model::{ElementId, ElementKind, Model, Value};

fn named(model: &Model, name: &str) -> ElementId {
    let of = |id: &ElementId| matches!(model.maybe(*id, "declaredName"), Some(Value::String(it)) if it == name);
    let all: Vec<ElementId> = model.ids().filter(of).collect();
    assert_eq!(all.len(), 1, "one element is called `{name}`");
    all[0]
}

fn read(text: &str) -> Model {
    let parse = sysml_syntax::parse(text);
    assert_eq!(parse.errors(), [], "{text}");
    sysml_model::build_model(&parse).0
}

/// `EndUsagePrefix = 'end' ( OwnedCrossFeatureMember )?`, `OwnedCrossFeature :
/// ReferenceUsage = BasicUsagePrefix UsageDeclaration` (SysML 8.2.2.6.2).
#[test]
fn a_cross_feature_keeps_its_name_whatever_the_end_is() {
    for count in ["", " [1]", " : T", " :> t"] {
        for (end, kind) in [
            ("part p", ElementKind::PartUsage),
            ("item p", ElementKind::ItemUsage),
            ("#M part p", ElementKind::PartUsage),
            ("individual part p", ElementKind::PartUsage),
            ("snapshot part p", ElementKind::PartUsage),
            ("individual snapshot part p", ElementKind::PartUsage),
            ("snapshot p", ElementKind::OccurrenceUsage),
            ("perform action p", ElementKind::PerformActionUsage),
            ("exhibit state p", ElementKind::ExhibitStateUsage),
            ("event occurrence p", ElementKind::EventOccurrenceUsage),
        ] {
            let text = format!("connection def C {{ end x{count} {end}; }}");
            let model = read(&text);
            let (p, x) = (named(&model, "p"), named(&model, "x"));
            assert_eq!(model.kind(p), kind, "{text}");
            assert_eq!(model.kind(x), ElementKind::ReferenceUsage, "{text}");
            assert_eq!(model.owner(x), Some(p), "{text}");
            assert_eq!(model.maybe(p, "isEnd"), Some(&Value::Bool(true)), "{text}");
            for of_the_end in ["isIndividual", "portionKind"] {
                let said = model.maybe(x, of_the_end);
                assert!(matches!(said, None | Some(Value::Bool(false))), "{text}");
            }
        }
    }
}

/// `SourceSuccessionMember OccurrenceUsageMember`: what a `then` runs into is
/// declared as it is anywhere else, whatever stands before its kind.
#[test]
fn what_a_then_runs_into_keeps_its_name() {
    for before in ["", "ref ", "private ", "private ref ", "in "] {
        for (which, kind) in [
            ("snapshot s", ElementKind::OccurrenceUsage),
            ("timeslice s", ElementKind::OccurrenceUsage),
            ("individual s", ElementKind::OccurrenceUsage),
            ("individual snapshot s", ElementKind::OccurrenceUsage),
            ("individual snapshot part s", ElementKind::PartUsage),
            ("snapshot occurrence s", ElementKind::OccurrenceUsage),
        ] {
            let declared = |model: &Model| {
                let s = named(model, "s");
                let said = |it: &str| model.maybe(s, it).cloned();
                (
                    model.kind(s),
                    [
                        "isIndividual",
                        "portionKind",
                        "isReference",
                        "isComposite",
                        "direction",
                    ]
                    .map(said),
                )
            };
            let text = format!("action def A {{ then {before}{which} : O; }}");
            let model = read(&text);
            assert_eq!(declared(&model).0, kind, "{text}");
            let alone = read(&format!("action def A {{ {before}{which} : O; }}"));
            assert_eq!(declared(&model), declared(&alone), "{text}");
            // the succession, and nothing beside what is declared
            let of_a = |model: &Model| model.owned(named(model, "A")).len();
            assert_eq!(of_a(&model), of_a(&alone) + 1, "{text}");
        }
    }
}
