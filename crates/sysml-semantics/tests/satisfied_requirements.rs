//! `SatisfyRequirementUsage = OccurrenceUsagePrefix 'assert' 'not'? 'satisfy'
//! ( OwnedReferenceSubsetting .. | 'requirement' UsageDeclaration ) ..`
//! (SysML 8.2.2.21.2); 7.21.4 writes the same without `assert`.

use sysml_model::{ElementKind, Value};
use sysml_semantics::Workspace;

/// Of the one satisfy usage a text has: its name, whether it is negated, what
/// it refers to and what type it has.
fn satisfied(written: &str) -> (Option<String>, bool, Vec<String>) {
    let mut ws = Workspace::new();
    let file = ws.add_file(
        "model.sysml",
        &format!(
            "package P {{ requirement def R; requirement r : R; part p; part def H {{ {written} }} }}"
        ),
    );
    ws.resolve_all();
    assert!(ws.file_parse(file).errors().is_empty(), "{written}");
    assert!(ws.unresolved().is_empty(), "{written}");
    let model = ws.model();
    let elements = ws.file_elements(file);
    let of = |kind| {
        let mut of = elements
            .iter()
            .copied()
            .filter(move |&it| model.kind(it) == kind);
        (of.next(), of.next())
    };
    let (Some(usage), None) = of(ElementKind::SatisfyRequirementUsage) else {
        panic!("{written}: not one satisfy usage");
    };
    let named = model.name(usage).map(str::to_owned);
    let negated = model.flag(usage, "isNegated");
    let supers = model.owned(usage).iter().filter_map(|&it| {
        let to = match model.kind(it) {
            ElementKind::ReferenceSubsetting => "referencedFeature",
            ElementKind::FeatureTyping => "type",
            _ => return None,
        };
        let to = model.maybe(it, to).and_then(Value::as_id)?;
        Some(ws.qualified_name_of(to))
    });
    (named, negated, supers.collect())
}

/// With `assert` and without, a satisfy usage is the same element.
#[test]
fn a_satisfy_usage_may_be_asserted() {
    for (rest, named, refers) in [
        ("satisfy requirement q : R by p;", Some("q"), "P::R"),
        ("satisfy requirement q : R { }", Some("q"), "P::R"),
        ("satisfy requirement : R by p;", None, "P::R"),
        ("satisfy r by p;", None, "P::r"),
        ("satisfy r;", None, "P::r"),
    ] {
        for negated in [false, true] {
            let not = if negated { "not " } else { "" };
            let expected = (named.map(str::to_owned), negated, vec![refers.to_owned()]);
            for lead in ["", "assert "] {
                let written = format!("{lead}{not}{rest}");
                let mut found = satisfied(&written);
                if named.is_none() {
                    found.0 = None;
                }
                assert_eq!(found, expected, "{written}");
            }
        }
    }
}
