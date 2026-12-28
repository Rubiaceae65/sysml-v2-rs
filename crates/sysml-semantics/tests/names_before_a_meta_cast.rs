//! `x meta M` names an element by a membership of the expression itself, whose
//! local namespace is that expression (`MetadataReference`, KerML 8.2.5.8.1;
//! 8.2.3.5.2). On the way out the first namespace with members is the feature
//! that has the value, with all it has from its type.

use sysml_model::{ElementKind, Value};
use sysml_semantics::Workspace;

/// What the name before `meta` leads to where it is recorded as a reference
/// and in the model, for each value in turn.
fn named(text: &str) -> Vec<(String, String)> {
    let mut ws = Workspace::new();
    ws.add_file(
        "Meta.sysml",
        "package Meta { metadata def Kind { ref member; ref owner; } metadata def Sort :> Kind; }",
    );
    let file = ws.add_file("model.sysml", text);
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    let model = ws.model();
    let accesses = ws.file_elements(file).iter().copied();
    let accesses = accesses.filter(|&it| model.kind(it) == ElementKind::MetadataAccessExpression);
    let in_the_model = accesses.map(|access| {
        let mut owned = model.owned(access).iter();
        let named = owned.find_map(|&it| model.maybe(it, "memberElement").and_then(Value::as_id));
        ws.qualified_name_of(named.unwrap())
    });
    let recorded = ws.references().iter().filter(|it| {
        let end = usize::from(it.range.end());
        it.file == file
            && text
                .get(end..)
                .is_some_and(|rest| rest.starts_with(" meta "))
    });
    let mut recorded: Vec<_> = recorded.collect();
    recorded.sort_by_key(|it| it.range.start());
    let recorded = recorded
        .into_iter()
        .map(|it| ws.qualified_name_of(it.target));
    recorded.zip(in_the_model).collect()
}

/// The two agree, and a name the type of the feature has is that one.
#[test]
fn a_name_before_meta_is_read_from_the_feature_outward() {
    let text = "package P {
        private import Meta::*;
        metadata def Mark { ref who : Sort; }
        item def L {
            attribute member; attribute other;
            attribute h { @Mark { who = member meta Kind; } }
            attribute i { @Mark { who = other meta Kind; } }
            attribute j { @Mark { who = L::member meta Kind; } }
        }
    }";
    let expected = ["Meta::Kind::member", "P::L::other", "P::L::member"];
    let expected = expected.map(|it| (it.to_owned(), it.to_owned()));
    assert_eq!(named(text), expected);
}
