//! The model says of a name what the lookup says of it.

use sysml_model::{ElementKind as K, Value};
use sysml_semantics::Workspace;

const LIBRARY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");

/// Of each name in a value that is a reference or a chain: what the model
/// holds, and what was recorded where the name stands.
#[test]
fn a_name_in_a_value_has_one_answer() {
    for (value, expected) in [
        ("num", "P::V::num"),
        ("num#(1)", "P::V::num"),
        ("num#(1) + 1", "P::V::num"),
        ("(num, 1)", "P::V::num"),
        ("f(num)", "P::V::num"),
        ("num.q", "P::V::num"),
        ("if num == 1 ? num else 2", "P::V::num"),
        ("L::num", "P::L::num"),
    ] {
        let mut ws = Workspace::new();
        ws.load_dir(std::path::Path::new(LIBRARY)).unwrap();
        let text = format!(
            "package P {{ calc def f {{ in n; }} attribute def Q {{ attribute q; }}
                attribute def L {{ attribute num : Q; }}
                attribute def V {{ attribute num : Q; attribute x : L = {value}; }} }}"
        );
        let file = ws.add_file("m.sysml", &text);
        ws.resolve_all();
        let model = ws.model();
        let held: Vec<String> = model
            .descendants(ws.file_roots(file)[0])
            .into_iter()
            .filter(|&it| model.kind(it) == K::FeatureReferenceExpression)
            .filter_map(|it| model.maybe(it, "referent").and_then(Value::as_id))
            .map(|it| ws.qualified_name_of(it))
            // the values an `if` evaluates are references of their own
            .filter(|it| !it.contains('?'))
            .collect();
        assert!(
            !held.is_empty() && held.iter().all(|it| it == expected),
            "{value}: {held:?}"
        );
        let named = ws.references().iter().filter(|it| it.file == file);
        let named: Vec<String> = named.map(|it| ws.qualified_name_of(it.target)).collect();
        assert!(named.iter().any(|it| it == expected), "{value}: {named:?}");
    }
}

/// An end of a definition looks its names up as anything else does, and
/// reaches what the definition inherits; `references` on an end of a connector
/// starts outside of it (KerML 8.2.3.5.1).
#[test]
fn an_end_of_a_definition_reaches_what_it_inherits() {
    for (text, expected) in [
        (
            "part a; connection def C { ref part a; } connection def D :> C { end part x; end part y :> a; }",
            "P::C::a",
        ),
        (
            "part a; connection def C { ref part a; end part x; end part y; } connection d : C connect x ::> a to y ::> a;",
            "P::a",
        ),
    ] {
        let mut ws = Workspace::new();
        ws.load_dir(std::path::Path::new(LIBRARY)).unwrap();
        let file = ws.add_file("m.sysml", &format!("package P {{ {text} }}"));
        ws.resolve_all();
        let named = ws.references().iter().filter(|it| it.file == file);
        let last = named.max_by_key(|it| it.range.start()).unwrap();
        assert_eq!(ws.qualified_name_of(last.target), expected, "{text}");
    }
}
