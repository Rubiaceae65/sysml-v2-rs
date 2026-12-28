//! `FunctionOperationExpression = PrimaryArgumentMember '->' InstantiatedTypeMember ...` with
//! `InstantiatedTypeReference : Type = [QualifiedName]` (KerML 1.0, 8.2.5.8.2): what stands behind the arrow may be a path.

use sysml_model::{ElementKind as K, Value};
use sysml_semantics::Workspace;

const LIBRARY: &str = "package F { function f { in x; return y; } package 'in it' { function g { in x; return y; } } }";

#[test]
fn a_path_names_the_function() {
    for (path, name) in [("F::f", "f"), ("F::'in it'::g", "g"), ("'F'::f", "f")] {
        for behind in ["()", "", " F::f"] {
            let mut ws = Workspace::new();
            ws.add_file("lib.kerml", LIBRARY);
            let text = format!("package P {{ feature a; feature b = a->{path}{behind}; }}");
            ws.add_file("m.kerml", &text);
            ws.resolve_all();
            assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
            let model = ws.model();
            let call = model
                .ids()
                .find(|&it| model.kind(it) == K::InvocationExpression);
            let mut owned = model.owned(call.unwrap()).iter().copied();
            let named = owned.find(|&it| model.kind(it) == K::Membership).unwrap();
            let Some(Value::Ref(function)) = model.maybe(named, "memberElement") else {
                panic!("{text}: names nothing");
            };
            assert_eq!(model.name(*function), Some(name), "{text}");
        }
    }
}

#[test]
fn a_path_to_nothing_is_told_whole() {
    let mut ws = Workspace::new();
    ws.add_file("lib.kerml", LIBRARY);
    ws.add_file("m.kerml", "package P { feature a; feature b = a->F::h(); }");
    ws.resolve_all();
    let told = ws.unresolved();
    assert_eq!(told.len(), 1);
    assert_eq!(told[0].name, "F::h");
}

/// `InstantiatedTypeMember = memberElement = InstantiatedTypeReference |
/// OwnedFeatureChainMember` (KerML 8.2.5.8.2): `a->p.f()` invokes what
/// `p.f(a)` does, through a chain it owns.
#[test]
fn a_chain_is_invoked_as_it_is_before_its_arguments() {
    let types = "function G { in x; return y; } classifier D { feature e : D; expr f : G; expr select : G; }";
    for (arrow, call, steps) in [
        ("a->p.f()", "p.f(a)", ["p", "f"].as_slice()),
        ("a->p.e.f()", "p.e.f(a)", &["p", "e", "f"]),
        ("a->P::p.f()", "P::p.f(a)", &["p", "f"]),
        ("a->p.select()", "p.select(a)", &["p", "select"]),
        ("a->p.f { a }", "", &["p", "f"]),
        ("a->p.f G", "", &["p", "f"]),
    ] {
        let read = |value: &str| {
            let mut ws = Workspace::new();
            let text =
                format!("package P {{ {types} feature p : D; feature a; feature b = {value}; }}");
            let file = ws.add_file("m.kerml", &text);
            ws.resolve_all();
            assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
            assert_eq!(ws.file_parse(file).errors(), [], "{text}");
            let model = ws.model();
            let call = model
                .ids()
                .find(|&it| model.kind(it) == K::InvocationExpression)
                .unwrap_or_else(|| panic!("{text}: invokes nothing"));
            let chain = model
                .owned(call)
                .iter()
                .copied()
                .find(|&it| model.owning_member(it));
            let chain = chain.unwrap_or_else(|| panic!("{text}: names nothing"));
            let Some(Value::RefList(steps)) = model.maybe(chain, "chainingFeature") else {
                panic!("{text}: no chain");
            };
            let steps: Vec<_> = steps
                .iter()
                .map(|&it| model.name(it).unwrap().to_string())
                .collect();
            let mut owned: Vec<K> = model.owned(call).iter().map(|&it| model.kind(it)).collect();
            // what is handed over stands before what is invoked
            owned.sort_by_key(|it| format!("{it:?}"));
            (steps, owned)
        };
        let said = read(arrow);
        assert_eq!(said.0, steps, "{arrow}");
        if !call.is_empty() {
            assert_eq!(said, read(call), "{arrow}");
        }
    }
}
