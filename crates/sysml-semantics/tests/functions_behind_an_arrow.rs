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
