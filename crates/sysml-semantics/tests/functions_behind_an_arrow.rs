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

/// `select` and `collect` behind an arrow are functions as any other is
/// (`FunctionOperationExpression : InvocationExpression`); the metaclasses of
/// their own are written with a dot, which is syntax and needs no import.
#[test]
fn select_and_collect_are_named_as_any_function_is() {
    let own = "package Own { function select { in x; return y; } }";
    for (import, written, kind, function) in [
        (
            "import ControlFunctions::select;",
            "a->select { in x; x }",
            K::InvocationExpression,
            Some("ControlFunctions::select"),
        ),
        (
            "import ControlFunctions::*;",
            "a->collect { in x; x }",
            K::InvocationExpression,
            Some("ControlFunctions::collect"),
        ),
        (
            "import Own::*;",
            "a->select { in x; x }",
            K::InvocationExpression,
            Some("Own::select"),
        ),
        ("", "a.?{ in x; x }", K::SelectExpression, None),
        ("", "a.{ in x; x }", K::CollectExpression, None),
    ] {
        let mut ws = Workspace::new();
        ws.load_dir(std::path::Path::new("../sysml-stdlib/library"))
            .unwrap();
        ws.add_file("own.kerml", own);
        let text = format!("package P {{ {import} feature a; feature b = {written}; }}");
        let file = ws.add_file("m.kerml", &text);
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
        let model = ws.model();
        let b = model.ids().filter(|&it| model.name(it) == Some("b"));
        let b = b.filter(|&it| ws.qualified_name_of(it) == "P::b").last();
        let value = model.owned(b.unwrap()).iter().copied();
        let value = value
            .flat_map(|it| model.owned(it).to_vec())
            .chain(model.owned(b.unwrap()).to_vec())
            .find(|&it| model.kind(it) == kind);
        let value = value.unwrap_or_else(|| panic!("{text}: no {kind:?}"));
        let named = model.owned(value).iter().copied();
        let named = named.filter(|&it| model.kind(it) == K::Membership);
        let mut named = named.filter_map(|it| match model.maybe(it, "memberElement") {
            Some(Value::Ref(it)) => Some(ws.qualified_name_of(*it)),
            _ => None,
        });
        assert_eq!(named.next().as_deref(), function, "{text}");
        let mut recorded = ws.references().iter().filter(|it| it.file == file);
        let led = recorded.any(|it| Some(ws.qualified_name_of(it.target).as_str()) == function);
        assert_eq!(led, function.is_some(), "{text}: the name leads elsewhere");
    }
}

/// `InstantiatedTypeMember` names the function by a qualified name (KerML
/// 8.2.5.8.2), and no name is in sight that nothing brings there (8.2.3.5).
/// The published models import the two wherever they write them.
#[test]
fn select_and_collect_need_an_import_as_any_function_does() {
    for name in ["exists", "select", "collect"] {
        for (import, missed) in [
            ("", vec![name]),
            ("private import ControlFunctions::*;", vec![]),
        ] {
            let mut ws = Workspace::new();
            ws.load_dir(std::path::Path::new("../sysml-stdlib/library"))
                .unwrap();
            let text =
                format!("package P {{ {import} feature a; feature b = a->{name} {{ in x; x }}; }}");
            ws.add_file("m.kerml", &text);
            ws.resolve_all();
            let found: Vec<&str> = ws.unresolved().iter().map(|it| it.name.as_str()).collect();
            assert_eq!(found, missed, "{text}");
        }
    }
}
