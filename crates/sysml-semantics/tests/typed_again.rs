//! A declaration may say its types in more than one place: `Typings` is one of
//! the `FeatureSpecialization`s it may have any number of (SysML 8.2.2.6.2).

use sysml_semantics::Workspace;

#[test]
fn a_declaration_has_every_type_it_says() {
    for written in [
        ": A, B",
        ": A : B",
        "defined by A defined by B",
        ": A :> f : B",
        ": A [1] : B",
    ] {
        let mut ws = Workspace::new();
        let file = ws.add_file(
            "m.sysml",
            &format!("package P {{ item def A; item def B; item f; item x {written}; }}"),
        );
        ws.resolve_all();
        assert!(ws.file_parse(file).ok(), "{written}");
        assert!(ws.unresolved().is_empty(), "{written}");
        let types: Vec<_> = ws.references().iter().map(|it| it.target).collect();
        let named = |name: &str| {
            let model = ws.model();
            types.iter().any(|&it| model.name(it) == Some(name))
        };
        assert!(named("A") && named("B"), "{written}");
        let model = ws.model();
        let typings = model
            .ids()
            .filter(|&it| model.kind(it) == sysml_model::ElementKind::FeatureTyping)
            .count();
        assert_eq!(typings, 2, "{written}");
    }
}

/// What an `accept` waits for has the type its statement writes, also where the
/// relationships the standard implies are written into the model.
#[test]
fn what_is_accepted_keeps_its_type() {
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");
    for text in [
        "action def S { action a accept s : Sig; attribute y = a.s.x; }",
        "state def S { state a; transition T first a accept s : Sig if s.x == 1 do send s.x to p then a; }",
        "state def S { state b { do send new Sig(T.s.x) to p; } state a; transition T first a accept s : Sig then b; }",
    ] {
        let mut ws = Workspace::new();
        ws.load_dir(std::path::Path::new(library)).unwrap();
        let text = format!("package P {{ attribute def Sig {{ attribute x; }} part p; {text} }}");
        let file = ws.add_file("m.sysml", &text);
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{text}");
        ws.materialize_implied();
        let broken = ws.check_rules(&[file]).violations;
        assert!(broken.is_empty(), "{text}: {broken:?}");
    }
}
