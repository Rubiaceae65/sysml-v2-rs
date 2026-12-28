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
