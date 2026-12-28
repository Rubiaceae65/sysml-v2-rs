//! What the notation spells two ways reads as one thing.

use sysml_model::{ElementId, Model};
use sysml_semantics::Workspace;

/// The elements a text makes, with all that is said of them but the text
/// itself.
fn read(text: &str) -> Vec<String> {
    let mut ws = Workspace::new();
    let file = ws.add_file("m.sysml", text);
    ws.resolve_all();
    assert_eq!(ws.file_parse(file).errors(), [], "{text}");
    assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
    fn say(model: &Model, of: ElementId, all: &mut Vec<String>) {
        let said = [
            "declaredName",
            "declaredShortName",
            "type",
            "crossedFeature",
            "annotatedElement",
        ]
        .map(|it| model.maybe(of, it).cloned());
        all.push(format!("{:?} {said:?}", model.kind(of)));
        for &it in model.owned(of) {
            say(model, it, all);
        }
    }
    let mut all = Vec::new();
    for &root in ws.file_roots(file) {
        say(ws.model(), root, &mut all);
    }
    all
}

/// `MetadataUsage = ( '@' | 'metadata' ) MetadataUsageDeclaration` (SysML
/// 8.2.2.27).
#[test]
fn an_at_sign_is_the_word_metadata() {
    for said in [
        "M;",
        "n : M;",
        "n typed by M;",
        "<s> n : M;",
        "<s> n typed by M { doc /* why */ }",
        "n : M about q;",
        "M about q;",
        "n : L::M { v = 1; }",
    ] {
        let of = |word: &str| {
            read(&format!(
                "package P {{ metadata def M {{ attribute v; }} package L {{ alias M for P::M; }} part q; {word}{said} }}"
            ))
        };
        assert_eq!(of("@"), of("metadata "), "{said}");
    }
}

/// `CROSSES = '=>' | 'crosses'` (SysML 8.2.2.1.2, KerML 8.2.2.7).
#[test]
fn the_arrow_is_the_word_crosses() {
    for end in [
        "part p",
        "p",
        "part p : T",
        "part p [1]",
        "x [1] part p",
        "part",
    ] {
        let of = |word: &str| {
            read(&format!(
                "package P {{ part def T {{ part b; }} connection def C {{ end part a : T; end {end} {word} a.b; }} }}"
            ))
        };
        let said = of("=>");
        assert_eq!(said, of("crosses"), "{end}");
        assert!(said.iter().any(|it| it.starts_with("CrossSubsetting")));
    }
}
