//! `documentation_of`: the text of a `doc` as a person reads it.

use sysml_semantics::Workspace;

#[test]
fn the_margin_is_one_star_and_a_list_keeps_its_marks() {
    for (written, said) in [
        (
            "/* A list:\n   * * one\n   * * two\n   */",
            "A list:\n* one\n* two",
        ),
        ("/* **Never** this. */", "**Never** this."),
        ("/*\n * One.\n *\n *   Two.\n */", "One.\n\nTwo."),
    ] {
        let mut ws = Workspace::new();
        let file = ws.add_file("m.sysml", &format!("package P {{ doc {written} }}"));
        ws.resolve_all();
        let package = ws.file_roots(file)[0];
        assert_eq!(
            ws.documentation_of(package).as_deref(),
            Some(said),
            "{written}"
        );
    }
}
