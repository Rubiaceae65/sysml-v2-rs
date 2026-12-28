//! The AST→model builder must handle every file of the official corpus
//! without panicking.

use sysml_model::build_model;
use sysml_syntax::{parse_dialect, Dialect};

#[test]
fn builds_models_for_the_whole_corpus() {
    let Some(root) = sysml_corpus::vendor() else {
        return;
    };
    let files = sysml_corpus::model_files(&root);
    assert!(!files.is_empty());

    let mut elements = 0usize;
    for path in &files {
        let text = std::fs::read_to_string(path).unwrap();
        let dialect = match path.extension().and_then(|e| e.to_str()) {
            Some("kerml") => Dialect::KerML,
            _ => Dialect::SysML,
        };
        let parse = parse_dialect(&text, dialect);
        let (model, roots) = build_model(&parse);
        assert!(!roots.is_empty(), "no root elements for {}", path.display());
        elements += model.len();
    }
    // the corpus is large; make sure we actually built something substantial
    assert!(elements > 10_000, "only {elements} elements built");
}
