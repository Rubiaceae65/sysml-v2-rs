// kind \t file \t owner's path \t what is named, in the order of the model: every relationship of the libraries that names an
// element by its name, for tools/export-names.py
use sysml_model::{ElementKind as K, Value};
fn main() {
    let mut ws = sysml_semantics::Workspace::new();
    ws.load_dir(std::path::Path::new(&std::env::args().nth(1).unwrap()))
        .unwrap();
    ws.resolve_all();
    let m = ws.model();
    let asked: [(K, &str); 13] = [
        (K::Redefinition, "redefinedFeature"),
        (K::FeatureTyping, "type"),
        (K::ReferenceSubsetting, "referencedFeature"),
        (K::CrossSubsetting, "crossedFeature"),
        (K::Subsetting, "subsettedFeature"),
        (K::Subclassification, "superclassifier"),
        (K::Specialization, "general"),
        (K::FeatureChaining, "chainingFeature"),
        (K::MembershipImport, "importedMembership"),
        (K::NamespaceImport, "importedNamespace"),
        (K::Membership, "memberElement"),
        (K::Conjugation, "originalType"),
        (K::Annotation, "annotatedElement"),
    ];
    for f in 0..ws.file_count() {
        let name = ws.file_name(f).rsplit('/').next().unwrap().to_string();
        for &r in ws.file_roots(f) {
            for id in std::iter::once(r).chain(m.descendants(r)) {
                let kind = m.kind(id);
                if m.flag(id, "isImplied") {
                    continue;
                }
                let Some((_, says)) = asked.iter().find(|it| {
                    if it.0 == K::Membership || it.0 == K::Specialization {
                        kind == it.0
                    } else {
                        kind.is_a(it.0)
                    }
                }) else {
                    continue;
                };
                let to = match m.maybe(id, says) {
                    Some(Value::Ref(to)) => ws.qualified_name_of(*to),
                    Some(Value::RefList(l)) if !l.is_empty() => l
                        .iter()
                        .map(|&t| ws.qualified_name_of(t))
                        .collect::<Vec<_>>()
                        .join(" "),
                    _ => "NONE".into(),
                };
                println!(
                    "{kind:?}\t{name}\t{}\t{to}",
                    ws.qualified_name_of(m.owner(id).unwrap())
                );
            }
        }
    }
}
