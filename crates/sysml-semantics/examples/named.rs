use std::io::BufRead;
fn main() {
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let mut ws = sysml_semantics::Workspace::new();
        let f = ws.add_file("m.sysml", &l);
        ws.resolve_all();
        println!("## {l}");
        let m = ws.model();
        fn show(m: &sysml_model::Model, e: sysml_model::ElementId, d: usize) {
            let say = |p: &str| {
                m.maybe(e, p)
                    .map(|v| format!(" {p}={v:?}"))
                    .unwrap_or_default()
            };
            println!(
                "{}{:?}{}{}{}{}{}",
                " ".repeat(d * 2),
                m.kind(e),
                say("declaredName"),
                say("isEnd"),
                say("portionKind"),
                say("isReference"),
                say("isComposite")
            );
            for &c in m.owned(e) {
                show(m, c, d + 1)
            }
        }
        for r in ws.file_roots(f).to_vec() {
            show(m, r, 0)
        }
        for u in ws.unresolved() {
            println!("MISS {}", u.name)
        }
    }
}
