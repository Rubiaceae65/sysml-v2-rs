use std::io::BufRead;
fn main() {
    let mut base = sysml_semantics::Workspace::new();
    base.load_dir(std::path::Path::new(&std::env::args().nth(1).unwrap()))
        .unwrap();
    base.resolve_all();
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let mut ws = base.clone();
        let f = ws.add_file("m.sysml", &l);
        ws.resolve_files(&[f]);
        println!("## {l}");
        let t = |r: sysml_syntax::TextRange| {
            l[usize::from(r.start())..usize::from(r.end())].to_string()
        };
        for r in ws.references() {
            if r.file == f {
                println!("{} -> {}", t(r.range), ws.qualified_name_of(r.target));
            }
        }
        for u in ws.unresolved() {
            if u.file == f {
                println!("MISS {} {:?}", u.name, ws.wrong_kind_at(f, u.range));
            }
        }
    }
}
