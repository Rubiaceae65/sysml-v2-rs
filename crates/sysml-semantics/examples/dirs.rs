fn main() {
    let mut ws = sysml_semantics::Workspace::new();
    let mut n = 0;
    for a in std::env::args().skip(1) {
        let p = std::path::Path::new(&a);
        if p.is_dir() {
            n += ws.load_dir(p).unwrap();
        } else {
            ws.add_file(a.clone(), &std::fs::read_to_string(p).unwrap());
            n += 1;
        }
    }
    ws.resolve_all();
    ws.materialize_implied();
    for v in ws.check_rules(&(0..n).collect::<Vec<_>>()).violations {
        println!("{} {}", v.rule, ws.qualified_name_of(v.element));
    }
}
