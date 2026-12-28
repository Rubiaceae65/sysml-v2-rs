fn main() {
    let library = std::env::args().nth(1).unwrap();
    let mut ws = sysml_semantics::Workspace::new();
    ws.load_dir(std::path::Path::new(&library)).unwrap();
    let t = std::time::Instant::now();
    let s = ws.resolve_all();
    eprintln!(
        "{} resolved, {} not, {:.1} s",
        s.resolved,
        s.unresolved,
        t.elapsed().as_secs_f64()
    );
    for u in ws.unresolved() {
        println!(
            "MISS {} {:?} {}",
            ws.file_name(u.file).rsplit('/').next().unwrap(),
            u.range,
            u.name
        );
    }
    for r in ws.references() {
        println!(
            "{} {:?} {}",
            ws.file_name(r.file).rsplit('/').next().unwrap(),
            r.range,
            ws.qualified_name_of(r.target)
        );
    }
}
