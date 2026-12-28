fn main() {
    let mut ws = sysml_semantics::Workspace::new();
    let a: Vec<String> = std::env::args().skip(1).collect();
    ws.load_dir(std::path::Path::new(&a[0])).unwrap();
    let f = ws.add_file("m.sysml", &std::fs::read_to_string(&a[1]).unwrap());
    ws.resolve_all();
    let ids: Vec<_> = {
        let m = ws.model();
        ws.file_roots(f)
            .iter()
            .flat_map(|&r| m.descendants(r))
            .collect()
    };
    let show = |ws: &mut sysml_semantics::Workspace, t: &str| {
        for &i in &ids {
            let k = ws.model().kind(i);
            let n = ws.qualified_name_of(i);
            if ws.model().name(i).is_none() && !n.contains("S::a") && !n.contains("y") {
                continue;
            }
            let s: Vec<_> = ws
                .supertypes(i)
                .iter()
                .map(|&x| ws.qualified_name_of(x))
                .collect();
            println!("{t} {k:?} {n} :> {s:?}");
        }
    };
    if std::env::var_os("ONLY").is_none() {
        show(&mut ws, "before");
    }
    ws.materialize_implied();
    show(&mut ws, "after ");
}
