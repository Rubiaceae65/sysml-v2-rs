use std::io::BufRead;
fn main() {
    let mut base = sysml_semantics::Workspace::new();
    base.load_dir(std::path::Path::new(&std::env::args().nth(1).unwrap()))
        .unwrap();
    base.resolve_all();
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let whole = std::env::var_os("WHOLE").is_some();
        let mut ws = if whole {
            let mut w = sysml_semantics::Workspace::new();
            w.load_dir(std::path::Path::new(&std::env::args().nth(1).unwrap()))
                .unwrap();
            w
        } else {
            base.clone()
        };
        let f = ws.add_file("m.sysml", &l);
        if whole {
            ws.resolve_all();
        } else {
            ws.resolve_files(&[f]);
        }
        let miss: Vec<_> = ws.unresolved().iter().map(|u| u.name.clone()).collect();
        let before: Vec<_> = ws
            .check_rules(&[f])
            .violations
            .iter()
            .map(|v| format!("{} {}", v.rule, ws.qualified_name_of(v.element)))
            .collect();
        if std::env::var_os("SKIP").is_none() {
            ws.materialize_implied();
        }
        let all: Vec<usize> = (0..ws.file_count()).collect();
        let _ = &all;
        let after: Vec<_> = ws
            .check_rules(&[f])
            .violations
            .iter()
            .map(|v| format!("{} {}", v.rule, ws.qualified_name_of(v.element)))
            .collect();
        println!(
            "== {}\n   miss {miss:?}\n   before {before:?}\n   after {after:?}",
            &l[..l.len().min(150)]
        );
        if std::env::var_os("DUMP").is_some() {
            let m = ws.model();
            for &r in ws.file_roots(f) {
                fn go(
                    m: &sysml_model::Model,
                    ws: &sysml_semantics::Workspace,
                    id: sysml_model::ElementId,
                    d: usize,
                ) {
                    let to = |k: &str| match m.maybe(id, k) {
                        Some(sysml_model::Value::Ref(t)) => {
                            format!(" {k}->{}", ws.qualified_name_of(*t))
                        }
                        _ => String::new(),
                    };
                    println!(
                        "{}{:?} {}{}{}{}{}{}",
                        "  ".repeat(d),
                        m.kind(id),
                        m.name(id).unwrap_or(""),
                        to("type"),
                        to("redefinedFeature"),
                        to("subsettedFeature"),
                        to("chainingFeature"),
                        if m.flag(id, "isImplied") {
                            " implied"
                        } else {
                            ""
                        }
                    );
                    for &c in m.owned(id) {
                        go(m, ws, c, d + 1)
                    }
                }
                go(m, &ws, r, 0);
            }
        }
    }
}
