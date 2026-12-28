use std::io::BufRead;
fn main() {
    let mut base = sysml_semantics::Workspace::new();
    base.load_dir(std::path::Path::new(&std::env::args().nth(1).unwrap()))
        .unwrap();
    base.resolve_all();
    let rules = std::env::args().nth(2).is_some();
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let p: Vec<&str> = l.splitn(3, '\t').collect();
        let mut ws = base.clone();
        let f = ws.add_file("m.sysml", p[2]);
        ws.resolve_files(&[f]);
        let at = |r: sysml_syntax::TextRange| {
            let (s, e) = (usize::from(r.start()), usize::from(r.end()));
            let from = p[2][..s].char_indices().rev().nth(30).map_or(0, |x| x.0);
            let to = p[2][e..]
                .char_indices()
                .nth(30)
                .map_or(p[2].len(), |x| e + x.0);
            format!("{}>>{}<<{}", &p[2][from..s], &p[2][s..e], &p[2][e..to])
        };
        let mut said = Vec::new();
        for e in ws.file_parse(f).errors() {
            said.push(format!("SYNTAX {} | {}", e.message, at(e.range)));
        }
        for u in ws.unresolved() {
            if u.file == f {
                said.push(format!(
                    "MISS {} {:?} | {}",
                    u.name,
                    ws.wrong_kind_at(f, u.range),
                    at(u.range)
                ));
            }
        }
        if rules && said.is_empty() {
            for v in &ws.check_rules(&[f]).violations {
                said.push(format!(
                    "RULE {} {}",
                    v.rule,
                    ws.qualified_name_of(v.element)
                ));
            }
        }
        println!(
            "== {} {} {}",
            p[0],
            p[1],
            if said.is_empty() { "ok" } else { "" }
        );
        for s in said {
            println!("   {s}");
        }
    }
}
