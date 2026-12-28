use std::io::BufRead;
fn main() {
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let p: Vec<&str> = l.split('\t').collect();
        let mut ws = sysml_semantics::Workspace::new();
        let f = ws.add_file("m.sysml", p[3]);
        let took = ws.file_parse(f).ok();
        if took != (p[0] == "Y") {
            println!(
                "{} {}: {} [{}]",
                if took { "TAKEN" } else { "REFUSED" },
                p[1],
                p[2],
                ws.file_parse(f)
                    .errors()
                    .first()
                    .map(|e| e.message.clone())
                    .unwrap_or_default()
            );
        }
    }
}
