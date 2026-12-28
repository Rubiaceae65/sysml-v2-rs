use std::io::BufRead;
fn main() {
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let text = std::fs::read_to_string(&l).unwrap();
        let d = if l.ends_with(".kerml") {
            sysml_syntax::Dialect::KerML
        } else {
            sysml_syntax::Dialect::SysML
        };
        let p = sysml_syntax::parse_dialect(&text, d);
        for e in p.errors() {
            let at = usize::from(e.range.start());
            let s = text[..at].rfind('\n').map_or(0, |i| i + 1);
            println!(
                "{l}: {} | {}",
                e.message,
                text[s..].lines().next().unwrap_or("").trim()
            );
        }
    }
}
