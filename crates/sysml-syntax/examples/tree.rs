use std::io::BufRead;
fn main() {
    for l in std::io::stdin().lock().lines().map(Result::unwrap) {
        let p = sysml_syntax::parse(&l);
        println!("## {l}");
        fn show(n: &sysml_syntax::SyntaxNode, d: usize) {
            for c in n.children_with_tokens() {
                match c {
                    rowan::NodeOrToken::Node(n) => {
                        println!("{}{:?}", " ".repeat(d * 2), n.kind());
                        show(&n, d + 1)
                    }
                    rowan::NodeOrToken::Token(t) if !t.text().trim().is_empty() => {
                        println!("{}{:?} {}", " ".repeat(d * 2), t.kind(), t.text())
                    }
                    _ => {}
                }
            }
        }
        show(&p.syntax(), 0);
        for e in p.errors() {
            println!("ERR {e:?}");
        }
    }
}
