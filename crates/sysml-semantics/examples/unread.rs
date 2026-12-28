use std::io::BufRead;
use sysml_model::Value;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (share, of): (usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let mut base = sysml_semantics::Workspace::new();
    base.load_dir(std::path::Path::new(&a[0])).unwrap();
    base.load_dir(std::path::Path::new(&a[1])).unwrap();
    base.resolve_all();
    let say = |ws: &sysml_semantics::Workspace, file: usize| {
        if !ws.file_parse(file).ok() {
            return;
        }
        let mut at: Vec<(usize, usize)> = ws
            .references()
            .iter()
            .filter(|r| r.file == file)
            .map(|r| (r.range.start().into(), r.range.end().into()))
            .chain(
                ws.unresolved()
                    .iter()
                    .filter(|r| r.file == file)
                    .map(|r| (r.range.start().into(), r.range.end().into())),
            )
            .collect();
        at.sort();
        let mut called: std::collections::HashMap<String, usize> = Default::default();
        for e in ws
            .file_roots(file)
            .iter()
            .flat_map(|&r| ws.model().descendants(r).into_iter().chain([r]))
        {
            for p in [
                "declaredName",
                "declaredShortName",
                "memberName",
                "memberShortName",
            ] {
                if let Some(n) = ws.model().maybe(e, p).and_then(Value::as_str) {
                    *called.entry(n.to_string()).or_default() += 1;
                }
            }
        }
        for t in ws
            .file_parse(file)
            .syntax()
            .descendants_with_tokens()
            .filter_map(|t| t.into_token())
        {
            if !matches!(
                format!("{:?}", t.kind()).as_str(),
                "IDENT" | "UNRESTRICTED_NAME"
            ) {
                continue;
            }
            let (s, e): (usize, usize) =
                (t.text_range().start().into(), t.text_range().end().into());
            if at.iter().any(|r| r.0 <= s && e <= r.1) {
                continue;
            }
            let n = sysml_syntax::unquote(t.text());
            match called.get_mut(&n) {
                Some(c) if *c > 0 => *c -= 1,
                _ => {
                    let parent = t.parent().unwrap();
                    println!(
                        "{} {} {:?}<{:?} | {}",
                        ws.file_name(file),
                        t.text(),
                        parent.kind(),
                        parent.parent().map(|p| p.kind()),
                        parent
                            .parent()
                            .unwrap_or(parent)
                            .text()
                            .to_string()
                            .split_whitespace()
                            .collect::<Vec<_>>()
                            .join(" ")
                            .chars()
                            .take(110)
                            .collect::<String>()
                    )
                }
            }
        }
    };
    if share == 0 {
        for f in 0..base.file_count() {
            say(&base, f);
        }
    }
    for (at, path) in std::io::stdin()
        .lock()
        .lines()
        .map(Result::unwrap)
        .enumerate()
    {
        if at % of != share {
            continue;
        }
        let p = std::path::Path::new(&path);
        let files = if p.is_dir() {
            sysml_semantics::model_files(p)
        } else {
            vec![p.to_path_buf()]
        };
        let mut ws = base.clone();
        let mine: Vec<usize> = files
            .iter()
            .map(|f| {
                ws.add_file(
                    f.display().to_string(),
                    &std::fs::read_to_string(f).unwrap(),
                )
            })
            .collect();
        ws.resolve_files(&mine);
        for f in mine {
            say(&ws, f);
        }
    }
}
