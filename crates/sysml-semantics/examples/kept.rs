//! kept <library> <kit's library> <share> <of>: every kept model on stdin (one path a line, a file or a directory), its references.
use std::io::BufRead;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let (share, of): (usize, usize) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let mut base = sysml_semantics::Workspace::new();
    base.load_dir(std::path::Path::new(&a[0])).unwrap();
    base.load_dir(std::path::Path::new(&a[1])).unwrap();
    base.resolve_all();
    if share == 0 {
        for u in base.unresolved() {
            println!("{} {:?} MISS {}", base.file_name(u.file), u.range, u.name);
        }
        for r in base.references() {
            if base.file_name(r.file).contains("Modelwright") {
                println!(
                    "{} {:?} {}",
                    base.file_name(r.file),
                    r.range,
                    base.qualified_name_of(r.target)
                );
            }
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
        for u in ws.unresolved() {
            if mine.contains(&u.file) {
                println!("{} {:?} MISS {}", ws.file_name(u.file), u.range, u.name);
            }
        }
        for r in ws.references() {
            if mine.contains(&r.file) {
                println!(
                    "{} {:?} {}",
                    ws.file_name(r.file),
                    r.range,
                    ws.qualified_name_of(r.target)
                );
            }
        }
    }
}
