//! What a text says of an end is there when the model is written back as notation: each drawn text is exported, read as a
//! document, written, and read once more, and the two models are the same element by element.

use std::fmt::Write as _;
use std::io::Cursor;

use serde_json::{json, Value};
use sysml_model::{ElementId, ElementKind as K, Model, Value as Held};
use sysml_semantics::Workspace;

fn call(name: &str, arguments: Value) -> Value {
    let line = json!({
        "jsonrpc": "2.0", "id": 1, "method": "tools/call",
        "params": { "name": name, "arguments": arguments },
    });
    let mut server = sysml_cli::mcp::Server::without_library(None);
    let mut out: Vec<u8> = Vec::new();
    let input = format!("{line}\n");
    sysml_cli::mcp::serve(&mut server, Cursor::new(input.as_bytes()), &mut out).unwrap();
    let answer: Value = serde_json::from_slice(&out).unwrap();
    let text = answer["result"]["content"][0]["text"].as_str().unwrap();
    serde_json::from_str(text).unwrap_or_else(|_| panic!("{text}"))
}

/// What is said of an element and of all it owns, a line each; not what is implied, nor the text an expression was kept as.
fn tree(model: &Model, it: ElementId, depth: usize, said: &mut String) {
    let kind = model.kind(it);
    if model.flag(it, "isImplied") || kind == K::TextualRepresentation {
        return;
    }
    write!(said, "{:depth$}{kind:?}", "").unwrap();
    if let Some(name) = model.maybe(it, "declaredName").and_then(Held::as_str) {
        write!(said, " {name}").unwrap();
    }
    for flag in [
        "isEnd",
        "isOrdered",
        "isComposite",
        "isDerived",
        "isAbstract",
    ] {
        if model.flag(it, flag) {
            write!(said, " {flag}").unwrap();
        }
    }
    if model.maybe(it, "isUnique").and_then(Held::as_bool) == Some(false) {
        said.push_str(" nonunique");
    }
    if let Some(Held::Int(number)) = model.maybe(it, "value") {
        write!(said, " {number}").unwrap();
    }
    for leads in [
        "type",
        "subsettedFeature",
        "redefinedFeature",
        "referencedFeature",
        "crossedFeature",
        "chainingFeature",
    ] {
        if let Some(Held::Ref(to)) = model.maybe(it, leads) {
            write!(said, " -> {}", model.name(*to).unwrap_or("?")).unwrap();
        }
    }
    said.push('\n');
    // `of [2] T` and `of T [2]` say one thing: how many comes first here.
    let mut owned = model.owned(it).to_vec();
    owned.sort_by_key(|&it| model.kind(it) != K::MultiplicityRange);
    for child in owned {
        tree(model, child, depth + 1, said);
    }
}

fn packages(file: &str, text: &str) -> Vec<String> {
    let mut ws = Workspace::new();
    let at = ws.add_file(file, text);
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}\n{text}", ws.unresolved());
    let model = ws.model();
    let roots = ws.file_roots(at).iter();
    roots
        .map(|&it| {
            let mut said = String::new();
            tree(model, it, 0, &mut said);
            said
        })
        .collect()
}

fn hold(file: &str, around: &str, texts: &[String]) {
    // A document of more is handed over as a file.
    for some in texts.chunks(24) {
        hold_some(file, around, some);
    }
}

fn hold_some(file: &str, around: &str, texts: &[String]) {
    let mut whole = String::new();
    for (at, text) in texts.iter().enumerate() {
        writeln!(whole, "package P{at} {{ {around} {text} }}").unwrap();
    }
    let document = call("export_json", json!({ "text": whole, "name": file }));
    assert!(document["document"].is_array(), "{document}");
    let read = call("import_json", json!({ "json": document["document"] }));
    assert_eq!(
        read["unwritten"].as_array().map_or(0, Vec::len),
        0,
        "{}",
        read["unwritten"]
    );
    let written = read["sysml"].as_str().unwrap_or_else(|| panic!("{read}"));
    let (before, after) = (packages(file, &whole), packages(file, written));
    assert_eq!(before.len(), after.len());
    let mut wrong = Vec::new();
    for ((text, one), other) in texts.iter().zip(&before).zip(&after) {
        if one != other {
            let name = one.lines().next().unwrap().replace("Package ", "package ");
            let at = written.find(&format!("{name} ")).unwrap();
            let end = written[at..]
                .find("\n}")
                .map_or(written.len(), |it| at + it);
            wrong.push(format!("{text}\n  written {}", &written[at..end]));
        }
    }
    let first = wrong
        .iter()
        .take(12)
        .cloned()
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        wrong.is_empty(),
        "{} of {}\n{first}",
        wrong.len(),
        texts.len()
    );
}

/// An end as a connector names it, each part there or not.
fn drawn(name: &str, target: &str) -> Vec<String> {
    let mut all = Vec::new();
    for count in ["", "[0..3] "] {
        for named in [String::new(), format!("{name} ::> ")] {
            all.push(format!("{count}{named}{target}"));
        }
    }
    all
}

fn pairs(forms: &[&str]) -> Vec<String> {
    let mut all = Vec::new();
    for form in forms {
        for target in ["near", "box.q"] {
            for one in drawn("n", target) {
                for other in drawn("m", "far") {
                    all.push(form.replacen('$', &one, 1).replacen('$', &other, 1));
                }
            }
        }
    }
    all
}

#[test]
fn the_ends_a_connector_names() {
    let parts = "part def D { part q; } part near : D; part far : D; part box : D;";
    let forms = [
        "connection c connect $ to $;",
        "connection c [2] connect $ to $;",
        "connect ($, $, near);",
        "allocation c allocate $ to $;",
        "bind $ = $;",
    ];
    hold("m.sysml", parts, &pairs(&forms));
    let ports = "port def Q; part def D { port q : Q; } port near : Q; port far : Q; part box : D;";
    hold(
        "m.sysml",
        ports,
        &pairs(&["interface c connect $ to $;", "interface $ to $;"]),
    );
    let around =
        "classifier D { feature q : D; } feature near : D; feature far : D; feature box : D;";
    let forms = [
        "connector c from $ to $;",
        "connector c ($, $, near);",
        "binding c of $ = $;",
        "succession c first $ then $;",
    ];
    hold("m.kerml", around, &pairs(&forms));
}

#[test]
fn the_ends_a_step_and_a_transition_run_to() {
    let steps = "action def D { action q; } action near : D; action far : D; action box : D;";
    hold(
        "m.sysml",
        steps,
        &pairs(&["succession c first $ then $;", "first $ then $;"]),
    );
    let mut all = Vec::new();
    for target in ["near", "box.q"] {
        for end in drawn("n", target) {
            all.push(format!(
                "action def A {{ action a; first a; if true then {end}; }}"
            ));
            all.push(format!(
                "state def A {{ state a; transition t first a then {end}; }}"
            ));
            all.push(format!("action def A {{ first near; then {end}; }}"));
        }
    }
    hold("m.sysml", steps, &all);
}

/// The feature between `end` and the declaration of the end is a declaration of its own: a name, a type, how many, in
/// what order.
#[test]
fn an_end_declared_in_a_body() {
    let mut all = Vec::new();
    for cross in [
        "",
        "[0..3]",
        "[1..*] ordered",
        "[*] ordered nonunique",
        "x",
        "x [2]",
        "x [2] : D",
        "x : D",
        "x :> z",
        "x [0..3] ordered :> z",
    ] {
        for own in ["", " [1]"] {
            for (head, refers) in [
                ("connection def C", ""),
                ("connection c", " ::> near"),
                ("allocation def C", ""),
            ] {
                all.push(format!(
                    "{head} {{ end {cross} part a{own} : D{refers}; end part b : D{refers}; }}"
                ));
            }
        }
    }
    let parts = "part def D; part near : D; part z : D;";
    hold("m.sysml", parts, &all);
}

#[test]
fn what_a_flow_carries() {
    let parts = "part def D { attribute q : T; } attribute def T; part near : D; part far : D;";
    let mut all = Vec::new();
    for payload in [
        "T",
        "T [2]",
        "[2] T",
        "p : T",
        "p : T [2]",
        "p [2] : T",
        "p : T [2] ordered",
    ] {
        for lead in ["flow f", "succession flow f", "message f", "flow f [5]"] {
            all.push(format!("{lead} of {payload} from near.q to far.q;"));
        }
    }
    hold("m.sysml", parts, &all);
}
