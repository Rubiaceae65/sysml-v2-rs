//! A name that is written is what an element is called, or is looked up, and
//! told where it leads to nothing: whatever stands before it.

use sysml_model::{ElementKind as K, Model};
use sysml_semantics::Workspace;

const AROUND: &str =
    "attribute n; action act; state sta; use case use1; constraint con; requirement req; \
    concern cnc; part a; part b; occurrence occ; metadata def M { attribute v; } rendering rr; ";

fn missed(text: &str) -> Vec<String> {
    let mut ws = Workspace::new();
    let file = ws.add_file("m.sysml", text);
    ws.resolve_all();
    if let Some(told) = ws.file_parse(file).errors().first() {
        return vec![format!("REFUSED {}", told.message)];
    }
    ws.unresolved().iter().map(|it| it.name.clone()).collect()
}

/// Of each text: with a name that is there nothing is told, and with one that
/// is not, that very name is.
#[test]
fn a_name_that_leads_nowhere_is_told_wherever_it_stands() {
    let mut texts: Vec<(String, &str)> = Vec::new();
    for before in [
        "",
        "derived ",
        "abstract ",
        "ref ",
        "end ",
        "in ",
        "individual ",
        "snapshot ",
        "private ",
        "protected ref ",
        "variation ",
        "constant ",
        "end snapshot ",
        "#M ",
        "derived #M ",
    ] {
        for (word, name) in [
            ("perform", "act"),
            ("exhibit", "sta"),
            ("include", "use1"),
            ("assert", "con"),
            ("assert not", "con"),
            ("satisfy", "req"),
            ("event", "occ"),
        ] {
            texts.push((format!("part def X {{ {before}{word} NAME; }}"), name));
        }
    }
    for before in ["", "private ", "protected "] {
        for (word, name) in [
            ("require", "con"),
            ("assume", "con"),
            ("verify", "req"),
            ("frame", "cnc"),
        ] {
            texts.push((
                format!("requirement def X {{ {before}{word} NAME {{ }} }}"),
                name,
            ));
        }
        texts.push((format!("view def X {{ {before}render NAME; }}"), "rr"));
    }
    for (text, name) in [
        (
            "state def X { state s; transition first s do NAME then s; }",
            "act",
        ),
        (
            "state def X { state s; transition first s accept M do NAME then s; }",
            "act",
        ),
        (
            "state def X { state s; transition first s do assign NAME := 1 then s; }",
            "n",
        ),
        (
            "state def X { state s; transition first s do assign n := NAME then s; }",
            "n",
        ),
        ("part def X { @ typed by NAME; }", "M"),
        ("part def X { @ typed by NAME { } }", "M"),
        ("part def X { @M { ref NAME = 1; } }", "v"),
        ("part def X { end timeslice connect NAME to b; }", "a"),
        ("part def X { individual flow f from NAME to b; }", "a"),
        ("part def X { end snapshot allocate a to NAME; }", "b"),
        ("part def X { multiplicity [NAME .. *]; }", "n"),
        ("state def X { exit action send NAME; }", "a"),
        ("action def X { end action accept NAME; }", "M"),
    ] {
        texts.push((text.to_string(), name));
    }
    // what a loop, an `if` or a trigger is handed, with a name of its own or
    // without
    for named in ["", "action l "] {
        for body in ["", "action s "] {
            for node in ["loop", "while true"] {
                texts.push((
                    format!("action def X {{ {named}{node} {body}{{ }} until NAME; }}"),
                    "n",
                ));
            }
            for node in ["while NAME", "if NAME", "for i in NAME"] {
                texts.push((format!("action def X {{ {named}{node} {body}{{ }} }}"), "n"));
            }
        }
    }
    texts.push((
        "calc def F { in x; } part def X { attribute y = F({ NAME < 2 }); }".to_string(),
        "n",
    ));
    let mut wrong = Vec::new();
    for (text, name) in texts {
        let of = |it: &str| {
            missed(&format!(
                "package P {{ {AROUND} {} }}",
                text.replace("NAME", it)
            ))
        };
        let (there, not) = (of(name), of("nope"));
        if !there.is_empty() || not != ["nope"] {
            wrong.push(format!("{text}: {there:?} {not:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What the reader does not know whole it refuses by the name it left out, and
/// does not pass over: no third answer.
#[test]
fn what_is_not_read_is_told() {
    for (text, unread) in [
        ("part def X { end snapshot message a to b; }", "a"),
        (
            "part def X { derived timeslice #M event occurrence e; }",
            "M",
        ),
        ("part def X { end #M include use case u { } }", "M"),
    ] {
        let mut ws = Workspace::new();
        let file = ws.add_file("m.sysml", &format!("package P {{ {AROUND} {text} }}"));
        ws.resolve_all();
        let told: Vec<_> = ws
            .unresolved()
            .iter()
            .filter(|it| it.unread)
            .cloned()
            .collect();
        assert!(told.iter().any(|it| it.name == unread), "{text}: {told:?}");
        let why = ws.wrong_kind_at(file, told[0].range).unwrap();
        assert!(
            why.contains("the text is read and this name is not"),
            "{why}"
        );
    }
}

/// `TransitionAssignmentActionUsage : AssignmentActionUsage` (SysML
/// 8.2.2.18.3): what `do assign` makes in a transition is what it makes alone.
#[test]
fn a_transition_may_assign() {
    let read = |text: &str| {
        let mut ws = Workspace::new();
        ws.add_file(
            "m.sysml",
            &format!("package P {{ attribute n; attribute k; {text} }}"),
        );
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{text}");
        let model = ws.model();
        let assigns = model
            .ids()
            .find(|&it| model.kind(it) == K::AssignmentActionUsage)
            .unwrap();
        fn say(model: &Model, it: sysml_model::ElementId, all: &mut Vec<String>) {
            all.push(format!(
                "{:?} {:?} {:?}",
                model.kind(it),
                model.maybe(it, "memberElement"),
                model.maybe(it, "direction")
            ));
            for &it in model.owned(it) {
                say(model, it, all);
            }
        }
        let mut all = Vec::new();
        say(model, assigns, &mut all);
        let owner = model.owner(assigns).unwrap();
        let has_a_value = model
            .owned(owner)
            .iter()
            .any(|&it| model.kind(it) == K::FeatureValue);
        assert!(!has_a_value, "{text}");
        all
    };
    let alone = read("action def A { assign n := k; }");
    assert_eq!(
        read("state def A { state s; transition first s do assign n := k then s; }"),
        alone
    );
    assert!(alone.iter().any(|it| it.contains("FeatureValue")));
}

/// A second `else arr#(n);` is a statement of its own that says nothing the
/// language has: its names were passed over, and are told now.
#[test]
fn an_else_without_its_if_is_told() {
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");
    let path = sysml_semantics::model_files(std::path::Path::new(library))
        .into_iter()
        .find(|it| it.ends_with("CollectionFunctions.kerml"))
        .unwrap();
    let text = std::fs::read_to_string(&path).unwrap();
    let said = "else arr.elements#(index(arr, n, indexes));";
    assert_eq!(text.matches(said).count(), 1);
    let mut ws = Workspace::new();
    let file = ws.add_file("m.kerml", &text.replace(said, &format!("{said} {said}")));
    ws.resolve_all();
    let of = |it: &&sysml_semantics::Unresolved| it.file == file && it.unread;
    let told: Vec<&str> = ws
        .unresolved()
        .iter()
        .filter(of)
        .map(|it| it.name.as_str())
        .collect();
    assert!(told.contains(&"indexes"), "{told:?}");
}

/// The body a loop is handed is the loop's own, whether it has a name or not.
#[test]
fn a_loop_with_a_name_owns_the_body_it_repeats() {
    for (node, kind) in [
        ("while true", K::WhileLoopActionUsage),
        ("loop", K::WhileLoopActionUsage),
        ("if true", K::IfActionUsage),
        ("for i in n", K::ForLoopActionUsage),
    ] {
        for end in ["", " until true;"] {
            if !end.is_empty() && kind != K::WhileLoopActionUsage {
                continue;
            }
            let of = |named: &str| {
                let mut ws = Workspace::new();
                ws.add_file(
                    "m.sysml",
                    &format!("attribute n; action def X {{ {named}{node} action s {{ }}{end} }}"),
                );
                ws.resolve_all();
                let model: &Model = ws.model();
                let own: Vec<_> = model.ids().filter(|&it| model.kind(it) == kind).collect();
                assert_eq!(own.len(), 1, "{named}{node}{end}");
                model
                    .owned(own[0])
                    .iter()
                    .map(|&it| (model.kind(it), model.name(it).map(str::to_owned)))
                    .collect::<Vec<_>>()
            };
            assert_eq!(of(""), of("action l "), "{node}{end}");
            assert!(of("action l ")
                .iter()
                .any(|it| it.1.as_deref() == Some("s")));
        }
    }
}

/// Of a call to a function that is not there, the function is told, and not
/// the names of what it would have taken.
#[test]
fn the_arguments_of_what_is_not_there_are_not_told() {
    let of = |call: &str| missed(&format!("package P {{ {AROUND} attribute y = {call}; }}"));
    assert_eq!(of("nope(x = 1, z = n)"), ["nope"]);
    assert_eq!(of("nope(x = 1, z = none)"), ["nope", "none"]);
}

/// The `not` of an assertion is the assertion's, whatever stands in front.
#[test]
fn an_assertion_is_negated_behind_any_word() {
    for before in [
        "",
        "end ",
        "derived ",
        "ref ",
        "private ",
        "end derived ref n1 #M ",
    ] {
        for (not, negated) in [("", None), ("not ", Some(true))] {
            let mut ws = Workspace::new();
            let text =
                format!("package P {{ {AROUND} part def X {{ {before}assert {not}con; }} }}");
            let file = ws.add_file("m.sysml", &text);
            ws.resolve_all();
            assert!(
                ws.file_parse(file).ok() && ws.unresolved().is_empty(),
                "{text}"
            );
            let model = ws.model();
            let said: Vec<_> = model
                .ids()
                .filter(|&it| model.kind(it) == K::AssertConstraintUsage)
                .map(|it| model.flag(it, "isNegated"))
                .collect();
            assert_eq!(said, [negated.unwrap_or_default()], "{text}");
        }
    }
}
