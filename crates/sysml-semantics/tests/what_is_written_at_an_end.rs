//! Every way the two notations write an end, drawn, and held to what the text says of it: how many go with one at the
//! other ends (`OwnedCrossMultiplicity`, `OwnedCrossFeature`), the name it is given, what it refers to, how many it is
//! itself; and of the connector that it has no count but its own. KerML 1.0, 8.2.5.5; SysML 2.0, 8.2.2.6.2, 8.2.2.13 to
//! 8.2.2.18.

use std::fmt::Write as _;

use sysml_model::{ElementId, ElementKind as K, Model, Value};
use sysml_semantics::Workspace;

/// What is asked of an end: its cross multiplicity, its name, what it refers to step by step, and its own multiplicity.
type End = [String; 4];

fn end(cross: &str, name: &str, reached: &str, own: &str) -> End {
    [cross, name, reached, own].map(String::from)
}

/// The bounds of the multiplicity an element owns, `0..3`.
fn count(model: &Model, of: ElementId) -> String {
    let mut owned = model.owned(of).iter().copied();
    let Some(range) = owned.find(|&it| model.kind(it) == K::MultiplicityRange) else {
        return String::new();
    };
    let bound = |&it: &ElementId| match model.maybe(it, "value") {
        Some(Value::Int(n)) => n.to_string(),
        _ => String::from("*"),
    };
    let bounds = model
        .owned(range)
        .iter()
        .filter(|&&it| matches!(model.kind(it), K::LiteralInteger | K::LiteralInfinity));
    bounds.map(bound).collect::<Vec<_>>().join("..")
}

fn called(model: &Model, it: ElementId) -> String {
    let said = model.maybe(it, "declaredName").and_then(Value::as_str);
    said.unwrap_or_default().to_owned()
}

fn ends(model: &Model, connector: ElementId) -> Vec<End> {
    let owned = model.owned(connector).iter().copied();
    owned
        .filter(|&it| model.flag(it, "isEnd"))
        .map(|it| {
            let cross = sysml_model::owned_cross_feature(model, it);
            let reached = sysml_model::end_reaches(model, it);
            let steps: Vec<String> = reached.into_iter().map(|it| called(model, it)).collect();
            [
                cross.map(|it| count(model, it)).unwrap_or_default(),
                called(model, it),
                steps.join("."),
                count(model, it),
            ]
        })
        .collect()
}

/// One text, the kind of connector it states, that connector's own multiplicity, and its ends.
struct Said {
    text: String,
    kind: K,
    own: &'static str,
    ends: Vec<End>,
}

/// Each text in a package of its own, all read together.
fn hold(file: &str, around: &str, all: &[Said]) {
    let mut text = String::new();
    for (at, said) in all.iter().enumerate() {
        writeln!(text, "package P{at} {{ {around} {} }}", said.text).unwrap();
    }
    let parsed = sysml_syntax::parse_dialect(&text, sysml_syntax::Dialect::from_path(file));
    let errors: Vec<String> = parsed
        .errors()
        .iter()
        .map(|it| {
            let line = text[..usize::from(it.range.start())].matches('\n').count();
            format!("{}: {}", all[line].text, it.message)
        })
        .collect();
    assert!(errors.is_empty(), "{}", errors.join("\n"));
    let mut ws = Workspace::new();
    let read = ws.add_file(file, &text);
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    // Both ends are related, whichever of them has a name.
    let mut wrong: Vec<String> = ws
        .check_rules(&[read])
        .violations
        .iter()
        .filter(|it| it.rule.contains("Connector"))
        .map(|it| format!("{} {:?}", it.rule, ws.element_place(it.element)))
        .collect();
    let model = ws.model();
    for (at, said) in all.iter().enumerate() {
        let package = model
            .ids()
            .find(|&it| model.kind(it) == K::Package && model.name(it) == Some(&format!("P{at}")))
            .unwrap();
        let mut below = vec![package];
        let mut found = None;
        while let Some(it) = below.pop() {
            if model.kind(it) == said.kind {
                found = Some(it);
                break;
            }
            below.extend(model.owned(it));
        }
        let Some(connector) = found else {
            wrong.push(format!("{}: no {:?}", said.text, said.kind));
            continue;
        };
        let got = (count(model, connector), ends(model, connector));
        if got != (said.own.to_owned(), said.ends.clone()) {
            wrong.push(format!("{}: {got:?}", said.text));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        all.len(),
        wrong.join("\n")
    );
}

/// `ConnectorEnd = OwnedCrossMultiplicityMember? ( NAME REFERENCES )? OwnedReferenceSubsetting`, each part there or not.
fn drawn(target: &str) -> Vec<(String, End)> {
    let mut all = Vec::new();
    for cross in ["", "0..3"] {
        for name in ["", "n"] {
            for by in ["::>", "references"] {
                let mut text = String::new();
                if !cross.is_empty() {
                    write!(text, "[{cross}] ").unwrap();
                }
                if !name.is_empty() {
                    write!(text, "{name} {by} ").unwrap();
                } else if by == "references" {
                    continue;
                }
                text.push_str(target);
                all.push((text, end(cross, name, target, "1..1")));
            }
        }
    }
    all
}

fn pairs(forms: &[(&str, &'static str)], kind: K) -> Vec<Said> {
    let mut all = Vec::new();
    for (form, own) in forms {
        for target in ["near", "box.q"] {
            for (one, first) in drawn(target) {
                for (other, second) in drawn("far") {
                    let other = other.replace("n ", "m ");
                    let mut second = second.clone();
                    if second[1] == "n" {
                        second[1] = String::from("m");
                    }
                    all.push(Said {
                        text: form.replacen('$', &one, 1).replacen('$', &other, 1),
                        kind,
                        own,
                        ends: vec![first.clone(), second],
                    });
                }
            }
        }
    }
    all
}

const PARTS: &str = "part def D { part q; } part near : D; part far : D; part box : D;";

#[test]
fn the_ends_a_sysml_connector_names() {
    let forms = [
        ("connection c connect $ to $;", ""),
        ("connection c [2..5] connect $ to $;", "2..5"),
        ("connection connect $ to $;", ""),
        ("connect $ to $;", ""),
        ("connection c connect ($, $);", ""),
        ("connect ($, $);", ""),
    ];
    hold("m.sysml", PARTS, &pairs(&forms, K::ConnectionUsage));
    let forms = [
        ("allocation c allocate $ to $;", ""),
        ("allocation allocate $ to $;", ""),
        ("allocate $ to $;", ""),
        ("allocation c allocate ($, $);", ""),
    ];
    hold("m.sysml", PARTS, &pairs(&forms, K::AllocationUsage));
    let forms = [
        ("binding c bind $ = $;", ""),
        ("binding c [2..5] bind $ = $;", "2..5"),
        ("binding bind $ = $;", ""),
        ("bind $ = $;", ""),
    ];
    hold("m.sysml", PARTS, &pairs(&forms, K::BindingConnectorAsUsage));
}

#[test]
fn the_ends_an_interface_and_a_succession_name() {
    let ports = "port def Q; part def D { port q : Q; } port near : Q; port far : Q; part box : D;";
    let forms = [
        ("interface c connect $ to $;", ""),
        ("interface connect $ to $;", ""),
        ("interface $ to $;", ""),
        ("interface c connect ($, $);", ""),
        ("interface ($, $);", ""),
    ];
    hold("m.sysml", ports, &pairs(&forms, K::InterfaceUsage));
    let steps = "action def D { action q; } action near : D; action far : D; action box : D;";
    let forms = [
        ("succession c first $ then $;", ""),
        ("succession c [2..5] first $ then $;", "2..5"),
        ("first $ then $;", ""),
    ];
    hold("m.sysml", steps, &pairs(&forms, K::SuccessionAsUsage));
}

#[test]
fn the_ends_a_kerml_connector_names() {
    let around =
        "classifier D { feature q : D; } feature near : D; feature far : D; feature box : D;";
    let forms = [
        ("connector c from $ to $;", ""),
        ("connector c [2..5] from $ to $;", "2..5"),
        ("connector from $ to $;", ""),
        ("connector $ to $;", ""),
        ("connector all $ to $;", ""),
        ("connector c ($, $);", ""),
        ("connector ($, $);", ""),
    ];
    hold("m.kerml", around, &pairs(&forms, K::Connector));
    let forms = [
        ("binding c of $ = $;", ""),
        ("binding of $ = $;", ""),
        ("binding $ = $;", ""),
    ];
    hold("m.kerml", around, &pairs(&forms, K::BindingConnector));
    let forms = [
        ("succession c first $ then $;", ""),
        ("succession first $ then $;", ""),
        ("succession $ then $;", ""),
    ];
    hold("m.kerml", around, &pairs(&forms, K::Succession));
}

/// `TransitionSuccession = EmptyEndMember ConnectorEndMember`: what a guarded `then`, an `else` and a transition run to
/// is an end like any other, and the count before it is not the transition's.
#[test]
fn the_end_a_transition_runs_to() {
    for (around, form) in [
        ("action def A { action a; first a; if true then $; }", "a"),
        (
            "action def A { action a; first a; if true then a; else $; }",
            "a",
        ),
        ("state def A { state a; transition t first a then $; }", "a"),
        ("state def A { state a; accept S then $; }", "a"),
    ] {
        for target in ["far", "box.q"] {
            for (text, wanted) in drawn(target) {
                let mut ws = Workspace::new();
                let text = format!(
                    "package P {{ item def S; action def D {{ action q; }} action far : D; action box : D; {} }}",
                    around.replace('$', &text)
                );
                ws.add_file("m.sysml", &text);
                ws.resolve_all();
                assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
                let model = ws.model();
                let transition = model
                    .ids()
                    .filter(|&it| model.kind(it) == K::TransitionUsage)
                    .last()
                    .unwrap();
                assert_eq!(count(model, transition), "", "{text}");
                let succession = sysml_model::transition_succession(model, transition).unwrap();
                let got = ends(model, succession);
                assert_eq!(got.len(), 2, "{text}: {got:?}");
                assert_eq!(got[0][2], form, "{text}");
                assert_eq!(got[1], wanted, "{text}");
            }
        }
    }
}

/// An end declared in a body: `EndUsagePrefix = 'end' OwnedCrossFeatureMember?`. The cross feature is a `ReferenceUsage`
/// whatever the end is, a port of an interface too.
#[test]
fn an_end_declared_in_a_body() {
    for (head, word, kind) in [
        ("connection def C", "part", K::ConnectionDefinition),
        ("connection c", "part", K::ConnectionUsage),
        ("allocation def C", "part", K::AllocationDefinition),
        ("allocation c", "part", K::AllocationUsage),
        ("interface def C", "port", K::InterfaceDefinition),
        ("interface c", "port", K::InterfaceUsage),
        ("flow def C", "part", K::FlowDefinition),
    ] {
        for (before, cross, name) in [
            ("", "", ""),
            ("[0..3]", "0..3", ""),
            ("x [2] ordered", "2", "x"),
        ] {
            for (own, counted) in [("", ""), ("[1]", "1"), ("[0..1]", "0..1")] {
                let refers = if head.contains("def") { "" } else { "::> near" };
                let text = format!(
                    "package P {{ {word} def D; {word} near : D; {head} {{ end {before} {word} n {own} : D {refers}; end {word} o; }} }}"
                );
                let mut ws = Workspace::new();
                ws.add_file("m.sysml", &text);
                ws.resolve_all();
                let model = ws.model();
                let connector = model.ids().find(|&it| model.kind(it) == kind).unwrap();
                let got = ends(model, connector);
                let reached = if refers.is_empty() { "" } else { "near" };
                assert_eq!(got[0], end(cross, "n", reached, counted), "{text}");
                let first = model
                    .owned(connector)
                    .iter()
                    .find(|&&it| model.flag(it, "isEnd"));
                let crossed = sysml_model::owned_cross_feature(model, *first.unwrap());
                assert_eq!(crossed.is_some(), !before.is_empty(), "{text}");
                if let Some(it) = crossed {
                    assert_eq!(model.kind(it), K::ReferenceUsage, "{text}");
                    assert_eq!(called(model, it), name, "{text}");
                    assert_eq!(
                        model.flag(it, "isOrdered"),
                        before.contains("ordered"),
                        "{text}"
                    );
                }
            }
        }
    }
}

/// `PayloadFeature`, which may be counted before its type: the count was the flow's, and the payload lost.
#[test]
fn what_a_flow_carries() {
    for lead in ["flow", "succession flow", "message"] {
        for (payload, name, counted, ordered) in [
            ("T", "", "", false),
            ("T [2]", "", "2", false),
            ("[2] T", "", "2", false),
            ("p : T [2]", "p", "2", false),
            ("p [2] : T", "p", "2", false),
            ("p [2] ordered : T", "p", "2", true),
            ("p : T [2] ordered", "p", "2", true),
        ] {
            let text = format!(
                "package P {{ part def D {{ attribute q; }} attribute def T; part near : D; part far : D; {lead} f [5] of {payload} from near.q to far.q; }}"
            );
            let mut ws = Workspace::new();
            ws.add_file("m.sysml", &text);
            ws.resolve_all();
            assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
            let model = ws.model();
            let carried = model.ids().find(|&it| model.kind(it) == K::PayloadFeature);
            let carried = carried.unwrap_or_else(|| panic!("{text}: carries nothing"));
            assert_eq!(called(model, carried), name, "{text}");
            assert_eq!(count(model, carried), counted, "{text}");
            assert_eq!(model.flag(carried, "isOrdered"), ordered, "{text}");
            let ty = model.type_of(carried).map(|it| called(model, it));
            assert_eq!(ty.as_deref(), Some("T"), "{text}");
            let flow = model.owner(carried).unwrap();
            assert_eq!(count(model, flow), "5", "{text}");
            assert!(!model.flag(flow, "isOrdered"), "{text}");
        }
    }
}

/// `validateFeatureEndMultiplicity`: an end is one thing. How many go with one at the other ends is said before it.
#[test]
fn an_end_that_says_it_is_several_is_told_of() {
    for (own, told) in [
        ("", 0),
        ("[1]", 0),
        ("[1..1]", 0),
        ("[0..1]", 1),
        ("[2]", 1),
        ("[*]", 1),
    ] {
        for refers in [": D", "::> near"] {
            let text = format!(
                "package P {{ part def D; part near : D; part far : D; connection c {{ end [0..3] part a {own} {refers}; end part b ::> far; }} }}"
            );
            let mut ws = Workspace::new();
            let file = ws.add_file("m.sysml", &text);
            ws.resolve_all();
            let checked = ws.check_rules(&[file]);
            let of_this = checked.violations.iter();
            let of_this = of_this.filter(|it| it.rule == "validateFeatureEndMultiplicity");
            assert_eq!(of_this.count(), told, "{text}");
        }
    }
}

/// The `1..1` an end has by default is marked, and one that is written is not, whatever it says.
#[test]
fn a_count_nobody_wrote_is_told_from_one_that_is_written() {
    for (connector, written) in [
        ("connection c connect near to far;", [false, false]),
        (
            "connection c connect [1] a ::> near to [1..1] b ::> far;",
            [false, false],
        ),
        (
            "connection c { end a [1..1] ::> near; end b [0..1] ::> far; }",
            [true, true],
        ),
        (
            "connection c { end part a [1] ::> near; end [1] part b [1..1] ::> far; }",
            [true, true],
        ),
    ] {
        let mut ws = Workspace::new();
        ws.add_file("m.sysml", &format!("package P {{ {PARTS} {connector} }}"));
        ws.resolve_all();
        let model = ws.model();
        let of = model
            .ids()
            .find(|&it| model.kind(it) == K::ConnectionUsage)
            .unwrap();
        let ends = model
            .owned(of)
            .iter()
            .filter(|&&it| model.flag(it, "isEnd"));
        let got: Vec<bool> = ends
            .map(|&end| {
                let mut owned = model.owned(end).iter().copied();
                let range = owned
                    .find(|&it| model.kind(it) == K::MultiplicityRange)
                    .unwrap();
                !model.is_by_default(range)
            })
            .collect();
        assert_eq!(got, written, "{connector}");
    }
}

/// `connection connect [1] a to b;` counts the first end, and `end connect [1] part x;` names a cross feature by a word
/// that is reserved; so does `of accept [2] : T` the payload of a flow.
#[test]
fn a_reserved_word_is_no_name_before_a_count() {
    for (text, told) in [
        ("connection connect [1] near to far;", 0),
        ("connection connect [1] n ::> near to far;", 0),
        (
            "connection def C { end connect [1] part x : D; end part y : D; }",
            1,
        ),
        (
            "connection def C { end to [1] part x : D; end part y : D; }",
            1,
        ),
        ("flow f of accept [2] : D from near.q to far.q;", 1),
        ("flow f of 'accept' [2] : D from near.q to far.q;", 0),
        ("flow f of true [2] : D from near.q to far.q;", 1),
        ("flow f of [2] D from near.q to far.q;", 0),
    ] {
        let read = sysml_syntax::parse(&format!("package P {{ {PARTS} {text} }}"));
        let words = read
            .errors()
            .iter()
            .filter(|it| it.message.contains("is reserved"));
        assert_eq!(words.count(), told, "{text}: {:?}", read.errors());
    }
}
