//! What a body holds, by its production (SysML 8.2.2), and that anything else
//! is refused where it begins.

use sysml_syntax::parse;

/// The members that tell the bodies apart, each with a letter.
const MEMBERS: [(char, &str); 14] = [
    ('u', "part p;"),
    ('d', "part def P;"),
    ('i', "private import A::*;"),
    ('b', "red;"),
    ('e', "enum blue;"),
    ('s', ":>> a = 1;"),
    ('o', "perform a;"),
    ('f', "filter @A;"),
    ('n', "accept s;"),
    ('1', "first a;"),
    ('t', "terminate;"),
    ('g', "if g then a;"),
    ('r', "transition a then b;"),
    ('x', "1 + 2"),
];

#[test]
fn each_body_holds_what_its_production_gives() {
    for (body, holds) in [
        ("package B", "udibesof"),
        ("part def B", "udibeso"),
        ("part b", "udibeso"),
        ("enum def B", "bes"),
        ("alias b for a", ""),
        ("dependency a to b", ""),
        ("private import A::*", ""),
        ("metadata b : A", "dibs"),
        ("@A", "dibs"),
        ("action def B", "udibeson1tgx"),
        ("perform action b", "udibeson1tgx"),
        ("calc def B", "udibeson1tgx"),
        ("constraint b", "udibeson1tgx"),
        ("assert constraint b", "udibeson1tgx"),
        ("state def B", "udibesotgr"),
        ("exhibit state b", "udibesotgr"),
        ("requirement def B", "udibeso"),
        ("satisfy requirement b by a", "udibeso"),
        ("use case def B", "udibeson1tgx"),
        ("view b", "udibesof"),
    ] {
        for (letter, member) in MEMBERS {
            let before = format!("package P {{ {body} {{ doc /* d */ @M; ");
            let text = format!("{before}{member} }} }}");
            let parse = parse(&text);
            let told: Vec<_> = parse
                .errors()
                .iter()
                .map(|it| (usize::from(it.range.start()), &it.message))
                .collect();
            // an action has no result, and a constraint says so of it
            let expected = !holds.contains(letter)
                && !(letter == 'x'
                    && !body.contains("requirement")
                    && !ONLY.iter().any(|it| body.starts_with(it)));
            match expected {
                false => assert!(told.is_empty(), "{text}: {told:?}"),
                true => {
                    let at = before.len() + if letter == 'i' { "private ".len() } else { 0 };
                    assert!(
                        matches!(&told[..], [(there, _)] if *there == at),
                        "{text}: {told:?}"
                    );
                }
            }
        }
    }
}

/// The bodies a result is refused in here; in the others a constraint of the
/// standard refuses it.
const ONLY: [&str; 6] = ["enum", "alias", "dependency", "private", "metadata", "@"];

/// A setting has the body of the metadata it stands in.
#[test]
fn what_stands_in_a_setting_is_asked_too() {
    let text = "part p { @M { a { b = 1; part q; } } }";
    let parse = parse(text);
    let [told] = parse.errors() else {
        panic!("{:?}", parse.errors())
    };
    assert_eq!(
        usize::from(told.range.start()),
        text.find("part q").unwrap()
    );
}

/// A text that is broken is told so, and nothing of where its members stand.
#[test]
fn a_broken_text_is_told_what_is_broken() {
    let parse = parse("enum def E { part def P; part x y; }");
    assert!(!parse.errors().is_empty());
    assert!(parse
        .errors()
        .iter()
        .all(|it| !it.message.contains("has no place")));
}
