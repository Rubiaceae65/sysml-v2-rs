//! What a file imports at its top is imported into that file, and into no other: each file is a root namespace
//! (KerML 1.0, 7.2.5.4).

use sysml_semantics::Workspace;

fn unresolved(files: &[(&str, &str)]) -> usize {
    let mut ws = Workspace::new();
    for (name, text) in files {
        ws.add_file(*name, *text);
    }
    ws.resolve_all();
    ws.unresolved().len()
}

const LIBRARY: &str = "package Lib { part def Wheel; package Inner { part def Hub; } }";
const IMPORTS: &str = "private import Lib::*; package A { part w : Wheel; }";
const DOES_NOT: &str = "package B { part w : Wheel; }";

#[test]
fn an_import_at_the_top_of_a_file_is_not_seen_from_another() {
    assert_eq!(
        unresolved(&[("lib.sysml", LIBRARY), ("a.sysml", IMPORTS)]),
        0
    );
    assert_eq!(
        unresolved(&[("lib.sysml", LIBRARY), ("b.sysml", DOES_NOT)]),
        1
    );
    // beside the file that imports it, before it and behind it
    let of = |name: &str| match name {
        "a" => ("a.sysml", IMPORTS),
        "b" => ("b.sysml", DOES_NOT),
        _ => ("lib.sysml", LIBRARY),
    };
    for order in [
        ["lib", "a", "b"],
        ["b", "a", "lib"],
        ["a", "b", "lib"],
        ["b", "lib", "a"],
    ] {
        assert_eq!(unresolved(&order.map(of)), 1, "{order:?}");
    }
}

#[test]
fn a_member_import_and_one_that_reaches_below_stay_in_their_file_too() {
    let uses = "package B { part h : Hub; }";
    for import in ["private import Lib::Inner::Hub;", "private import Lib::**;"] {
        let own = format!("{import} package A {{ part h : Hub; }}");
        assert_eq!(
            unresolved(&[("lib.sysml", LIBRARY), ("a.sysml", &own)]),
            0,
            "{import}"
        );
        let both = [
            ("lib.sysml", LIBRARY),
            ("a.sysml", own.as_str()),
            ("b.sysml", uses),
        ];
        assert_eq!(unresolved(&both), 1, "{import}");
    }
}

#[test]
fn what_a_file_declares_at_its_top_is_seen_from_every_file() {
    assert_eq!(
        unresolved(&[
            ("a.sysml", "part def Wheel; alias Rim for Wheel;"),
            ("b.sysml", "package B { part w : Wheel; part r : Rim; }"),
        ]),
        0
    );
}
