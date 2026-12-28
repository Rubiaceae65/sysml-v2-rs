//! What a type inherits is what its generals have, less what its own features
//! redefine: `removeRedefinedFeatures(inheritableMemberships())` (KerML
//! 8.3.3.1.10). A name of what is redefined is no name in the type, and leads
//! to whatever stands further out.

use sysml_semantics::Workspace;

/// Where the last name `asked` that is written in a text leads.
fn leads(file: &str, text: &str, asked: &str) -> Option<String> {
    let mut ws = Workspace::new();
    let file = ws.add_file(file, text);
    ws.resolve_all();
    let last = ws.references().iter().filter(|it| {
        it.file == file && text.get(std::ops::Range::<usize>::from(it.range)) == Some(asked)
    });
    let last = last.max_by_key(|it| it.range.start())?;
    let missed = ws.unresolved().iter().map(|it| it.range.start()).max();
    (missed < Some(last.range.start())).then(|| ws.qualified_name_of(last.target))
}

const A: &str = "behavior A { in feature f; feature g; return r; }";

/// A feature redefined under another name is not found under its old one, in
/// the type and in what specializes it; one further out is.
#[test]
fn the_old_name_of_what_is_redefined_is_gone() {
    for (outside, rest, expected) in [
        ("", "behavior B :> A { in feature h :>> f; feature k = f; }", None),
        ("", "behavior B :> A { in feature h; feature k = f; }", None),
        ("", "behavior B :> A { in feature h :>> f; } behavior C :> B { feature k = f; }", None),
        (
            "",
            "behavior B :> A { in feature h :>> f; } behavior C :> B { in feature i :>> h; feature k = f; }",
            None,
        ),
        ("feature f;", "behavior B :> A { in feature h :>> f; feature k = f; }", Some("P::f")),
        ("", "behavior B :> A { in feature h; feature k = g; }", Some("P::A::g")),
        ("", "behavior B :> A { feature h; feature k = f; }", Some("P::A::f")),
    ] {
        let text = format!("package P {{ {outside} {A} {rest} }}");
        let name = if rest.ends_with("g; }") { "g" } else { "f" };
        let found = leads("m.kerml", &text, name);
        assert_eq!(found.as_deref(), expected, "{text}");
    }
}

/// A redefinition itself names what is redefined, and so do two of them.
#[test]
fn a_redefinition_names_what_it_takes_away() {
    for rest in [
        "behavior B :> A { in feature h :>> f; }",
        "behavior B :> A { in feature h :>> f; in feature i :>> f; }",
        "behavior B :> A { in feature f :>> f; }",
    ] {
        let text = format!("package P {{ {A} {rest} }}");
        assert_eq!(
            leads("m.kerml", &text, "f").as_deref(),
            Some("P::A::f"),
            "{text}"
        );
    }
}

/// `OccurrenceFunctions::addNewAt`: the argument stands at the place of the
/// `index` of what is invoked, which the step then has no more.
#[test]
fn an_argument_takes_away_the_parameter_at_its_place() {
    let text = "package P {
        function at { in seq; in index; }
        function newAt { in occ; in index; step : at { in seq = occ; in start = index; } }
    }";
    assert_eq!(
        leads("m.kerml", text, "index").as_deref(),
        Some("P::newAt::index")
    );
}

/// In a value the declaration is as near as any other (KerML 8.2.3.5.4): a
/// feature that is given what has its name is given itself.
#[test]
fn a_name_in_a_value_may_be_that_of_what_has_the_value() {
    for (written, expected) in [
        ("ref part :>> bar = bar;", "P::House::room::bar"),
        ("ref part bar = bar;", "P::House::room::bar"),
        ("ref part :>> bar = House::bar;", "P::House::bar"),
    ] {
        let text = format!(
            "package P {{ part def Bar; part def Room {{ ref part bar : Bar; }} part def House {{
                part bar : Bar; part room : Room {{ {written} }} }} }}"
        );
        let asked = if written.contains("House") {
            "House::bar"
        } else {
            "bar"
        };
        assert_eq!(
            leads("m.sysml", &text, asked).as_deref(),
            Some(expected),
            "{written}"
        );
    }
}

/// Who wrote the old name is told the new one, and how to name the old
/// feature all the same.
#[test]
fn the_name_to_write_instead_is_told() {
    for (rest, told) in [
        (
            "behavior B :> A { in feature h :>> f; feature k = f; }",
            "`h` redefines it here, and that is its name: write `h`, or write `P::A::f` for what is redefined",
        ),
        (
            "behavior B :> A { in feature : A; in feature h :>> g; feature k = g; }",
            "`h` redefines it here, and that is its name: write `h`, or write `P::A::g` for what is redefined",
        ),
    ] {
        let mut ws = Workspace::new();
        let file = ws.add_file("m.kerml", &format!("package P {{ {A} {rest} }}"));
        ws.resolve_all();
        let [missed] = ws.unresolved() else {
            panic!("{rest}: {:?}", ws.unresolved())
        };
        let why = ws.wrong_kind_at(file, missed.range);
        assert_eq!(why.as_deref(), Some(told), "{rest}");
    }
}

/// The standard's own libraries name a feature that is gone in two places, and
/// are read; nowhere else is it done, not in what a model calls a library.
#[test]
fn only_the_standard_names_what_is_gone() {
    let mut ws = Workspace::new();
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");
    ws.load_dir(std::path::Path::new(library)).unwrap();
    ws.resolve_all();
    assert_eq!(ws.unresolved().len(), 0);
    assert_eq!(ws.redefined_beside_the_type(), []);
    let named: Vec<(String, String)> = ws
        .redefined_by_a_name_that_is_gone()
        .into_iter()
        .map(|(by, gone)| (ws.qualified_name_of(by), ws.qualified_name_of(gone)))
        .collect();
    let of = |by: &str, gone: &str| {
        let gone = format!("Links::BinaryLink::{gone}");
        (format!("Occurrences::InsideOf::{by}"), gone)
    };
    assert_eq!(
        named,
        [of("smallerSpace", "source"), of("largerSpace", "target")]
    );

    let gone = "assoc L { end feature source; end feature target; }
        assoc M :> L { end feature one redefines source; end feature other redefines target; }
        assoc N :> M { end feature three redefines source; end feature four redefines other; }";
    for (package, refused) in [
        ("package", 1),
        ("library package", 1),
        ("standard library package", 0),
    ] {
        let mut ws = Workspace::new();
        ws.add_file("m.kerml", &format!("{package} P {{ {gone} }}"));
        ws.resolve_all();
        assert_eq!(
            ws.unresolved().len(),
            refused,
            "{package}: {:?}",
            ws.unresolved()
        );
    }
}

/// Both conditions of `removeRedefinedFeatures`, in whichever order the
/// generals stand: what another inherited feature redefines is gone, and so is
/// what redefines the same feature as one of the type's own.
#[test]
fn what_is_gone_does_not_hang_on_the_order_of_the_generals() {
    let types = "classifier O { feature e; feature f; } classifier A :> O { feature d :>> e; }
        classifier C :> O;";
    for generals in ["A, C", "C, A"] {
        for (body, asked, expected) in [
            ("feature k = e;", "e", None),
            ("feature k = d;", "d", Some("P::A::d")),
            ("feature k = f;", "f", Some("P::O::f")),
            ("feature n :>> O::e; feature k = d;", "d", None),
            ("feature n :>> d; feature k = e;", "e", None),
        ] {
            let text = format!("package P {{ {types} classifier X :> {generals} {{ {body} }} }}");
            assert_eq!(
                leads("m.kerml", &text, asked).as_deref(),
                expected,
                "{text}"
            );
        }
    }
}

/// Types that specialize each other end the walk.
#[test]
fn generals_in_a_circle_end() {
    let text = "package P { classifier A :> B { feature a :>> b; } classifier B :> A { feature b :>> a; feature k = b; } }";
    assert_eq!(leads("m.kerml", text, "b").as_deref(), Some("P::B::b"));
}

/// What a general has replaced is not there to take anything away: `G` has its
/// own `p` for `both`, so the `q` that comes by `C` stays.
#[test]
fn what_is_gone_takes_nothing_away() {
    let types =
        "classifier O { feature p; feature q; } classifier A :> O { feature both :>> p, q; }
        classifier G :> A { feature x :>> O::p; } classifier C :> O;";
    for (generals, expected) in [
        ("G, C", Some("P::O::q")),
        ("C, G", Some("P::O::q")),
        ("A, C", None),
        ("C, A", None),
    ] {
        let text =
            format!("package P {{ {types} classifier X :> {generals} {{ feature k = q; }} }}");
        assert_eq!(leads("m.kerml", &text, "q").as_deref(), expected, "{text}");
    }
}

/// "the basic name resolution processes is repeated with the general Type of
/// each ownedSpecialization of the owningType ..." (KerML 8.2.3.5.1). Who means
/// what stands beside the type is told the name to write, and of that name
/// nothing is told.
#[test]
fn a_redefinition_names_what_a_general_has() {
    let read = |text: &str| {
        let mut ws = Workspace::new();
        ws.add_file(
            "lib.sysml",
            "package L { part def G { attribute e; } attribute beside; }",
        );
        let file = ws.add_file("m.sysml", text);
        ws.resolve_all();
        assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
        let told = ws.findings(&[file]).collisions;
        told.first().map(|it| it.what.clone())
    };
    let within = |body: &str| format!("package P {{ private import L::*; attribute o; {body} }}");
    for body in [
        "part def R { attribute :>> NAME; }",
        "part def R { attribute o2; part q { attribute :>> NAME; } }",
        "part def R :> G { attribute :>> NAME; }",
        "part r { attribute n :>> NAME = 1; }",
    ] {
        let told = read(&within(&body.replace("NAME", "o"))).expect(body);
        assert!(
            told.contains("write `P::o` where that is meant"),
            "{body}: {told}"
        );
        assert_eq!(read(&within(&body.replace("NAME", "P::o"))), None, "{body}");
    }
    // around a general, and in it
    for body in [
        "part def R :> G { attribute :>> e; }",
        "part def R :> G { attribute :>> G::e; }",
        "part def R :> G { attribute :>> beside; }",
        "part r : G { attribute n :>> e; }",
        "part def H { attribute h; } part def R :> H { attribute :>> o; attribute :>> h; }",
        "enum def E :> F { enum a { :>> rank = 1; } } attribute def F { attribute rank; }",
        "variation part def V { attribute w; variant part a { attribute :>> w; } }",
        // of a package, by the basic process
        "attribute q :>> o;",
    ] {
        assert_eq!(read(&within(body)), None, "{body}");
    }
    // what the type has itself is not what it is given
    let own = within("part def R { attribute mine; attribute n :>> mine; }");
    assert!(read(&own).is_some());
}

/// `checkTransitionUsageTransitionFeatureSpecialization`: a trigger redefines
/// `accepter` with no text that says so, and has its name.
#[test]
fn the_trigger_of_a_transition_is_its_accepter() {
    let mut ws = Workspace::new();
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");
    ws.load_dir(std::path::Path::new(library)).unwrap();
    let text = "package P { item def M; state def S { state a; state b;
        transition t first a accept m : M then b { attribute w = accepter.m; }
        attribute q = t.accepter; transition u first a then b { attribute v = accepter; } } }";
    let file = ws.add_file("m.sysml", text);
    ws.resolve_files(&[file]);
    let missed: Vec<_> = ws
        .unresolved()
        .iter()
        .filter(|it| it.file == file)
        .collect();
    assert_eq!(missed.len(), 0);
    let mut led = Vec::new();
    for it in ws.references() {
        let at = usize::from(it.range.start())..usize::from(it.range.end());
        if it.file == file && text[at.clone()].contains("accepter") {
            led.push((&text[at], ws.qualified_name_of(it.target)));
        }
    }
    let of = |it: &str| it.to_string();
    for expected in [
        ("accepter.m", of("P::S::t::accepter::m")),
        ("t.accepter", of("P::S::t::accepter")),
        // one that waits for nothing has the library's
        ("accepter", of("Actions::TransitionAction::accepter")),
    ] {
        assert!(led.contains(&expected), "{expected:?} in {led:?}");
    }
}

/// The nearest of a name is the one, and where that is the declaration the
/// name is written in, no name leads past it (KerML 8.2.3.5.4).
#[test]
fn a_name_does_not_lead_past_its_own_declaration() {
    for (said, written) in [
        ("attribute mass :> NAME;", "mass"),
        ("in size : NAME;", "size"),
        ("attribute <m> mass subsets NAME;", "mass"),
    ] {
        let read = |name: &str| {
            let mut ws = Workspace::new();
            let said = said.replace("NAME", name);
            let text = format!(
                "package P {{ attribute mass; attribute def size; action def A {{ {said} }} }}"
            );
            let file = ws.add_file("m.sysml", &text);
            ws.resolve_all();
            let missed = ws.unresolved().first().map(|it| it.range);
            missed.map(|range| ws.wrong_kind_at(file, range).unwrap_or_default())
        };
        let told = read(written).expect(said);
        assert!(told.contains(&format!("write `P::{written}`")), "{told}");
        assert_eq!(read(&format!("P::{written}")), None, "{said}");
    }
}

/// A type is asked once and not once for each way to it: forty diamonds, one
/// on the other, have 2^40 ways from the last to the first, and every one
/// redefines what the one above it has.
#[test]
fn stacked_diamonds_are_walked_once() {
    let mut text = String::from("package P { classifier T0 { feature f0; feature other; } ");
    for at in 1..=40 {
        let above = at - 1;
        text += &format!(
            "classifier A{at} :> T{above} {{ feature f{at} :>> f{above}; }} classifier B{at} :> T{above}; "
        );
        text += &match at % 2 {
            0 => format!("classifier T{at} :> A{at}, B{at}; "),
            _ => format!("classifier T{at} :> B{at}, A{at}; "),
        };
    }
    text += "classifier End :> T40 { feature k = f40; feature l = other; feature m = f0; } }";
    let mut ws = Workspace::new();
    let file = ws.add_file("m.kerml", &text);
    ws.resolve_all();
    let missed: Vec<&str> = ws.unresolved().iter().map(|it| it.name.as_str()).collect();
    assert_eq!(missed, ["f0"]);
    let mut led = ws.references().iter().filter(|it| it.file == file);
    assert!(led.any(|it| ws.qualified_name_of(it.target) == "P::A40::f40"));
}

/// What the redefinition in `text` names, whether it is told to stand beside
/// the type, and how many names are missed.
fn redefines(text: &str, name: &str) -> (Option<String>, usize, usize) {
    let mut ws = Workspace::new();
    let file = ws.add_file("m.sysml", text);
    ws.resolve_all();
    let at = text.rfind(&format!(":>> {name}")).unwrap() + 4;
    let named = ws
        .references()
        .iter()
        .find(|it| it.file == file && usize::from(it.range.start()) == at)
        .map(|it| ws.qualified_name_of(it.target));
    (
        named,
        ws.redefined_beside_the_type().len(),
        ws.unresolved().len(),
    )
}

/// "the basic name resolution processes is repeated with the general Type of
/// each ownedSpecialization of the owningType considered in turn as the local
/// Namespace" (KerML 8.2.3.5.1). What the published models name so and no
/// general has is found as any other name is, and told.
#[test]
fn a_redefinition_asks_the_generals_and_then_what_stands_beside() {
    for (text, name, leads, told) in [
        // a general has it, though a neighbour does as well
        (
            "package P { part x; part def A { part x; } part def B :> A { part :>> x; } }",
            "x",
            Some("P::A::x"),
            0,
        ),
        // it stands around a general, and not around the type
        (
            "package P { package Q { part def L { attribute t; } part w { part l : L; } }
                part v :> Q::w { part m :>> l { attribute :>> L::t; } } }",
            "L::t",
            Some("P::Q::L::t"),
            0,
        ),
        // the first general has redefined it, and the second has it
        (
            "package P { port def A { in item x; } port def B :> A { in item y :>> x; }
                part def C { port p : A; } part c : C { port q : B :>> p { in item z :>> x; } } }",
            "x",
            Some("P::A::x"),
            0,
        ),
        // no general has it
        (
            "package P { part driver; occurrence def I { ref part :>> driver; } }",
            "driver",
            Some("P::driver"),
            1,
        ),
        // nor has anything beside the type
        (
            "package P { part driver; occurrence def I { ref part :>> drivr; } }",
            "drivr",
            None,
            0,
        ),
        // and nothing is redefined by itself
        (
            "package P { occurrence def I { ref part :>> driver; } }",
            "driver",
            None,
            0,
        ),
    ] {
        let missed = usize::from(leads.is_none());
        assert_eq!(
            redefines(text, name),
            (leads.map(str::to_string), told, missed),
            "{text}"
        );
    }
}

/// A parameter without a name is called as what it redefines by its place.
#[test]
fn a_parameter_without_a_name_has_the_name_of_what_it_redefines() {
    for (inside, path, missed) in [
        ("in item;", "shoot.image", None),
        ("in item; out item;", "shoot.picture", None),
        ("in item other;", "shoot.other", None),
        ("in item other;", "shoot.image", Some("shoot.image")),
    ] {
        let text = format!(
            "package P {{ item def I; action def Shoot {{ in image : I; out picture : I; }}
                action a {{ action shoot : Shoot {{ {inside} }} bind {path} = {path}; }} }}"
        );
        let mut ws = Workspace::new();
        ws.add_file("m.sysml", &text);
        ws.resolve_all();
        let told: Vec<_> = ws.unresolved().iter().map(|it| it.name.as_str()).collect();
        assert_eq!(told.first().copied(), missed, "{text}: {told:?}");
    }
}
