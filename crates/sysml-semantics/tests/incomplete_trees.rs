//! A text with something missing is read to its end: the tree is not
//! complete, what depends on the missing part stays unresolved, and the
//! refusal stands at its place. Nothing here panics.

use sysml_semantics::Workspace;

/// The errors of a text, once every name in it has been looked up and the
/// constraints have been asked.
fn errors_of(text: &str) -> usize {
    let mut ws = Workspace::new();
    let file = ws.add_file("incomplete.sysml", text);
    ws.resolve_all();
    ws.file_parse(file).errors().len() + ws.unresolved().len()
}

#[test]
fn a_cast_without_the_type_it_names_comes_to_something_and_is_refused() {
    for text in [
        "package P { attribute x = P meta ::Metaclass; }",
        "package P { attribute x = P meta ; }",
        "package P { attribute x = 1 as ; }",
        "package P { attribute x = (1 as ).y; }",
        "package P { attribute x = 1 as + 2; }",
    ] {
        assert!(errors_of(text) > 0, "{text}");
    }
}

#[test]
fn a_definition_is_not_what_a_declaration_goes_on_to() {
    for text in [
        "package P { metadata def M; action def A { for #M part def R { } } }",
        "package P { metadata def M; action def A { for #M requirement def R { } } }",
        "package P { metadata def M; part def A { end [1] #M part def R { } } }",
    ] {
        assert!(errors_of(text) > 0, "{text}");
    }
    // and a usage is
    let text = "package P { metadata def M; part def A { end [1] #M part r; } }";
    assert_eq!(errors_of(text), 0);
}

#[test]
fn a_name_that_is_missing_is_a_refusal_wherever_a_name_stands() {
    for text in [
        "package P { attribute x = ::; }",
        "package P { attribute x = a.; }",
        "package P { attribute x = .a; }",
        "package P { flow from . to .; }",
        "package P { attribute x = new (1); }",
        "package P { attribute x = a->(1); }",
    ] {
        assert!(errors_of(text) > 0, "{text}");
    }
}

#[test]
fn a_word_that_introduces_something_is_followed_by_it() {
    let around = "part p; part q; port o; action b; state s; calc def F { in x; }";
    for text in [
        "action def A { send 1 via ; }",
        "action def A { send 1 to ; }",
        "action def A { accept ; }",
        "action def A { accept x via ; }",
        "action def A { accept at ; }",
        "action def A { assign := 1; }",
        "action def A { first ; }",
        "action def A { first b then ; }",
        "action def A { then ; }",
        "action def A { while { } }",
        "action def A { loop { } until ; }",
        "action def A { perform ; }",
        "state def T { transition first s then ; }",
        "state def T { transition first s accept then s; }",
        "state def T { exhibit ; }",
        "connect p to ;",
        "connect to q;",
        "flow from p to ;",
        "allocate p to ;",
        "satisfy by p;",
        "dependency from p to ;",
        "dependency p to q, ;",
        "package Q [1] { }",
        "import p::* : q;",
    ] {
        assert!(
            errors_of(&format!("package P {{ {around} {text} }}")) > 0,
            "{text}"
        );
    }
    // and what the notation leaves out by right is no refusal
    for text in [
        "action def A { send ; }",
        "action def A { terminate ; }",
        "action def A { loop { } }",
        "action def A { if true { } else { } }",
        "alias for p;",
        "package Q;",
        "connect p to q;",
        "dependency p to q, o;",
        "attribute x = (1, );",
    ] {
        assert_eq!(
            errors_of(&format!("package P {{ {around} {text} }}")),
            0,
            "{text}"
        );
    }
}
