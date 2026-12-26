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

/// However often a shape is repeated, neither the tree nor the model is
/// deeper than the parser's bound on nesting: whoever goes through one by
/// recursion has a stack that is enough. A list of values, an `else if` and
/// a `then perform` are flat as they are written and nest in the model.
#[test]
fn what_is_repeated_is_never_nested_without_a_bound() {
    // a build with its checks on takes up to 3 MB for the deepest of them,
    // which a main thread has and the thread of a test has not
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(repeated_shapes)
        .expect("a thread")
        .join()
        .expect("no shape nests without a bound");
}

fn repeated_shapes() {
    for (before, repeated, after) in [
        ("attribute s = (1", ", 1", ");"),
        ("attribute a; attribute s = a#(1", ", 1", ");"),
        ("attribute a; attribute s = a[1", ", 1", "];"),
        ("attribute s = 1", " + 1", ";"),
        ("attribute s = ", "not ", "true;"),
        ("attribute s = ", "if true ? 1 else ", "1;"),
        ("attribute s = ", "(", "1;"),
        ("attribute a; attribute s = a", ".{in x; x}", ";"),
        ("action def A { if true { }", " else if true { }", " }"),
        (
            "action def A { action a if true { }",
            " else if true { }",
            " }",
        ),
        ("action def A { first a; ", "then event ", "a; }"),
        ("action def A { first a; ", "then perform ", "a; }"),
        ("action def A { ", "loop action b ", "{ } }"),
        ("action def A { ", "if true action b ", "{ } }"),
        ("part p ", "= {", "1"),
        ("", "part p { ", ""),
    ] {
        let mut depths = Vec::new();
        for times in [600, 1200] {
            let text = format!("package P {{ {before}{}{after} }}", repeated.repeat(times));
            let mut ws = Workspace::new();
            let file = ws.add_file("a.sysml", &text);
            ws.resolve_all();
            assert!(
                !ws.file_parse(file).errors().is_empty(),
                "`{repeated}` {times} times is told of"
            );
            let root = ws.file_parse(file).syntax();
            let tree = root.descendants().map(|it| it.ancestors().count()).max();
            let model = ws.model();
            let owners = |id| std::iter::successors(Some(id), |&at| model.owner(at)).count();
            depths.push((tree, model.ids().map(owners).max()));
        }
        assert_eq!(
            depths[0], depths[1],
            "`{repeated}` nests as often as it is written"
        );
    }
}

/// Forty thousand values are read, written as a list of lists: the bound
/// is on the nesting and not on how much a list holds.
#[test]
fn a_list_of_lists_is_read_however_long() {
    let list = vec!["1"; 200].join(", ");
    let lists = vec![format!("({list})"); 200].join(", ");
    for value in [format!("({list})"), format!("({lists})")] {
        let mut ws = Workspace::new();
        let text = format!("package P {{ attribute s = {value}; }}");
        let file = ws.add_file("a.sysml", &text);
        assert_eq!(ws.file_parse(file).errors(), &[]);
    }
}

/// Whoever wrote a list that is too long is told how one is written.
#[test]
fn a_list_that_is_too_long_is_told_how_it_is_written() {
    let list = vec!["1"; 600].join(", ");
    for value in [
        format!("({list})"),
        format!("a#({list})"),
        format!("a[{list}]"),
    ] {
        let mut ws = Workspace::new();
        let text = format!("package P {{ attribute a; attribute s = {value}; }}");
        let file = ws.add_file("a.sysml", &text);
        let errors = ws.file_parse(file).errors();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(errors[0].message.contains("a list of lists"), "{errors:?}");
    }
}
