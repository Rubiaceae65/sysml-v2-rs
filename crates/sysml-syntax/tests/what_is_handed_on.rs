//! A body that a loop, an `if` or a call is handed.

use sysml_syntax::parse;

/// `WhileLoopNode = ActionNodePrefix 'while' .. ActionBodyParameterMember`,
/// whose body is `( 'action' UsageDeclaration? )? '{' .. '}'`: with a name of
/// its own or without, before the word and behind it.
#[test]
fn a_node_with_a_name_is_handed_its_body() {
    for node in ["while a < 1", "loop", "if a < 1", "for i in xs"] {
        for name in ["", "action ", "action n ", "action n : A "] {
            for body in ["", "action ", "action b ", "action b : B "] {
                let text = format!("action def D {{ {name}{node} {body}{{ }} }}");
                let read = parse(&text);
                assert!(read.errors().is_empty(), "{text}: {:?}", read.errors());
            }
        }
    }
}

/// A `BodyExpression` is a `BaseExpression`, and so an argument (KerML
/// 8.2.5.8.3).
#[test]
fn a_body_is_an_argument() {
    for text in [
        "attribute a = f({ 1 < 2 });",
        "attribute a = f(1, { b });",
        "attribute a = f({ in x; x }, 1);",
        "attribute a = f(b = { c });",
        "attribute a = ({ 1 }, { 2 });",
    ] {
        let read = parse(text);
        assert!(read.errors().is_empty(), "{text}: {:?}", read.errors());
    }
    assert!(!parse("attribute a = f(, { 1 });").errors().is_empty());
}
