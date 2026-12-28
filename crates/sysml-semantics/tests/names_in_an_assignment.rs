//! `assign a := b;` hands `b` over and is no kind of `b`: the names written in
//! it are looked up in what stands around it (SysML 8.2.2.17.5).

use sysml_model::{ElementKind, Value};
use sysml_semantics::Workspace;

/// What the references of the assignments in a text refer to, in order.
fn referred(assignment: &str) -> Vec<String> {
    let mut ws = Workspace::new();
    let file = ws.add_file(
        "model.sysml",
        &format!(
            "package P {{
                attribute def Reach {{ attribute ticket; attribute other; }}
                part def Ticket {{ attribute reach : Reach; }}
                action def Go {{
                    in next : Reach;
                    ref part ticket : Ticket;
                    attribute other : Reach;
                    {assignment}
                }}
            }}"
        ),
    );
    ws.resolve_all();
    assert!(
        ws.unresolved().is_empty(),
        "{assignment}: {:?}",
        ws.unresolved()
    );
    let model = ws.model();
    ws.file_elements(file)
        .iter()
        .filter(|&&it| model.kind(it) == ElementKind::FeatureReferenceExpression)
        .filter_map(|&it| model.maybe(it, "referent").and_then(Value::as_id))
        .map(|it| ws.qualified_name_of(it))
        .collect()
}

/// The type of what is assigned has a member of the name the target begins
/// with, and the target is not looked up there.
#[test]
fn the_target_is_not_looked_up_in_what_is_assigned() {
    let ticket = "P::Go::ticket";
    let next = "P::Go::next";
    assert_eq!(referred("assign ticket.reach := next;"), [ticket, next]);
    assert_eq!(
        referred("action a assign ticket.reach := next;"),
        [ticket, next]
    );
}

/// Nor is a name of what is assigned.
#[test]
fn what_is_assigned_is_not_looked_up_in_itself() {
    let ticket = "P::Go::ticket";
    assert_eq!(referred("assign other := ticket.reach;"), [ticket]);
    assert_eq!(
        referred("assign ticket.reach := ticket.reach;"),
        [ticket, ticket]
    );
}

/// The productions that write a `=` or a `:=`: only a `FeatureValue` makes the
/// element that writes it a kind of what stands behind the sign (KerML
/// 8.2.5.10, 8.2.5.5.2, SysML 8.2.2.13.2, 8.2.2.17.5).
#[test]
fn only_a_value_makes_an_element_a_kind_of_what_stands_behind_the_sign() {
    let sysml = "part def T { attribute y; attribute x";
    let kerml = "class T { feature y; feature x";
    for (file, text, metaclass, is_a_kind) in [
        (
            "m.sysml",
            format!("{sysml} = y; }}"),
            "AttributeUsage",
            true,
        ),
        (
            "m.sysml",
            format!("{sysml} := y; }}"),
            "AttributeUsage",
            true,
        ),
        (
            "m.sysml",
            format!("{sysml} default = y; }}"),
            "AttributeUsage",
            false,
        ),
        ("m.kerml", format!("{kerml} = y; }}"), "Feature", true),
        (
            "m.kerml",
            format!("{kerml} default y; }}"),
            "Feature",
            false,
        ),
        (
            "m.kerml",
            format!("{kerml}; binding b of x = y; }}"),
            "BindingConnector",
            false,
        ),
        (
            "m.kerml",
            format!("{kerml}; binding x = y; }}"),
            "BindingConnector",
            false,
        ),
        (
            "m.sysml",
            format!("{sysml}; binding b bind x = y; }}"),
            "BindingConnectorAsUsage",
            false,
        ),
        (
            "m.sysml",
            format!("{sysml}; bind x = y; }}"),
            "BindingConnectorAsUsage",
            false,
        ),
        (
            "m.sysml",
            format!("{sysml}; action a {{ assign x := y; }} }}"),
            "AssignmentActionUsage",
            false,
        ),
    ] {
        let mut ws = Workspace::new();
        let at = ws.add_file(file, &text);
        ws.resolve_all();
        let (model, elements) = (ws.model(), ws.file_elements(at));
        let called = |name: &str| {
            let named = |&&it: &&sysml_model::ElementId| model.name(it) == Some(name);
            *elements.iter().find(named).unwrap()
        };
        let y = called("y");
        let writes = match metaclass {
            "AttributeUsage" | "Feature" => called("x"),
            other => *elements
                .iter()
                .find(|&&it| model.kind(it).name() == other)
                .unwrap(),
        };
        assert_eq!(ws.supertypes(writes).contains(&y), is_a_kind, "{text}");
    }
}
