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
