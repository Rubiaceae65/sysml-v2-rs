//! A terminate stands in the body of a state (SysML 7.18.3, `OnOff6`), with a
//! name and without one, and a `then` before it runs into it.

use sysml_model::{ElementKind, Value};
use sysml_semantics::Workspace;

/// The terminates and the successions of the one state of a text: how many of
/// the first there are, and between what each of the second runs.
fn of_the_state(body: &str) -> (usize, Vec<(String, ElementKind)>) {
    let mut ws = Workspace::new();
    let file = ws.add_file(
        "m.sysml",
        &format!("package P {{ item def M; state def S {{ {body} }} }}"),
    );
    ws.resolve_all();
    assert!(ws.file_parse(file).errors().is_empty(), "{body}");
    assert!(ws.unresolved().is_empty(), "{body}: {:?}", ws.unresolved());
    let model = ws.model();
    let elements = ws.file_elements(file);
    let of = |kind| elements.iter().filter(move |&&it| model.kind(it) == kind);
    let runs = of(ElementKind::SuccessionAsUsage).map(|&it| {
        let ends = model.maybe(it, "relatedFeature").and_then(Value::as_ids);
        let [from, to] = ends.unwrap_or_default()[..] else {
            panic!("{body}: not two ends")
        };
        let from = model.name(from).unwrap_or("?").to_owned();
        (from, model.kind(to))
    });
    (
        of(ElementKind::TerminateActionUsage).count(),
        runs.collect(),
    )
}

#[test]
fn a_then_runs_into_a_terminate() {
    let end = ElementKind::TerminateActionUsage;
    for (body, terminates, runs) in [
        ("state a; terminate;", 1, vec![]),
        ("state a; action stop terminate;", 1, vec![]),
        ("state a; then terminate;", 1, vec![("a", end)]),
        ("ref m : M; state a; then terminate m;", 1, vec![("a", end)]),
        ("state a; then private terminate;", 1, vec![("a", end)]),
        ("state a; then action stop terminate;", 1, vec![("a", end)]),
        (
            "state a; accept M then stop; action stop terminate;",
            1,
            vec![],
        ),
    ] {
        let runs: Vec<_> = runs
            .into_iter()
            .map(|(from, to)| (from.to_owned(), to))
            .collect();
        let expected = (terminates, runs);
        assert_eq!(of_the_state(body), expected, "{body}");
    }
}
