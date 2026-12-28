//! A time slice or a snapshot that states no type is a portion of what it
//! stands in, and has its features (SysML 7.9.3).

use sysml_semantics::Workspace;

const TYPES: &str = "attribute def Real; part def Wheel; part def Vehicle { attribute mass : Real; part wheels : Wheel; } \
    individual part def Car1 :> Vehicle; part def Ship { attribute draught : Real; }";

/// The names that lead nowhere or, of a redefinition, to what no general has,
/// and the constraints of the standard that are broken.
fn read(text: &str) -> (Vec<String>, Vec<String>) {
    let mut ws = Workspace::new();
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../sysml-stdlib/library");
    ws.load_dir(std::path::Path::new(library)).unwrap();
    let file = ws.add_file("m.sysml", &format!("package P {{ {TYPES} {text} }}"));
    ws.resolve_files(&[file]);
    assert_eq!(ws.file_parse(file).errors(), [], "{text}");
    let missed = ws.unresolved().iter().filter(|it| it.file == file);
    let mut missed: Vec<String> = missed.map(|it| it.name.clone()).collect();
    let beside = ws.redefined_beside_the_type().into_iter();
    let beside = beside.filter(|it| it.file == file);
    let whole = ws.file_parse(file).syntax().text().to_string();
    missed.extend(beside.map(|it| whole[std::ops::Range::<usize>::from(it.range)].to_string()));
    let broken = match missed.is_empty() {
        true => ws
            .check_rules(&[file])
            .violations
            .iter()
            .map(|it| it.rule.to_string())
            .collect(),
        false => Vec::new(),
    };
    (missed, broken)
}

#[test]
fn a_portion_has_the_features_of_what_it_is_a_portion_of() {
    for text in [
        // of the instances of a definition
        "part def V :> Vehicle { snapshot s { attribute :>> mass; } }",
        "part def V :> Vehicle { timeslice part s { attribute m redefines mass; } }",
        // of the definition of a usage, stated, inherited or by redefinition
        "part v : Vehicle { snapshot s { attribute :>> mass; } }",
        "part v : Vehicle { snapshot part s { part :>> wheels; } }",
        "part v : Vehicle; part w :> v { snapshot s { attribute :>> mass; } }",
        "part def Fleet { part lead : Vehicle; } part f : Fleet { part :>> lead { snapshot s { attribute :>> mass; } } }",
        // through any depth
        "individual part a : Car1 { timeslice t { snapshot s { attribute :>> mass; } } }",
        "individual part a : Car1 { timeslice t { timeslice u { snapshot s { attribute m redefines mass = mass; } } } }",
        // and beside what it subsets or redefines
        "part def V :> Vehicle { timeslice t; } part v : V { timeslice :>> t { attribute :>> mass; } }",
    ] {
        assert_eq!(read(text), (vec![], vec![]), "{text}");
    }
}

#[test]
fn a_portion_that_states_a_type_keeps_to_it() {
    for (text, name) in [
        (
            "part def V :> Vehicle { snapshot part s : Ship { attribute :>> mass; } }",
            "mass",
        ),
        (
            "part v : Vehicle { timeslice part t : Ship { snapshot s { attribute :>> mass; } } }",
            "mass",
        ),
        // what is no portion has nothing of what it stands in
        (
            "part def V :> Vehicle { part s { attribute :>> mass; } }",
            "mass",
        ),
        (
            "part v : Vehicle { part s { attribute :>> mass; } }",
            "mass",
        ),
    ] {
        assert_eq!(read(text).0, [name], "{text}");
    }
    let text = "part v : Vehicle { snapshot part s : Ship { attribute :>> draught; } }";
    assert_eq!(read(text).0, Vec::<String>::new());
}
