//! Names written inside expressions.
//!
//! A constraint body, the result of a `calc`, the value after `=` -- the
//! names in them are references like any other, and until they were
//! resolved a typo in one was a model the toolchain called sound.

use sysml_model::ElementKind;
use sysml_semantics::Workspace;

fn resolved(text: &str) -> Vec<String> {
    let mut ws = Workspace::new();
    let file = ws.add_file("e.sysml", text);
    ws.resolve_files(&[file]);
    ws.unresolved().iter().map(|u| u.name.clone()).collect()
}

#[test]
fn a_name_in_a_value_a_body_or_a_constraint_is_a_reference() {
    let unresolved = resolved(
        "package P {\n\
         \tattribute def Number;\n\
         \tpart def Thing { attribute size : Number; }\n\
         \tattribute shared : Number;\n\
         \tpart t : Thing;\n\
         \tattribute good : Number = shared;\n\
         \tattribute chained : Number = t.size;\n\
         \tattribute bad : Number = notDeclared;\n\
         \tattribute deep : Number = t.notAMember;\n\
         \trequirement def R {\n\
         \t\tsubject s : Thing;\n\
         \t\trequire constraint { s.size > 0 }\n\
         \t\trequire constraint { s.absent > 0 }\n\
         \t}\n\
         \tcalc def C { in n : Number; n + shared }\n\
         \tcalc def D { in n : Number; n + missingHere }\n\
         }\n",
    );
    assert_eq!(
        unresolved,
        ["notDeclared", "t.notAMember", "s.absent", "missingHere",]
    );
}

#[test]
fn what_an_expression_names_elsewhere_is_left_alone() {
    // An argument names a parameter of what is called, and is not looked
    // up here; a body expression's names are its own parameters, which are
    // looked up and found. What a step off a call names is looked for in
    // what the call returns -- `whatever` is no member of it -- and `select`
    // is the library's, which this workspace has none of.
    let unresolved = resolved(
        "package P {\n\
         \tattribute def Number;\n\
         \tattribute list : Number;\n\
         \tcalc def F { in arg : Number; arg }\n\
         \tattribute named : Number = F(arg = 1);\n\
         \tattribute picked : Number = list->select { in each; each > 0 };\n\
         \tattribute filtered : Number = list.?{ in each; each > 0 };\n\
         \tattribute stepped : Number = F(1).whatever;\n\
         \tattribute positional : Number = F(list);\n\
         }\n",
    );
    assert_eq!(unresolved, ["select", "whatever"]);
}

#[test]
fn a_named_connection_is_something_the_model_can_name() {
    // `connection k connect a to b` must not read `k` as a reference, or
    // the connection has no name and nothing can reach what it holds.
    let unresolved = resolved(
        "package P {\n\
         \tattribute def Number;\n\
         \tpart def T;\n\
         \tpart a : T;\n\
         \tpart b : T;\n\
         \tconnection k connect a to b { attribute rate : Number; }\n\
         \tbinding v bind a = b;\n\
         \tallocation w allocate a to b;\n\
         \tattribute reached : Number = k.rate;\n\
         \tattribute alsoReached = v;\n\
         \tattribute andW = w;\n\
         }\n",
    );
    assert!(unresolved.is_empty(), "{unresolved:?}");
}

#[test]
fn kerml_writes_new_too() {
    // `new A(x)` in KerML lexed `new` as a name, which left the corpus
    // with a reference to something that does not exist.
    let mut ws = Workspace::new();
    let file = ws.add_file(
        "e.kerml",
        "package P {\n\
         \tclass A { feature x; }\n\
         \tbehavior B { in feature x; out feature : A = new A(x); }\n\
         }\n",
    );
    ws.resolve_files(&[file]);
    let unresolved: Vec<&str> = ws.unresolved().iter().map(|u| u.name.as_str()).collect();
    assert!(unresolved.is_empty(), "{unresolved:?}");
}

#[test]
fn a_value_that_is_only_a_name_says_what_it_names() {
    // `= ledPinNumber` is a reference to a feature, not a computation.
    // The model reifies it as the standard's FeatureReferenceExpression
    // so that a reader can follow the name without resolving it again.
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    let file = ws.add_file(
        "e.sysml",
        "package P {\n\
         \tattribute def Number;\n\
         \tattribute pinNumber : Number = 13;\n\
         \tattribute pin : Number = pinNumber;\n\
         \tattribute computed : Number = pinNumber + 1;\n\
         }\n",
    );
    ws.resolve_files(&[file]);
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());

    let model = ws.model();
    let named = |want: &str| {
        model
            .ids()
            .find(|&id| model.name(id) == Some(want))
            .expect("declared")
    };
    let value_of = |usage| {
        model
            .owned(usage)
            .iter()
            .copied()
            .find(|&child| model.kind(child) == ElementKind::FeatureValue)
            .and_then(|membership| model.maybe(membership, "value")?.as_id())
            .expect("a declared value")
    };

    let reference = value_of(named("pin"));
    assert_eq!(
        model.kind(reference),
        ElementKind::FeatureReferenceExpression
    );
    assert_eq!(
        model.maybe(reference, "referent"),
        Some(&Value::Ref(named("pinNumber")))
    );

    // anything more than a name is the invocation it is written as,
    // and names nothing itself
    let computed = value_of(named("computed"));
    assert_eq!(model.kind(computed), ElementKind::OperatorExpression);
    assert_eq!(model.maybe(computed, "referent"), None);
}

#[test]
fn a_verification_case_says_what_it_verifies() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    let file = ws.add_file(
        "v.sysml",
        "package P {\n\
         \tpart def Thing;\n\
         \trequirement def R { subject t : Thing; }\n\
         \trequirement def R2 { subject t : Thing; }\n\
         \tverification def V {\n\
         \t\tsubject t : Thing;\n\
         \t\tobjective {\n\
         \t\t\tverify R;\n\
         \t\t\tverify R2;\n\
         \t\t}\n\
         \t}\n\
         }\n",
    );
    ws.resolve_files(&[file]);
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());

    let model = ws.model();
    let named = |want: &str| {
        model
            .ids()
            .find(|&id| model.name(id) == Some(want))
            .expect("declared")
    };
    let case = named("V");
    assert_eq!(model.kind(case), ElementKind::VerificationCaseDefinition);
    assert_eq!(
        model.maybe(case, "verifiedRequirement"),
        Some(&Value::RefList(vec![named("R"), named("R2")]))
    );
}

#[test]
fn a_verification_of_nothing_is_reported() {
    let unresolved = resolved(
        "package P {\n\
         \tpart def Thing;\n\
         \tverification def V {\n\
         \t\tsubject t : Thing;\n\
         \t\tobjective { verify NoSuchRequirement; }\n\
         \t}\n\
         }\n",
    );
    assert_eq!(unresolved, ["NoSuchRequirement"]);
}

/// `$` is the global namespace, and a name that starts there means the
/// same thing wherever it is written -- in an expression as much as in
/// a typing. Without it the name below reads as the `P` next door.
#[test]
fn a_name_written_from_the_root_starts_at_the_root() {
    let text = "package P {\n\
                \tattribute x;\n\
                }\n\
                package Q {\n\
                \tpackage P { attribute x; }\n\
                \tattribute a = $::P::x;\n\
                }\n";
    let mut ws = Workspace::new();
    let file = ws.add_file("e.sysml", text);
    ws.resolve_files(&[file]);
    assert_eq!(ws.unresolved().len(), 0, "{:?}", ws.unresolved());
    let at = ws
        .reference_at(
            0,
            sysml_syntax::TextSize::from(text.find("::x").unwrap() as u32 + 2),
        )
        .expect("the name in the value is a reference");
    assert_eq!(ws.qualified_name_of(at.target), "P::x");
}

/// "OperatorExpressions provide a shorthand notation for
/// InvocationExpressions that invoke a Function from the Kernel Function
/// Library": `a + b` invokes `DataFunctions::'+'`, hands it two
/// arguments through parameters that redefine the ones it takes, and
/// comes to what that function hands back.
#[test]
fn an_operator_invokes_the_function_the_specification_names_for_it() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    ws.add_file(
        "functions.kerml",
        "standard library package Vals {\n\tdatatype Num;\n}\n\
         standard library package DataFunctions {\n\
         \tprivate import Vals::Num;\n\
         \tfunction '+' { in x : Num; in y : Num; return : Num; }\n}\n",
    );
    ws.add_file(
        "m.sysml",
        "package P {\n\
         \tattribute a : Vals::Num;\n\
         \tattribute b : Vals::Num;\n\
         \tattribute c = a + b;\n}\n",
    );
    ws.resolve_all();
    let named = |ws: &Workspace, want: &str| {
        ws.model()
            .ids()
            .find(|&id| ws.qualified_name_of(id) == want)
            .unwrap_or_else(|| panic!("`{want}` is declared"))
    };
    let value_of = |ws: &Workspace, of: &str| {
        let usage = named(ws, of);
        ws.model()
            .owned(usage)
            .iter()
            .copied()
            .find(|&child| ws.model().kind(child) == ElementKind::FeatureValue)
            .and_then(|membership| ws.model().maybe(membership, "value")?.as_id())
            .expect("a declared value")
    };
    let plus = value_of(&ws, "P::c");
    assert_eq!(ws.model().kind(plus), ElementKind::OperatorExpression);

    // an operator names no membership for what it invokes:
    // `OperatorExpression::instantiatedType()` resolves the symbol
    // against the function library instead
    assert!(
        !ws.model()
            .owned(plus)
            .iter()
            .any(|&it| ws.model().kind(it) == ElementKind::Membership),
        "the function is named by the operator, not by a membership"
    );
    assert_eq!(
        ws.qualified_name_of(named(&ws, "DataFunctions::+")),
        "DataFunctions::+"
    );

    // each argument redefines the parameter it is handed to, in order
    let redefines = |ws: &Workspace, feature: sysml_model::ElementId| {
        ws.model()
            .owned(feature)
            .iter()
            .copied()
            .find(|&it| ws.model().kind(it) == ElementKind::Redefinition)
            .and_then(|it| ws.model().maybe(it, "redefinedFeature")?.as_id())
            .map(|to| ws.qualified_name_of(to))
    };
    let arguments: Vec<sysml_model::ElementId> = ws
        .model()
        .owned(plus)
        .iter()
        .copied()
        .filter(|&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("in")))
        .collect();
    assert_eq!(
        arguments
            .iter()
            .map(|&it| redefines(&ws, it))
            .collect::<Vec<_>>(),
        vec![
            Some("DataFunctions::+::x".to_string()),
            Some("DataFunctions::+::y".to_string())
        ]
    );

    // and what the expression comes to is what the function hands back
    let result = ws
        .model()
        .owned(plus)
        .iter()
        .copied()
        .find(|&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("out")))
        .expect("the expression hands its value back");
    assert!(
        redefines(&ws, result).is_some(),
        "the result redefines the function's own"
    );
}

/// `F(q = 1, p = a)` says which parameter each argument is for, so the
/// order says nothing; `new A(...)` hands its arguments to the thing it
/// constructs rather than to itself.
#[test]
fn an_argument_that_names_its_parameter_is_read_by_the_name() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "package P {\n\
         \tattribute def A { attribute x; attribute y; }\n\
         \tattribute a : A;\n\
         \tcalc def F { in p : A; in q : A; return : A; }\n\
         \tattribute g = F(q = a, p = a);\n\
         \tattribute h = new A(y = a, x = a);\n}\n",
    );
    ws.resolve_all();
    let named = |ws: &Workspace, want: &str| {
        ws.model()
            .ids()
            .find(|&id| ws.qualified_name_of(id) == want)
            .unwrap_or_else(|| panic!("`{want}` is declared"))
    };
    let value_of = |ws: &Workspace, of: &str| {
        ws.model()
            .owned(named(ws, of))
            .iter()
            .copied()
            .find(|&child| ws.model().kind(child) == ElementKind::FeatureValue)
            .and_then(|membership| ws.model().maybe(membership, "value")?.as_id())
            .expect("a declared value")
    };
    let redefines = |ws: &Workspace, feature: sysml_model::ElementId| {
        ws.model()
            .owned(feature)
            .iter()
            .copied()
            .find(|&it| ws.model().kind(it) == ElementKind::Redefinition)
            .and_then(|it| ws.model().maybe(it, "redefinedFeature")?.as_id())
            .map(|to| ws.qualified_name_of(to))
    };

    // written `q` first, and `q` is what it redefines
    let call = value_of(&ws, "P::g");
    assert_eq!(ws.model().kind(call), ElementKind::InvocationExpression);
    let arguments: Vec<sysml_model::ElementId> = ws
        .model()
        .owned(call)
        .iter()
        .copied()
        .filter(|&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("in")))
        .collect();
    assert_eq!(
        arguments
            .iter()
            .map(|&it| redefines(&ws, it))
            .collect::<Vec<_>>(),
        vec![Some("P::F::q".to_string()), Some("P::F::p".to_string())]
    );

    // `ConstructorResult : Feature = ArgumentList` -- the arguments are
    // the result's, and the constructor owns nothing else
    let construction = value_of(&ws, "P::h");
    assert_eq!(
        ws.model().kind(construction),
        ElementKind::ConstructorExpression
    );
    let result = ws
        .model()
        .owned(construction)
        .iter()
        .copied()
        .find(|&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("out")))
        .expect("a constructor hands back what it constructs");
    assert_eq!(
        ws.model()
            .owned(result)
            .iter()
            .filter(|&&it| ws.model().kind(it) == ElementKind::Feature)
            .count(),
        2,
        "both arguments are the result's"
    );
}

/// `accept ... when c` waits for what a trigger function returns, and
/// which of the three it invokes is what the keyword says: "Return one
/// of the Functions TriggerWhen, TriggerAt or TriggerAfter ... depending
/// on whether the kind ... is when, at or after, respectively."
#[test]
fn an_accept_that_waits_invokes_the_trigger_its_keyword_names() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    ws.add_file(
        "triggers.kerml",
        "standard library package Triggers {\n\
         \tfunction TriggerWhen { in changeExpression; return : Triggers; }\n\
         \tfunction TriggerAt { in timeInstant; return : Triggers; }\n\
         \tfunction TriggerAfter { in duration; return : Triggers; }\n}\n",
    );
    ws.add_file(
        "m.sysml",
        "action def A {\n\
         \tattribute ready;\n\
         \taction x;\n\
         \tthen accept when ready;\n}\n",
    );
    ws.resolve_all();
    let model = ws.model();
    let trigger = model
        .ids()
        .find(|&id| model.kind(id) == ElementKind::TriggerInvocationExpression)
        .expect("the accept waits for a trigger");
    assert_eq!(
        model.get(trigger, "kind"),
        Some(&Value::EnumLit("when")),
        "the keyword says which"
    );
    // the kind says which function that is, and no membership names it
    let argument = model.owned(trigger)[0];
    assert_eq!(model.kind(argument), ElementKind::Feature);
    let parameter = model
        .owned(argument)
        .iter()
        .find_map(|&it| model.maybe(it, "redefinedFeature").and_then(Value::as_id))
        .expect("the argument is one of the function the trigger invokes");
    assert_eq!(
        ws.qualified_name_of(parameter),
        "Triggers::TriggerWhen::changeExpression"
    );
    // and it hands the change expression over as its argument
    assert_eq!(
        ws.model()
            .owned(trigger)
            .iter()
            .filter(|&&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("in")))
            .count(),
        1
    );
}

/// What an expression comes to, where the notation says it without
/// returning it: `x as T` selects the instances of `T`, `new A(...)`
/// constructs an `A`, and `e.f` chains to `f`.
#[test]
fn an_expression_comes_to_what_it_names() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    ws.add_file(
        "functions.kerml",
        "standard library package Base {\n\tclassifier Anything;\n}\n\
         standard library package BaseFunctions {\n\
         \tprivate import Base::Anything;\n\
         \tfunction 'as' { in seq : Anything; return : Anything; }\n}\n",
    );
    ws.add_file(
        "m.sysml",
        "package P {\n\
         \tpart def A { part f; }\n\
         \tpart a;\n\
         \tattribute cast = a as A;\n\
         \tattribute made = new A();\n}\n",
    );
    ws.resolve_all();
    let named = |ws: &Workspace, want: &str| {
        ws.model()
            .ids()
            .find(|&id| ws.qualified_name_of(id) == want)
            .unwrap_or_else(|| panic!("`{want}` is declared"))
    };
    let comes_to = |ws: &mut Workspace, of: &str| {
        let usage = named(ws, of);
        let expression = ws
            .model()
            .owned(usage)
            .iter()
            .copied()
            .find(|&it| ws.model().kind(it) == ElementKind::FeatureValue)
            .and_then(|it| ws.model().maybe(it, "value")?.as_id())
            .expect("a declared value");
        let result = ws
            .model()
            .owned(expression)
            .iter()
            .copied()
            .find(|&it| ws.model().maybe(it, "direction") == Some(&Value::EnumLit("out")))
            .expect("the expression hands its value back");
        ws.supertypes(result)
            .into_iter()
            .map(|up| ws.qualified_name_of(up))
            .collect::<Vec<_>>()
    };
    assert!(
        comes_to(&mut ws, "P::cast").contains(&"P::A".to_string()),
        "a cast comes to the type it casts to"
    );
    assert!(
        comes_to(&mut ws, "P::made").contains(&"P::A".to_string()),
        "a construction comes to what it constructs"
    );
}

/// `MetadataAccessExpression = ElementReferenceMember '.' 'metadata'`
/// reads the metadata of what it names. `metadata` is a keyword rather
/// than a name, so `Foo.metadata` must be parsed specially or it is a
/// parse error and the construct has nothing standing for it.
#[test]
fn a_metadata_access_names_the_element_it_reads() {
    use sysml_model::{ElementKind, Value};

    let mut ws = Workspace::new();
    let source = "package P {\n\tmetadata def Foo;\n\tattribute m = Foo.metadata;\n}\n";
    assert!(
        sysml_syntax::parse(source).ok(),
        "`Foo.metadata` is SysML the parser reads"
    );
    let file = ws.add_file("m.sysml", source);
    ws.resolve_all();
    let model = ws.model();
    let access = model
        .ids()
        .find(|&id| model.kind(id) == ElementKind::MetadataAccessExpression)
        .expect("the access is built");
    // the one membership it owns names what it reads, which is what
    // `validateMetadataAccessExpressionReferencedElement` asks for
    let names_it = model.owned(access)[0];
    assert_eq!(model.kind(names_it), ElementKind::Membership);
    let read = model
        .get(names_it, "memberElement")
        .and_then(Value::as_id)
        .expect("what it reads is named");
    assert_eq!(ws.qualified_name_of(read), "P::Foo");

    // The official corpus writes no metadata access at all, so the
    // constraint about one is asked of nothing there and holding it is
    // this test's job: it wants a membership that is not a feature
    // membership, which is the one naming what is read.
    let checked = ws.check_rules(&[file]);
    assert!(
        checked
            .held
            .contains(&"validateMetadataAccessExpressionReferencedElement"),
        "{checked:?}"
    );
    assert!(
        checked.violations.is_empty(),
        "a metadata access reading a metadata definition is sound: {:?}",
        checked.violations
    );
}

/// Every form an expression is written in, in every place the notation
/// has for one, read with the standard library: none breaks a constraint
/// the standard holds expressions to.
#[test]
fn no_form_of_an_expression_breaks_a_constraint() {
    let forms = [
        "main.hold.crates.books == room",
        "main.room > hold.room",
        "size((all Crate)->select { in crate : Crate; crate.books == room }) <= 2",
        "(all Crate)->forAll { in crate : Crate; crate.books <= room }",
        "crates.books->reduce NumericalFunctions::'+' == room",
        "load istype Crate",
        "load hastype Crate",
        "(load as Crate).books > 2",
        "(room + 1) * -2 < 0",
        "(1, 2, 3)#(2) == room",
        "crates#(1).books == room",
        "not true and false or (room > 1 implies room >= 1)",
        "true",
        "(if room > 1 ? 1 else 2) == 1",
        "null == null",
        "room ?? 3 == 3",
    ];
    let mut ws = Workspace::new();
    ws.load_dir(&sysml_corpus::library())
        .expect("the library loads");
    ws.resolve_all();
    for form in forms {
        let text = format!(
            "package Yard {{\n\
             \tprivate import ScalarValues::*;\n\
             \tprivate import ControlFunctions::*;\n\
             \tprivate import SequenceFunctions::size;\n\
             \tpart def Crate {{ attribute books : Natural; }}\n\
             \tpart def Hold {{ part crates : Crate; attribute room : Natural; }}\n\
             \tpart def Ship {{ part hold : Hold; attribute room : Natural; }}\n\
             \tpart def Dock {{\n\
             \t\tattribute room : Natural;\n\
             \t\tpart main : Ship;\n\
             \t\tpart hold : Hold;\n\
             \t\tpart load;\n\
             \t\tpart crates : Crate[*];\n\
             \t\tconstraint kept {{ {form} }}\n\
             \t\tcalc told {{ {form} }}\n\
             \t\tattribute held : Boolean = {form};\n\
             \t}}\n\
             \taction def Work {{\n\
             \t\tattribute room : Natural;\n\
             \t\tpart main : Ship;\n\
             \t\tpart hold : Hold;\n\
             \t\tpart load;\n\
             \t\tpart crates : Crate[*];\n\
             \t\tif {form} {{ action a; }}\n\
             \t\twhile {form} {{ action b; }}\n\
             \t}}\n\
             }}\n"
        );
        let file = ws.add_file("yard.sysml", &text);
        ws.resolve_files(&[file]);
        let found = ws.findings(&[file]);
        assert!(found.syntax.is_empty(), "{form}: {found:?}");
        assert!(found.names.is_empty(), "{form}: {found:?}");
        let violations = ws.check_rules(&[file]).violations;
        let said: Vec<&str> = violations.iter().map(|it| it.rule).collect();
        assert_eq!(said, Vec::<&str>::new(), "{form}");
    }
}

/// `a.b.c` says which `c`: it hands over `a` and chains to `b.c`, in the
/// same way wherever an expression is written.
#[test]
fn a_dotted_name_keeps_every_step() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "part def C { attribute n; } part def B { part c : C; } part def A { part b : B; }\n\
         part one : A; part two : A;\n\
         part x { attribute p = one.b.c.n; attribute q = two.b; }\n\
         requirement r; part y { satisfy r by one.b; satisfy r by two; verify r; }\n",
    );
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    let model = ws.model();
    let name = |id| model.name(id).unwrap().to_string();
    let named = |of: &str| model.ids().find(|&it| model.name(it) == Some(of)).unwrap();
    let value = |of| {
        let value = model.owned(of).iter().copied();
        let mut value = value.filter(|&it| model.kind(it) == ElementKind::FeatureValue);
        model
            .maybe(value.next().unwrap(), "value")
            .unwrap()
            .as_id()
            .unwrap()
    };
    for (of, first, steps) in [("p", "one", vec!["b", "c", "n"]), ("q", "two", vec!["b"])] {
        let chain = value(named(of));
        assert_eq!(model.kind(chain), ElementKind::FeatureChainExpression);
        let argument = model.owned(chain)[0];
        let from = sysml_model::feature_named(model, value(argument)).unwrap();
        assert_eq!(name(from), first);
        let to = sysml_model::chained_to(model, chain).unwrap();
        assert_eq!(to.into_iter().map(name).collect::<Vec<_>>(), steps);
    }
    // each satisfaction refers to the requirement and not to the other
    // one, and says by its subject what satisfies it
    let of = |kind| model.ids().filter(move |&it| model.kind(it) == kind);
    let satisfied: Vec<(String, String)> = of(ElementKind::SatisfyRequirementUsage)
        .map(|it| {
            let owned = model.owned(it);
            let refers = owned
                .iter()
                .find_map(|&it| model.referenced_feature(it))
                .unwrap();
            let subject = owned.iter().copied();
            let mut subject = subject.filter(|&it| model.kind(it) == ElementKind::ReferenceUsage);
            let by = value(subject.next().unwrap());
            (
                name(refers),
                name(sysml_model::feature_named(model, by).unwrap()),
            )
        })
        .collect();
    let pair = |one: &str, other: &str| (one.to_string(), other.to_string());
    assert_eq!(satisfied, [pair("r", "b"), pair("r", "two")]);
}

/// What a name is borrowed from is not found by the borrowed name: of two
/// usages that name the same, neither is what the other names.
#[test]
fn two_usages_that_refer_to_one_do_not_refer_to_each_other() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "action s; part x { perform s; perform s; event s; event s; }\n",
    );
    ws.resolve_all();
    let model = ws.model();
    let s = model.ids().find(|&it| model.name(it) == Some("s")).unwrap();
    let referred: Vec<_> = model
        .ids()
        .filter_map(|it| model.referenced_feature(it))
        .collect();
    assert_eq!(referred, [s, s, s, s]);
}

/// A transition's inline effect has the type written for it, and its
/// trigger's payload has its own alone.
#[test]
fn an_effect_without_a_name_has_its_type() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "item def Go; action def D; state def L { state a; state b;\n\
         transition t first a accept Go do action : D then b; }\n",
    );
    ws.resolve_all();
    let model = ws.model();
    let mut typed: Vec<_> = model
        .ids()
        .filter(|&it| model.kind(it) == ElementKind::FeatureTyping)
        .map(|it| {
            let ty = model.maybe(it, "type").unwrap().as_id().unwrap();
            (
                model.kind(model.owner(it).unwrap()).name(),
                model.name(ty).unwrap(),
            )
        })
        .collect();
    typed.sort_unstable();
    assert_eq!(
        typed,
        [("PerformActionUsage", "D"), ("ReferenceUsage", "Go")]
    );
}

/// The library keeps the constraints of the standard it is part of: what
/// it says of itself with `that` and `self` is of features.
#[test]
fn the_library_breaks_no_constraint_an_expression_is_held_to() {
    let mut ws = Workspace::new();
    let files = ws
        .load_dir(&sysml_corpus::library())
        .expect("the library loads");
    ws.resolve_all();
    assert!(files > 0);
    let all: Vec<usize> = (0..ws.file_count()).collect();
    let said: Vec<String> = ws
        .check_rules(&all)
        .violations
        .iter()
        .map(|it| format!("{} {}", it.rule, ws.qualified_name_of(it.element)))
        .collect();
    assert_eq!(said, Vec::<String>::new());
}

/// With the library at hand `a.b` still names `b`, and not the function `'.'`
/// that every chain invokes.
#[test]
fn a_chain_names_its_feature_with_the_library_too() {
    let mut ws = Workspace::new();
    ws.load_dir(&sysml_corpus::library())
        .expect("the library loads");
    let file = ws.add_file(
        "m.sysml",
        "part def B { attribute n; } part one : B; part x { attribute p = one.n; }\n",
    );
    ws.resolve_files(&[file]);
    let model = ws.model();
    let roots = ws.file_roots(file).to_vec();
    let own = roots.iter().flat_map(|&it| model.descendants(it));
    let chain = own
        .into_iter()
        .find(|&it| model.kind(it) == ElementKind::FeatureChainExpression)
        .unwrap();
    let to = sysml_model::chained_to(model, chain).unwrap();
    let to: Vec<_> = to.into_iter().map(|it| model.name(it)).collect();
    assert_eq!(to, [Some("n")]);
}

/// A transition owns what its production writes, in that order: the source it
/// names, a parameter, the trigger with its own, the guard, the effect and a
/// succession that is a member and no feature (SysML 8.2.2.18.3). What the
/// language adds to that says so of itself.
#[test]
fn a_transition_owns_what_its_production_writes() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "item def Go; part def Box { state shut; } state def L { state off; state on; part box : Box;\n\
         transition t first off accept g : Go if true do action a then on { action n; }\n\
         transition u first box.shut then on; }\n",
    );
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    let model = ws.model();
    let named = |of: &str| model.ids().find(|&it| model.name(it) == Some(of)).unwrap();
    let owned = |of| {
        let owned = model.owned(of).iter();
        let kinds = owned.map(|&it| (model.kind(it), sysml_model::membership_kind(model, it)));
        kinds.collect::<Vec<_>>()
    };
    let transition = named("t");
    let kinds = owned(transition);
    use ElementKind::*;
    assert_eq!(kinds[0].0, Membership);
    assert_eq!(
        kinds[1..].iter().map(|it| it.0).collect::<Vec<_>>(),
        [
            ReferenceUsage,
            ReferenceUsage,
            AcceptActionUsage,
            LiteralBoolean,
            PerformActionUsage,
            Succession,
            ActionUsage
        ]
    );
    assert_eq!(kinds[6].1, OwningMembership);
    let source = model.maybe(model.owned(transition)[0], "memberElement");
    assert_eq!(source.unwrap().as_id(), Some(named("off")));

    // the first end reaches the source, and nobody wrote that it does
    let implied = |of| {
        model
            .owned(of)
            .iter()
            .any(|&it| model.flag(it, "isImplied"))
    };
    for (transition, from) in [(transition, "off"), (named("u"), "shut")] {
        let succession = sysml_model::transition_succession(model, transition).unwrap();
        let ends = model.owned(succession);
        let ends: Vec<_> = ends
            .iter()
            .copied()
            .filter(|&it| model.flag(it, "isEnd"))
            .collect();
        assert!(implied(ends[0]) && !implied(ends[1]));
        let last = |end| sysml_model::end_reaches(model, end).last().copied();
        let names = ends
            .iter()
            .map(|&it| model.name(last(it).unwrap()).unwrap());
        assert_eq!(names.collect::<Vec<_>>(), [from, "on"]);
    }
    // the second parameter subsets the payload by the same rule
    assert!(implied(model.owned(transition)[2]));

    // a chain is a feature the transition owns as a member
    assert_eq!(owned(named("u"))[0], (Feature, OwningMembership));
}

/// The braces of an effect without a name are the effect's, and the
/// transition goes on behind them; a state's own `do action { .. }` stays.
#[test]
fn an_effect_without_a_name_has_its_body() {
    let mut ws = Workspace::new();
    let file = ws.add_file(
        "m.sysml",
        "action def D; state def L { do action { action w; } state off; state on;\n\
         transition t first off do action { action k; } then on;\n\
         transition u first on do action : D { action q; } then off { action r; } }\n",
    );
    ws.resolve_all();
    let found = ws.findings(&[file]);
    assert!(
        found.syntax.is_empty() && found.names.is_empty(),
        "{found:?}"
    );
    let model = ws.model();
    let named = |of: &str| model.ids().find(|&it| model.name(it) == Some(of)).unwrap();
    let holder = |of: &str| model.owner(named(of)).unwrap();
    for (transition, inner, to) in [("t", "k", "on"), ("u", "q", "off")] {
        let transition = named(transition);
        let effect = model.maybe(transition, "effectAction").unwrap().as_ids();
        assert_eq!(effect.unwrap(), [holder(inner)]);
        assert_eq!(model.owner(holder(inner)), Some(transition));
        let succession = sysml_model::transition_succession(model, transition).unwrap();
        let related = model.maybe(succession, "relatedFeature").unwrap().as_ids();
        assert_eq!(related.unwrap().last(), Some(&named(to)));
    }
    assert_eq!(holder("r"), named("u"));
    assert_eq!(model.owner(holder("w")), Some(named("L")));
}

/// `assign b.c.n := 1` is handed `b` and names `c.n` of it (SysML 8.2.2.17.5):
/// which `n` is given the value is in the model.
#[test]
fn what_an_assignment_reaches_through_is_kept() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "part def C { attribute n; } part def B { part c : C; attribute m; }\n\
         action def A { part one : B; part two : B; attribute k;\n\
         assign one.c.n := 1; assign two.m := 2; assign k := that; }\n",
    );
    ws.resolve_all();
    assert!(ws.unresolved().is_empty(), "{:?}", ws.unresolved());
    let model = ws.model();
    let name = |id| model.name(id).unwrap();
    let assigned = model
        .ids()
        .filter(|&it| model.kind(it) == ElementKind::AssignmentActionUsage);
    let assigned: Vec<_> = assigned
        .map(|it| {
            let target = model.owned(it)[0];
            assert_eq!(model.kind(target), ElementKind::ReferenceUsage);
            let through = sysml_model::handed_expression(model, target);
            let through = through.and_then(|it| sysml_model::feature_named(model, it));
            let steps = sysml_model::chained_to(model, it).unwrap();
            let steps = steps.into_iter().map(name).collect::<Vec<_>>();
            (through.map(name), steps.join("."))
        })
        .collect();
    let said = |through, steps: &str| (through, steps.to_string());
    assert_eq!(
        assigned,
        [
            said(Some("one"), "c.n"),
            said(Some("two"), "m"),
            said(None, "k")
        ]
    );
}

/// An argument that names its parameter says which it is; one that stands in
/// its place leaves that to be inferred.
#[test]
fn a_named_argument_is_no_implied_one() {
    let mut ws = Workspace::new();
    ws.add_file(
        "m.sysml",
        "calc def F { in p; in q; return r; } attribute def D { attribute m; }\n\
         part x { attribute one = F(q = 1, p = 2); attribute two = F(1, 2); attribute three = new D(m = 1); }\n",
    );
    ws.resolve_all();
    let model = ws.model();
    let of = |name: &str| {
        let holder = model
            .ids()
            .find(|&it| model.name(it) == Some(name))
            .unwrap();
        let below = model.descendants(holder).into_iter();
        let below = below.filter(|&it| model.kind(it) == ElementKind::Redefinition);
        let named = |it| model.redefined_feature(it).and_then(|it| model.name(it));
        let all = below.map(|it| (named(it), model.flag(it, "isImplied")));
        all.filter(|it| it.0 != Some("r")).collect::<Vec<_>>()
    };
    assert_eq!(of("one"), [(Some("q"), false), (Some("p"), false)]);
    assert_eq!(of("two"), [(Some("p"), true), (Some("q"), true)]);
    assert_eq!(of("three"), [(Some("m"), false)]);
}

/// A name in an argument is looked up outside the invocation, whatever the
/// parameters of what is invoked have (KerML 8.2.3.5.1); and a chain that is
/// what a calculation comes to is featured where its first step is.
#[test]
fn what_an_argument_names_is_no_member_of_what_is_invoked() {
    let mut ws = Workspace::new();
    ws.load_dir(&sysml_corpus::library())
        .expect("the library loads");
    ws.resolve_all();
    for (text, of) in [
        (
            "part def D { attribute n; } part def C { part source : D; part target : D;\n\
             constraint held { target.n == source.n } }\n",
            "C",
        ),
        (
            "part def Life { attribute n; } part def Loan { part life : Life; }\n\
             calc def Renewals { in loan : Loan; loan.life.n }\n",
            "Renewals",
        ),
    ] {
        let mut ws = ws.clone();
        let file = ws.add_file("m.sysml", text);
        ws.resolve_files(&[file]);
        let said = ws.check_rules(&[file]).violations;
        let said: Vec<_> = said.iter().map(|it| it.rule).collect();
        assert_eq!(said, Vec::<&str>::new(), "{text}");
        let model = ws.model();
        let roots = ws.file_roots(file).to_vec();
        let own: Vec<_> = roots.iter().flat_map(|&it| model.descendants(it)).collect();
        let mut own = own.into_iter();
        let holder = own.find(|&it| model.name(it) == Some(of)).unwrap();
        for it in model.descendants(holder) {
            if model.kind(it) == ElementKind::FeatureReferenceExpression {
                let from = sysml_model::feature_named(model, it).unwrap();
                assert_eq!(model.owner(from), Some(holder), "{text}");
            }
        }
    }
}
