//! `namingFeature`: what a usage that says no name is called by.

use sysml_semantics::Workspace;

#[test]
fn only_some_usages_are_called_by_what_they_refer_to() {
    let own = "P::X::a";
    let outer = "P::a";
    for (kind, said, expected) in [
        ("action a;", "perform a;", own),
        ("state a;", "exhibit a;", own),
        ("use case a;", "include a;", own),
        ("part a;", "variant a;", own),
        ("rendering a;", "render a;", outer),
        ("occurrence a;", "event a;", outer),
        ("constraint a;", "assert a;", outer),
        ("action a;", "action references a;", outer),
        ("part a;", "part b :> a;", outer),
        // what is redefined names, whatever is referred to
        ("part a;", "part :>> P::a;", own),
    ] {
        let mut ws = Workspace::new();
        let holds = match said {
            "variant a;" => "variation part def",
            "render a;" => "view def",
            _ => "part def",
        };
        let text =
            format!("package P {{ {kind} {holds} X {{ {said} ref n {{ ref m ::> a; }} }} }}");
        let file = ws.add_file("m.sysml", &text);
        ws.resolve_all();
        assert_eq!(ws.file_parse(file).errors(), [], "{text}");
        assert!(ws.unresolved().is_empty(), "{text}: {:?}", ws.unresolved());
        let last = text.rfind('a').unwrap();
        let mut led = ws.references().iter();
        let led = led
            .find(|it| usize::from(it.range.start()) == last)
            .unwrap();
        let name = |it| ws.qualified_name_of(it);
        // of one without a declared name, what it is called stands for it
        let own_one = ws.model().owner(led.target).map(name) == Some("P::X".to_string());
        assert_eq!(
            if own_one { own } else { outer },
            expected,
            "{text}: {}",
            name(led.target)
        );
    }
    for role in ["assume", "require", "verify", "frame"] {
        let kind = match role {
            "verify" => "requirement",
            "frame" => "concern",
            _ => "constraint",
        };
        let mut ws = Workspace::new();
        let text = match role {
            "verify" => format!("package P {{ {kind} a; verification def X {{ objective o {{ verify a; ref m ::> a; }} }} }}"),
            _ => format!("package P {{ {kind} a; requirement def X {{ {role} a; ref m ::> a; }} }}"),
        };
        let _ = ws.add_file("m.sysml", &text);
        ws.resolve_all();
        let last = text.rfind('a').unwrap();
        let mut led = ws.references().iter();
        let led = led
            .find(|it| usize::from(it.range.start()) == last)
            .unwrap();
        let owner = ws
            .model()
            .owner(led.target)
            .map(|it| ws.qualified_name_of(it));
        assert_ne!(owner.as_deref(), Some("P"), "{text}");
    }
}
