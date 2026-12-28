//! What stands in a body that the grammar of the body has no place for.
//!
//! The parser reads the members of every body alike, so `enum def E { part def
//! P; }` came to a model that no text of the language says. Here each body is
//! held to its production (SysML 8.2.2): what it holds, by the word a member
//! begins with. A member the standard's own constraints refuse where it stands
//! -- a `subject` in a part, a `render` outside a view -- is left to them.
//!
//! The top of a file is not asked: a fragment of a model is read there.

use crate::kind::SyntaxKind::{self, *};
use crate::Diagnostic;
use crate::SyntaxNode;

/// The bodies that differ in what they hold.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    /// `PackageBody`
    Package,
    /// `DefinitionBody`, `UsageBody`, `InterfaceBody`
    Definition,
    /// `EnumerationBody`
    Enumeration,
    /// `RelationshipBody`
    Relationship,
    /// `MetadataBody`
    Metadata,
    /// `ActionBody`
    Action,
    /// `StateDefBody`, `StateUsageBody`
    State,
    /// `CalculationBody`
    Calculation,
    /// `RequirementBody`
    Requirement,
    /// `CaseBody`
    Case,
    /// `ViewDefinitionBody`, `ViewBody`
    View,
}

/// What stands in a body, as far as the bodies differ in it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Member {
    /// `AnnotatingMember`
    Annotation,
    /// A definition, a package, a dependency, an alias or an import.
    Declaration,
    /// A usage with a word for its kind or before it.
    Usage,
    /// A usage that begins with the word of a role or of what it refers to:
    /// where a body has usages, a constraint says whether it has these.
    Role,
    /// A usage of a name alone: a value of an enumeration, a setting.
    Bare,
    /// `ElementFilterMember`
    Filter,
    /// `first a;`
    Initial,
    /// `ActionNodeMember`, `GuardedSuccessionMember`
    Node,
    /// `TerminateNodeMember`
    Terminate,
    /// `TransitionUsageMember`
    Transition,
    /// `accept S then b;`, `if g then b;`: a transition out of the state before
    /// it, a step or a guarded succession elsewhere.
    Target,
    /// `ReturnParameterMember`
    Return,
    /// `ResultExpressionMember`
    Result,
}

impl Body {
    fn holds(self, member: Member) -> bool {
        use Member::*;
        let flows = matches!(self, Body::Action | Body::Calculation | Body::Case);
        match (self, member) {
            (_, Annotation) => true,
            (Body::Relationship, _) => false,
            (Body::Enumeration, member) => member == Bare,
            (_, Declaration | Bare) => true,
            (Body::Metadata, _) => false,
            (_, Usage | Role) => true,
            (_, Filter) => matches!(self, Body::Package | Body::View),
            (_, Initial | Node) => flows,
            (_, Terminate | Target) => flows || self == Body::State,
            (_, Transition) => self == Body::State,
            // the standard says who else may have one
            (_, Return | Result) => self != Body::Requirement,
        }
    }

    fn said(self) -> &'static str {
        match self {
            Body::Package => "a package",
            Body::Definition => "a definition or a usage of this kind",
            Body::Enumeration => "an enumeration, which holds its values and what is said of it",
            Body::Relationship => "a relationship, which holds what is said of it alone",
            Body::Metadata => {
                "a metadata usage, which sets the features of its definition and declares no other"
            }
            Body::Action => "an action",
            Body::State => "a state",
            Body::Calculation => "a calculation or a constraint",
            Body::Requirement => "a requirement",
            Body::Case => "a case",
            Body::View => "a view",
        }
    }
}

/// The words a node writes itself, a visibility and what stands in its nested
/// nodes left out.
fn words(node: &SyntaxNode) -> impl Iterator<Item = SyntaxKind> {
    node.children_with_tokens()
        .filter_map(|it| it.into_token())
        .map(|it| it.kind())
        .filter(|it| !it.is_trivia() && !it.is_visibility_kw())
}

/// Which body `node`, the one the braces are written in, has. `None` where the
/// grammar does not say it by a word.
fn body_of(node: &SyntaxNode) -> Option<Body> {
    let has = |any: &[SyntaxKind]| words(node).any(|it| any.contains(&it));
    match node.kind() {
        PACKAGE => return Some(Body::Package),
        DEPENDENCY | ALIAS | IMPORT | EXPOSE => return Some(Body::Relationship),
        METADATA_ANNOTATION => return Some(Body::Metadata),
        DEFINITION | USAGE | CONTROL_STMT => {}
        _ => return None,
    }
    let defines = has(&[DEF_KW]);
    if has(&[METADATA_KW]) && !defines {
        return Some(Body::Metadata);
    }
    if has(&[ENUM_KW]) && defines {
        return Some(Body::Enumeration);
    }
    if has(&[VIEW_KW]) {
        return Some(Body::View);
    }
    if has(&[STATE_KW, EXHIBIT_KW]) {
        return Some(Body::State);
    }
    if has(&[CALC_KW, CONSTRAINT_KW, ASSERT_KW]) && !has(&[SATISFY_KW]) {
        return Some(Body::Calculation);
    }
    if has(&[
        REQUIREMENT_KW,
        CONCERN_KW,
        VIEWPOINT_KW,
        OBJECTIVE_KW,
        SATISFY_KW,
        VERIFY_KW,
        FRAME_KW,
        REQUIRE_KW,
        ASSUME_KW,
    ]) {
        return Some(Body::Requirement);
    }
    if has(&[CASE_KW, ANALYSIS_KW, VERIFICATION_KW, USE_KW, INCLUDE_KW]) {
        return Some(Body::Case);
    }
    if has(&[
        ACTION_KW,
        PERFORM_KW,
        TRANSITION_KW,
        ACCEPT_KW,
        SEND_KW,
        ASSIGN_KW,
        IF_KW,
        ELSE_KW,
        WHILE_KW,
        LOOP_KW,
        UNTIL_KW,
        FOR_KW,
        TERMINATE_KW,
        ENTRY_KW,
        DO_KW,
        EXIT_KW,
        MERGE_KW,
        FORK_KW,
        JOIN_KW,
        DECIDE_KW,
    ]) {
        return Some(Body::Action);
    }
    if node.kind() == CONTROL_STMT {
        return None;
    }
    // `@M { :>> a { :>> b = 1; } }`: a setting has the body of the metadata
    // it is in (`MetadataBodyUsage = ... MetadataBody`)
    let around = node.parent().filter(|it| it.kind() == BODY);
    let around = around.and_then(|it| it.parent());
    match around.as_ref().and_then(body_of) {
        Some(Body::Metadata) => Some(Body::Metadata),
        _ => Some(Body::Definition),
    }
}

/// The words an action node begins with (`ActionNode`, SysML 8.2.2.17).
const NODES: [SyntaxKind; 11] = [
    ACCEPT_KW, SEND_KW, ASSIGN_KW, IF_KW, WHILE_KW, LOOP_KW, FOR_KW, MERGE_KW, FORK_KW, JOIN_KW,
    DECIDE_KW,
];

/// What `node` is, as a member of a body. `None` where no word tells.
fn member_of(node: &SyntaxNode) -> Option<Member> {
    let first = words(node).next();
    let has = |any: &[SyntaxKind]| words(node).any(|it| any.contains(&it));
    Some(match node.kind() {
        COMMENT_ELEM | DOCUMENTATION | REP | METADATA_ANNOTATION => Member::Annotation,
        PACKAGE | DEPENDENCY | ALIAS | IMPORT => Member::Declaration,
        FILTER => Member::Filter,
        EXPR_STMT => Member::Result,
        DEFINITION => Member::Declaration,
        USAGE if has(&[METADATA_KW]) => Member::Annotation,
        USAGE | CONTROL_STMT if has(&[TRANSITION_KW]) => Member::Transition,
        USAGE if has(&[RETURN_KW]) => Member::Return,
        USAGE if words(node).any(|it| it.is_def_kind_kw() || it.is_modifier_kw()) => {
            let only = |it: SyntaxKind| {
                !(it.is_def_kind_kw() || it.is_modifier_kw()) || matches!(it, ENUM_KW | REF_KW)
            };
            // `enum red;` is a value, `ref :>> a = 1;` a setting: told apart
            // where the body is known
            match words(node).all(only) && !(has(&[ENUM_KW]) && has(&[REF_KW])) {
                true if has(&[ENUM_KW]) => return enumerated(node),
                true => return setting(node),
                false => Member::Usage,
            }
        }
        USAGE if starts_with_a_word(first) => Member::Role,
        USAGE => Member::Bare,
        CONTROL_STMT => match first? {
            FIRST_KW if !has(&[THEN_KW]) => Member::Initial,
            THEN_KW if has(&NODES) => Member::Node,
            THEN_KW => Member::Role,
            TERMINATE_KW => Member::Terminate,
            ACCEPT_KW | IF_KW | DO_KW if has(&[THEN_KW]) => Member::Target,
            word if NODES.contains(&word) => Member::Node,
            _ => return None,
        },
        CONNECTOR_STMT => Member::Usage,
        _ => return None,
    })
}

/// `enum red;` where it stands: a value in an enumeration, a usage elsewhere.
fn enumerated(node: &SyntaxNode) -> Option<Member> {
    match around(node) {
        Some(Body::Enumeration) => Some(Member::Bare),
        _ => Some(Member::Usage),
    }
}

/// `ref :>> a = 1;` where it stands: a setting in metadata, a usage elsewhere.
fn setting(node: &SyntaxNode) -> Option<Member> {
    match around(node) {
        Some(Body::Metadata) => Some(Member::Bare),
        _ => Some(Member::Usage),
    }
}

fn around(node: &SyntaxNode) -> Option<Body> {
    body_of(&node.parent()?.parent()?)
}

/// Whether a usage begins with a word that says a role: a constraint of the
/// standard says where such a one stands.
fn starts_with_a_word(first: Option<SyntaxKind>) -> bool {
    first.is_some_and(|it| it.is_keyword() && !matches!(it, REDEFINES_KW))
}

/// The members of the bodies of `file` that the grammar has no place for.
pub(crate) fn misplaced(file: &SyntaxNode) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    for body in file.descendants().filter(|it| it.kind() == BODY) {
        let Some(kind) = body.parent().as_ref().and_then(body_of) else {
            continue;
        };
        for member in body.children() {
            let Some(what) = member_of(&member).filter(|&it| !kind.holds(it)) else {
                continue;
            };
            let first = member
                .descendants_with_tokens()
                .filter_map(|it| it.into_token())
                .find(|it| !it.kind().is_trivia() && !it.kind().is_visibility_kw());
            let Some(first) = first else { continue };
            let word = match what {
                Member::Result => "a result".to_string(),
                _ => format!("`{}`", first.text()),
            };
            errors.push(Diagnostic {
                message: format!("{word} has no place in the body of {}", kind.said()),
                range: first.text_range(),
            });
        }
    }
    errors
}
