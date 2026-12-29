//! A reserved word written where a declaration has its name.
//!
//! Both notations reserve their keywords, and a name spelled like one is
//! written in single quotes: `ref action 'join' : A;`. The parser says so
//! where a definition is named ([`crate::parser`], `keyword_as_name`),
//! where the name is the one thing that belongs after `def`. A usage's
//! name is optional, and a keyword in its place may be doing its own job
//! -- `return part : Engine;`, `state parallel { }`, `action accept :
//! Signal;`, `succession first [0..1] a then b;` -- so the parser's tail
//! takes any keyword after the keywords of a declaration as one more of
//! them. Where the word was meant as the name, the usage came out with no
//! name at all, and for some words as another kind of element
//! (`attribute accept : Integer;` as an accept action), and nothing was
//! said. The standard's grammar has no such reading: `UsageDeclaration =
//! Identification FeatureSpecializationPart?`, and a reserved keyword is
//! no `NAME` (KerML 8.2.2.3, 8.2.2.6; SysML 8.2.2.1.2).
//!
//! So the finished tree is read once more. A declaration without a name
//! had a reserved word as its name where the word stands in the one place
//! the grammar has an `Identification`, and is no keyword the language
//! writes there:
//!
//! - a usage whose keywords run straight into what follows a name -- a
//!   typing, a multiplicity, a specialization, a value or the body -- and
//!   whose last keyword is none the language writes after the one before
//!   it ([`continues_a_declaration`]);
//! - the word between the keyword of a declaration and the keyword that
//!   goes on after its name ([`goes_on_after_a_name`]): `transition join
//!   first a then b;`, `dependency of from a to b;`, `for all in xs`,
//!   `action do accept s : S;`;
//! - the word between `accept` and what types the payload
//!   (`PayloadParameter = PayloadFeature = Identification? ...`);
//! - a literal of an enumeration written without `enum` ([`bare_literals`]);
//! - the word after `package`, and `all` after `def`; and `def` itself
//!   where a typing, a multiplicity or a value follows it, which no
//!   definition has (`Definition = Identification
//!   SubclassificationPart? DefinitionBody`).

use crate::{Diagnostic, SyntaxElement, SyntaxKind, SyntaxKind::*, SyntaxNode, SyntaxToken};

/// A direct part of a declaration: a keyword, or whatever else stands
/// there, by its kind.
struct Part {
    kind: SyntaxKind,
    /// What stands there; none for a body told apart from the expression it was read into.
    element: Option<SyntaxElement>,
    word: Option<SyntaxToken>,
    /// Whether a short name stands right before it.
    after_short_name: bool,
    /// Whether `#Metadata` stands right before it.
    after_metadata: bool,
}

/// The parts of a declaration in the order of the text, without what may
/// stand before any keyword of it and says nothing of its name: trivia,
/// `#Metadata` and the short name. A keyword read as an expression of its
/// own (`true`, `false`, `null`, and a `default` that no value follows)
/// is the keyword.
fn parts(node: &SyntaxNode) -> Vec<Part> {
    let mut parts = Vec::new();
    let mut after_short_name = false;
    let mut after_metadata = false;
    for part in node.children_with_tokens() {
        let kind = part.kind();
        if kind.is_trivia() {
            continue;
        }
        if kind == PREFIX_METADATA {
            after_metadata = true;
            continue;
        }
        if kind == SHORT_NAME {
            after_short_name = true;
            continue;
        }
        // `part if { doc /* .. */ }`: the word and the body, taken as an
        // expression in braces: a condition or a value has the body of the
        // usage after it.
        let with_its_body = part
            .as_node()
            .filter(|_| {
                std::iter::successors(part.next_sibling_or_token(), |next| {
                    next.next_sibling_or_token()
                })
                .find(|next| !next.kind().is_trivia())
                .is_none_or(|next| next.kind() != BODY)
            })
            .and_then(before_a_body);
        let has_body = with_its_body.is_some();
        let word = with_its_body
            .or_else(|| match &part {
                SyntaxElement::Token(token) => Some(token.clone()),
                SyntaxElement::Node(node) if matches!(kind, LITERAL | VALUE) => only_token(node),
                SyntaxElement::Node(_) => None,
            })
            .filter(|token| token.kind().is_sysml_keyword() || token.kind().is_kerml_keyword());
        parts.push(Part {
            kind: word.as_ref().map_or(kind, SyntaxToken::kind),
            element: Some(part.clone()),
            word,
            after_short_name: std::mem::take(&mut after_short_name),
            after_metadata: std::mem::take(&mut after_metadata),
        });
        if has_body {
            parts.push(Part {
                kind: BODY,
                element: None,
                word: None,
                after_short_name: false,
                after_metadata: false,
            });
        }
    }
    parts
}

/// The first token of an expression that is it and a body in braces.
fn before_a_body(node: &SyntaxNode) -> Option<SyntaxToken> {
    if !matches!(node.kind(), COND_EXPR | UNARY_EXPR | VALUE) {
        return None;
    }
    let mut held = node
        .children_with_tokens()
        .filter(|part| !part.kind().is_trivia());
    let first = held.next()?.into_token()?;
    let body = held.next()?.kind() == BODY_EXPR;
    (body && held.next().is_none()).then_some(first)
}

/// The one token of a node that holds nothing else but trivia.
fn only_token(node: &SyntaxNode) -> Option<SyntaxToken> {
    let mut held = node
        .children_with_tokens()
        .filter(|part| !part.kind().is_trivia());
    let first = held.next()?.into_token()?;
    held.next().is_none().then_some(first)
}

/// The error for every such word under `root`, in the order of the text.
pub(crate) fn as_names(root: &SyntaxNode) -> Vec<Diagnostic> {
    let mut found: Vec<SyntaxToken> = Vec::new();
    for node in root.descendants() {
        if !matches!(
            node.kind(),
            USAGE | DEFINITION | PACKAGE | DEPENDENCY | CONTROL_STMT
        ) {
            continue;
        }
        let parts = parts(&node);
        let start = found.len();
        for three in parts.windows(3) {
            let [before, word, after] = three else {
                continue;
            };
            // and `flow of accept [2] : T`, whose payload is counted before
            // its type
            let payload =
                matches!(before.kind, ACCEPT_KW | OF_KW) && says_what_a_feature_is(after.kind);
            // The effect of a transition, and a node after `then`: parts of
            // a statement, whose own name they are not.
            let declared = node.kind() == CONTROL_STMT
                && (before.kind == ACTION_KW || before.kind.is_control_node_kw())
                && (says_what_a_feature_is(after.kind) || after.kind == BODY)
                && !(before.kind == ACTION_KW
                    && continues_a_declaration(before.kind, word.kind, after.kind, false));
            if payload || declared || goes_on_after_a_name(before.kind, word.kind, after.kind) {
                found.extend(word.word.clone());
            }
        }
        // Otherwise the declaration's own name, where it has none.
        if found.len() == start && !node.children().any(|child| child.kind() == NAME) {
            found.extend(match node.kind() {
                USAGE => named_by_its_last_keyword(&parts),
                PACKAGE | DEFINITION => named_after_its_keyword(&parts),
                _ => None,
            });
        }
    }
    found.extend(bare_literals(root));
    found.sort_by_key(|word| word.text_range().start());
    found.dedup();
    found
        .into_iter()
        .map(|word| {
            let text = word.text();
            Diagnostic {
                range: word.text_range(),
                message: format!("`{text}` is reserved; write `'{text}'` to use it as a name"),
            }
        })
        .collect()
}

/// The words that stand for a literal of an enumeration written without
/// `enum`: its body has nothing else but annotations (`EnumerationBody =
/// ';' | '{' ( AnnotatingMember | EnumerationUsageMember )* '}'`,
/// `EnumeratedValue = 'enum'? Usage`), so no other keyword begins a member.
fn bare_literals(root: &SyntaxNode) -> Vec<SyntaxToken> {
    let of_an_enumeration = |body: &SyntaxNode| {
        body.kind() == BODY
            && body.parent().is_some_and(|definition| {
                definition.kind() == DEFINITION
                    && parts(&definition).iter().any(|part| part.kind == ENUM_KW)
            })
    };
    root.descendants()
        .filter(of_an_enumeration)
        .flat_map(|body| body.children())
        .filter(|member| {
            matches!(
                member.kind(),
                USAGE
                    | CONTROL_STMT
                    | CONNECTOR_STMT
                    | EXPR_STMT
                    | DEFINITION
                    | PACKAGE
                    | DEPENDENCY
            )
        })
        .filter_map(|member| {
            let parts = parts(&member);
            let (word, next) = (parts.first()?, parts.get(1)?);
            let ends = matches!(next.kind, BODY | SEMICOLON) || says_what_a_feature_is(next.kind);
            word.word
                .clone()
                .filter(|_| ends && !matches!(word.kind, ENUM_KW | ORDERED_KW | NONUNIQUE_KW))
        })
        .collect()
}

/// Whether a part says what a feature is, straight after its name.
fn says_what_a_feature_is(part: SyntaxKind) -> bool {
    matches!(
        part,
        TYPING | MULTIPLICITY | SUBSETTING | REDEFINITION | REFERENCES | VALUE
    )
}

/// Whether `word`, between the keyword of a declaration and `after`,
/// stands where the grammar has the declaration's name: `after` goes on
/// only after an `Identification` (or without one, right after `before`),
/// so no keyword of the language stands between the two.
fn goes_on_after_a_name(before: SyntaxKind, word: SyntaxKind, after: SyntaxKind) -> bool {
    // KerML's sufficiency marker: `connector all from a to b`,
    // `succession all first a then b`.
    if word == ALL_KW && matches!(before, CONNECTOR_KW | BINDING_KW | SUCCESSION_KW | FLOW_KW) {
        return false;
    }
    match before {
        TRANSITION_KW => after == FIRST_KW,
        SUCCESSION_KW => word != FLOW_KW && after == FIRST_KW,
        DEPENDENCY_KW => after == FROM_KW,
        FOR_KW => matches!(after, IN_KW | TYPING),
        CONNECTION_KW | INTERFACE_KW => after == CONNECT_KW,
        BINDING_KW => after == BIND_KW,
        ALLOCATION_KW => after == ALLOCATE_KW,
        FLOW_KW | MESSAGE_KW => matches!(after, PAYLOAD | OF_KW | FROM_KW),
        STATE_KW => after == PARALLEL_KW,
        // A node of an action declared with a name of its own: `action a
        // accept s : S;`, `action a if x { }`.
        ACTION_KW => matches!(
            after,
            ACCEPT_KW
                | SEND_KW
                | ASSIGN_KW
                | TERMINATE_KW
                | WHILE_KW
                | LOOP_KW
                | FOR_KW
                | IF_KW
                | COND_EXPR
        ),
        _ => false,
    }
}

/// The word that stands for the name of a package or a definition.
fn named_after_its_keyword(parts: &[Part]) -> Option<SyntaxToken> {
    let at = parts
        .iter()
        .position(|part| matches!(part.kind, PACKAGE_KW | DEF_KW))?;
    let (keyword, after) = (parts.get(at)?, parts.get(at + 1)?);
    if keyword.kind == DEF_KW && says_what_a_feature_is(after.kind) && after.kind != SUBSETTING {
        return keyword.word.clone();
    }
    after.word.clone()
}

/// The word that stands for the name of a usage: the last of the keywords
/// it begins with, where the language does not write it there.
fn named_by_its_last_keyword(parts: &[Part]) -> Option<SyntaxToken> {
    let keywords = parts.iter().take_while(|part| part.word.is_some()).count();
    if keywords == 0 {
        return None;
    }
    let next = parts
        .get(keywords)
        .map(|next| next.kind)
        .filter(|next| says_what_a_feature_is(*next) || *next == BODY)?;
    // `ordered` and `nonunique` without a name come before the
    // specializations, and a multiplicity before them (`[1] ordered`):
    // one written after them says the word was the name.
    let multiplicity_after = parts
        .iter()
        .skip(keywords)
        .any(|part| part.kind == MULTIPLICITY);
    // The words that say how a feature is ordered follow a name or none:
    // the word before them is asked in their place (`part join ordered;`).
    let mut last = keywords - 1;
    while last > 0
        && !multiplicity_after
        && parts
            .get(last)
            .is_some_and(|part| matches!(part.kind, ORDERED_KW | NONUNIQUE_KW))
    {
        last -= 1;
    }
    let word = parts.get(last)?;
    // `connection connect [1] a to b;`: the word joins the first end, and the
    // brackets count that end (`ConnectorEnd = OwnedCrossMultiplicityMember?
    // ..`), whose name or reference stands behind them.
    let counts_an_end = next == MULTIPLICITY
        && joins_an_end(word.kind)
        && parts
            .get(keywords + 1)
            .and_then(|end| end.element.as_ref()?.as_node())
            .is_some_and(is_an_end);
    if counts_an_end {
        return None;
    }
    let own = if word.after_short_name {
        // After its short name a declaration has a name, or goes on.
        matches!(word.kind, ORDERED_KW | NONUNIQUE_KW) && !multiplicity_after
    } else if let Some(before) = last.checked_sub(1).and_then(|before| parts.get(before)) {
        continues_a_declaration(before.kind, word.kind, next, multiplicity_after)
    } else {
        // The one keyword of a usage is its kind; after `#Metadata` alone,
        // which makes a usage of anything, it may stand for the name.
        !word.after_metadata
            || word.kind.is_def_kind_kw()
            || place_in_the_prefix(word.kind).is_some()
            || word.kind.is_control_node_kw()
            || matches!(
                word.kind,
                ORDERED_KW
                    | NONUNIQUE_KW
                    | ACCEPT_KW
                    | MESSAGE_KW
                    | EVENT_KW
                    | SUBJECT_KW
                    | ACTOR_KW
                    | STAKEHOLDER_KW
                    | OBJECTIVE_KW
            )
    };
    word.word.clone().filter(|_| !own)
}

/// Where a word that says how a usage is declared stands among the others,
/// each of which comes once and in this order: `RefPrefix = direction?
/// 'derived'? ( 'abstract' | 'variation' )? 'constant'?`, `BasicUsagePrefix
/// = RefPrefix 'ref'?`, `OccurrenceUsagePrefix = BasicUsagePrefix
/// 'individual'? PortionKind?`; `end` and `variant` begin a declaration.
fn place_in_the_prefix(word: SyntaxKind) -> Option<u8> {
    Some(match word {
        END_KW | VARIANT_KW => 0,
        IN_KW | OUT_KW | INOUT_KW => 1,
        DERIVED_KW => 2,
        ABSTRACT_KW | VARIATION_KW => 3,
        CONSTANT_KW => 4,
        REF_KW => 5,
        INDIVIDUAL_KW => 6,
        SNAPSHOT_KW | TIMESLICE_KW => 7,
        _ => return None,
    })
}

/// Whether the keyword is of a kind of thing that only declares: after it come the declaration and the body, and what
/// [`joins`] of its own production.
fn only_declares(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        ATTRIBUTE_KW
            | PART_KW
            | ITEM_KW
            | PORT_KW
            | ENUM_KW
            | OCCURRENCE_KW
            | CONSTRAINT_KW
            | REQUIREMENT_KW
            | CONCERN_KW
            | CALC_KW
            | CASE_KW
            | VIEW_KW
            | VIEWPOINT_KW
            | RENDERING_KW
            | SUBJECT_KW
            | ACTOR_KW
            | STAKEHOLDER_KW
            | OBJECTIVE_KW
            | STATE_KW
            | CONNECTION_KW
            | INTERFACE_KW
            | ALLOCATION_KW
            | ANALYSIS_KW
            | VERIFICATION_KW
            | METADATA_KW
            | MESSAGE_KW
    )
}

/// Whether the word goes on a statement of another kind: it joins an end, an operand or a clause that the kind of
/// the statement has a production for (`ConnectorPart`, `FlowDeclaration`, `SuccessionAsUsage`, `AcceptNode`, ..).
fn joins(word: SyntaxKind) -> bool {
    matches!(
        word,
        CONNECT_KW
            | BIND_KW
            | ALLOCATE_KW
            | FROM_KW
            | TO_KW
            | OF_KW
            | VIA_KW
            | FIRST_KW
            | THEN_KW
            | ELSE_KW
            | AT_KW
            | AFTER_KW
            | WHEN_KW
            | UNTIL_KW
            | WHILE_KW
            | LOOP_KW
            | FOR_KW
            | IF_KW
            | DO_KW
            | BY_KW
            | ACCEPT_KW
            | SEND_KW
            | ASSIGN_KW
            | TERMINATE_KW
            | PARALLEL_KW
            | LANGUAGE_KW
            | COMMA
            | QUESTION
            | QUESTION_QUESTION
            | FAT_ARROW
    )
}

/// Whether a part of a connector is an end it names: a reference, or
/// `n ::> a`. `end connect [1] part x;` goes on to a declaration.
fn is_an_end(part: &SyntaxNode) -> bool {
    matches!(part.kind(), NAME_REF | PATH_EXPR)
        || part.kind() == USAGE
            && part
                .children_with_tokens()
                .all(|it| it.kind().is_trivia() || matches!(it.kind(), NAME | REFERENCES))
}

/// Whether the word stands before an end of a connector.
fn joins_an_end(word: SyntaxKind) -> bool {
    matches!(
        word,
        CONNECT_KW | BIND_KW | ALLOCATE_KW | FROM_KW | TO_KW | OF_KW | FIRST_KW | THEN_KW
    )
}

/// Whether the production of the kind has the word after its declaration: `ConnectionUsage = 'connection'
/// UsageDeclaration ValuePart? ( 'connect' ConnectorPart )? UsageBody` (SysML 8.2.2.13.1), `InterfaceUsage` (8.2.2.14.2),
/// `AllocationUsage` (8.2.2.15), `FlowDeclaration` and `MessageDeclaration` (8.2.2.16), `StateUsageBody` (8.2.2.18.2).
fn has_after_its_declaration(kind: SyntaxKind, word: SyntaxKind) -> bool {
    match kind {
        CONNECTION_KW | INTERFACE_KW => matches!(word, CONNECT_KW | TO_KW),
        ALLOCATION_KW => matches!(word, ALLOCATE_KW | TO_KW),
        FLOW_KW | MESSAGE_KW => matches!(word, OF_KW | FROM_KW | TO_KW),
        STATE_KW => word == PARALLEL_KW,
        _ => false,
    }
}

/// The error for every word that joins something to a declaration of a kind that has nothing joined to it: `part bar :
/// Bar connect a.x to b.y;`, a `;` left out, and `attribute speed : Speed via port;`. What stood after the word was
/// in the tree and in no model, and nothing was said. One for each declaration, at the first such word.
pub(crate) fn joined_to_a_declaration(root: &SyntaxNode) -> Vec<Diagnostic> {
    root.descendants()
        .filter(|node| matches!(node.kind(), USAGE | DEFINITION))
        .filter_map(|node| {
            let parts = parts(&node);
            let leading = parts.iter().take_while(|part| part.word.is_some()).count();
            // The kind it is declared with, or the word of its prefix that stands for it (`ref x : T;`).
            let (at, kind) = parts
                .iter()
                .take(leading)
                .enumerate()
                .rfind(|(_, part)| !matches!(part.kind, DEF_KW | ORDERED_KW | NONUNIQUE_KW))
                .map_or((0, REF_KW), |(at, part)| (at, part.kind));
            // A usage without any keyword is one with `ref` (`DefaultReferenceUsage = RefPrefix Usage`).
            if !(only_declares(kind) || kind == FLOW_KW || place_in_the_prefix(kind).is_some()) {
                return None;
            }
            // `satisfy requirement r : R by p;`: the word is of what adapts the declaration.
            let satisfies = parts.iter().any(|part| part.kind == SATISFY_KW);
            let word = parts.iter().skip(at).find_map(|part| {
                // `of T` is read as what a flow or a message carries.
                let (word, kind_of) = match (part.kind, &part.element) {
                    (PAYLOAD, Some(SyntaxElement::Node(payload))) => (payload.first_token()?, OF_KW),
                    // `if c` is read as an expression, which joins as little.
                    (COND_EXPR, Some(SyntaxElement::Node(guard))) => (guard.first_token()?, IF_KW),
                    (sign, Some(SyntaxElement::Token(token))) if joins(sign) => (token.clone(), sign),
                    _ => (part.word.clone()?, part.kind),
                };
                let own = has_after_its_declaration(kind, kind_of)
                    || satisfies && kind_of == BY_KW
                    || !joins(kind_of);
                (!own).then_some(word)
            })?;
            let text = word.text();
            Some(Diagnostic {
                range: word.text_range(),
                message: format!(
                    "expected `;` or `{{` before `{text}`: the grammar joins nothing to such a declaration by that word"
                ),
            })
        })
        .collect()
}

/// Whether a keyword directly after another keyword of a declaration, with
/// `next` after it, is the language's own, and no word standing where the
/// name belongs.
fn continues_a_declaration(
    before: SyntaxKind,
    word: SyntaxKind,
    next: SyntaxKind,
    multiplicity_after: bool,
) -> bool {
    // What says how a feature is ordered, or gives its value, may stand
    // where no name was given: `attribute ordered : T;`, `attribute
    // default = 3;`. `FeatureSpecializationPart = MultiplicityPart
    // FeatureSpecialization+ | ...` puts no multiplicity after the
    // specializations once `ordered` came first (`attribute ordered :
    // T [1];` is a name written wrongly), and `FeatureValue = 'default'
    // ( '=' | ':=' )? OwnedExpression` goes on with a value.
    if matches!(word, ORDERED_KW | NONUNIQUE_KW) {
        return !multiplicity_after;
    }
    if word == DEFAULT_KW {
        return next == VALUE;
    }
    // KerML's sufficiency marker before what a feature declares:
    // `FeatureDeclaration = ( isSufficient ?= 'all' )? ...`, so `feature
    // all = a.b;` is a feature without a name.
    if word == ALL_KW
        && matches!(
            before,
            FEATURE_KW | STEP_KW | EXPR_KW | BOOL_KW | INV_KW | CONNECTOR_KW | BINDING_KW | FLOW_KW
        )
    {
        return true;
    }
    // `inv true { ... }`, `inv false { ... }`: KerML's `'inv' ( 'true' |
    // isNegated ?= 'false' )?` before the declaration.
    if before == INV_KW {
        return matches!(word, TRUE_KW | FALSE_KW);
    }
    // After the keyword of a kind of thing that only declares, nothing but
    // the declaration follows; a state alone may say that its regions are
    // parallel (`StateUsageBody = ( isParallel ?= 'parallel' )? '{' ...`).
    if only_declares(before) || before == FLOW_KW && word != ALL_KW {
        return before == STATE_KW && word == PARALLEL_KW;
    }
    // The words before the kind each have their place: one that stands
    // before or beside the word it follows is no prefix there.
    let (first, then) = (place_in_the_prefix(before), place_in_the_prefix(word));
    if first.zip(then).is_some_and(|(first, then)| then <= first) {
        return false;
    }
    // `use` is a kind only with `case`, and a metadata usage has no prefix
    // but `#Metadata` (`MetadataUsage = UsageExtensionKeyword* ( '@' |
    // 'metadata' ) ...`).
    if word == USE_KW || word == METADATA_KW && first.is_some() {
        return false;
    }
    // An action is no other kind besides: only a node of an action goes on
    // after the word (below).
    if before == ACTION_KW && (word.is_def_kind_kw() || word.is_modifier_kw()) {
        return false;
    }
    // A keyword that says what kind of thing is declared, or how,
    // continues every other beginning: `in item : T`, `ref part : T`,
    // `return attribute : T`, `exhibit state : S`, `event occurrence : T`.
    if word.is_def_kind_kw() || word.is_modifier_kw() {
        return true;
    }
    // Nothing but the rest of the prefix and the kind follows a word of the
    // prefix, `ref` and `end` among them.
    if first.is_some() {
        return false;
    }
    // Neither does anything but the kind follow the `return` of a result
    // (`return part : Engine;`).
    if before == RETURN_KW {
        return false;
    }
    // `action` comes before the nodes of an action that are declared as
    // actions -- `ActionNodeUsageDeclaration = 'action' UsageDeclaration?`
    // before an accept, send, assignment, if, loop or terminate node. A
    // control node (`merge`, `decide`, `join`, `fork`) has no such
    // declaration (`ControlNodePrefix` has no `action`), and `perform`
    // begins a usage of its own: `ref action join : A;` is an action
    // named `join`, written wrongly. Of the nodes, only an accept takes
    // what follows a name -- its payload, `action accept : Signal;` --
    // and a send, a loop and a terminate their body (`action terminate;`,
    // `action loop { }`); an assignment, an `if`, a `while` and a `for`
    // go on with an expression or a name, so a type, a value or a body
    // straight after the word says that the word was the name.
    let node_declared_as_an_action = match word {
        ACCEPT_KW => true,
        SEND_KW | LOOP_KW | TERMINATE_KW => next == BODY,
        _ => false,
    };
    if before == ACTION_KW {
        return node_declared_as_an_action;
    }
    // A succession names what comes first: `succession first [0..1] a
    // then b;`, `succession all [*] a then [*] b;`.
    if before == SUCCESSION_KW {
        return matches!(word, FIRST_KW | ALL_KW);
    }
    // The nodes and usages that begin a usage of their own after `then`,
    // `do`, `entry`, `exit` or a prefix: `then merge;`, `entry action a;`,
    // `then event occurrence e;`.
    node_declared_as_an_action
        || word.is_control_node_kw()
        || matches!(
            word,
            PERFORM_KW
                | SUBJECT_KW
                | ACTOR_KW
                | STAKEHOLDER_KW
                | OBJECTIVE_KW
                | RETURN_KW
                | EVENT_KW
                | MESSAGE_KW
                | EXHIBIT_KW
                | INCLUDE_KW
                | ASSERT_KW
                | ASSUME_KW
                | REQUIRE_KW
                | SATISFY_KW
                | VERIFY_KW
                | FRAME_KW
                | ENTRY_KW
                | EXIT_KW
                | DO_KW
                | NOT_KW
        )
}
