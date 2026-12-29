//! Hand-written recursive-descent parser producing a rowan green tree.
//!
//! The parser is error-tolerant: it never panics on bad input and always
//! produces a tree whose text is exactly the input, plus diagnostics.
//!
//! The grammar intentionally over-approximates KerML/SysML v2: declarations,
//! statements and expressions share a tolerant "element tail" loop, so many
//! construct families parse through common machinery. The trade-off is
//! tolerance over rejection — some invalid models parse without errors.
//! Conformance is validated against the official SysML-v2-Release corpus
//! (see `sysml corpus` and the corpus regression tests).

use rowan::{Checkpoint, GreenNode, GreenNodeBuilder};

use crate::lexer::Token;
use crate::{Diagnostic, SyntaxKind, SyntaxKind::*, SyntaxNode};

/// Result of parsing: a green tree plus diagnostics.
#[derive(Debug, Clone)]
pub struct Parse {
    green: GreenNode,
    errors: Vec<Diagnostic>,
    dialect: crate::Dialect,
}

impl Parse {
    /// The tree itself, from its root.
    ///
    /// Lossless whatever the input was: its text is the text that was
    /// parsed, byte for byte, trivia and all.
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    /// Which notation this was read as.
    ///
    /// The two share a syntax tree but not a set of metaclasses: what
    /// SysML writes as a usage with no kind keyword is a
    /// `ReferenceUsage`, and KerML has no such thing.
    pub fn dialect(&self) -> crate::Dialect {
        self.dialect
    }

    /// What the lexer and the parser had to say about the text, in the
    /// order they said it. Parsing never fails, so this is how a caller
    /// finds out that something was wrong.
    pub fn errors(&self) -> &[Diagnostic] {
        &self.errors
    }

    /// Whether they had nothing to say.
    pub fn ok(&self) -> bool {
        self.errors.is_empty()
    }
}

/// Parse a whole source file as SysML (see [`parse_dialect`]).
pub fn parse(text: &str) -> Parse {
    parse_dialect(text, crate::Dialect::SysML)
}

/// Parse a whole `.sysml` / `.kerml` source file in the given dialect.
pub fn parse_dialect(text: &str, dialect: crate::Dialect) -> Parse {
    let (tokens, lex_errors) = crate::lexer::lex_dialect(text, dialect);
    let mut parser = Parser {
        text,
        tokens,
        pos: 0,
        builder: GreenNodeBuilder::new(),
        errors: lex_errors,
        depth: 0,
        gave_up: false,
        plain_target: false,
        carries_payload: false,
        in_metadata_body: false,
        opens_metadata_body: false,
        declaring_effect: false,
        stops_at_then: false,
        handed_body: false,
        gone_on_to: false,
        listed: 0,
        declares_action: false,
        connector_ends: false,
        joins_two: false,
        in_list: false,
        named: false,
        guard: false,
    };
    parser.source_file();
    let green = parser.builder.finish();
    let mut errors = parser.errors;
    // What the tolerant tail took as one more keyword of a usage, where
    // the word stood for its name: said in the order of the text.
    let root = SyntaxNode::new_root(green.clone());
    let as_names = crate::reserved::as_names(&root);
    // a word that stood for a name introduces nothing
    errors.retain(|said| !as_names.iter().any(|found| found.range == said.range));
    let joined = crate::reserved::joined_to_a_declaration(&root)
        .into_iter()
        // A word told of already, by the parser or as a name, is told of once.
        .filter(|found| {
            !as_names
                .iter()
                .chain(&errors)
                .any(|said| said.range == found.range)
        })
        .collect::<Vec<_>>();
    for found in as_names.into_iter().chain(joined) {
        let at = errors
            .iter()
            .rposition(|said| said.range.start() <= found.range.start())
            .map_or(0, |last| last + 1);
        errors.insert(at, found);
    }
    // Where the text is broken, what stands where is not what was meant
    if errors.is_empty() && dialect == crate::Dialect::SysML {
        errors = crate::misplaced::misplaced(&root);
    }
    Parse {
        green,
        errors,
        dialect,
    }
}

/// How much nesting the parser will build structure for.
///
/// Both the recursion and the tree it builds are bounded by this: a
/// thousand open braces would otherwise take the process down with a stack
/// overflow, which is not something a caller can catch, and even a tree
/// built without recursion overflows when it is *dropped*. The corpus
/// nests about a dozen deep, so the limit is only ever reached by input
/// nobody wrote by hand.
const MAX_DEPTH: usize = 512;

/// Whether what leads a statement lets a kind keyword follow in its tail:
/// `then action b`, `return part x`, `end x [1] feature y`. Anywhere else
/// a kind keyword starts the next declaration.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Licence {
    /// Only after one of the words that declares part-way through.
    No,
    /// Straight away, and on through the words that may stand before the
    /// kind keyword.
    Next,
    /// Anywhere in the tail.
    Throughout,
    /// The same, behind an `end` that names no kind yet: what is written up
    /// to the word that does is its cross feature.
    Crossing,
}

/// The words a statement goes on with that introduce something, so that it
/// has to follow them.
fn owes_what_follows(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        TO_KW
            | FROM_KW
            | VIA_KW
            | BY_KW
            | OF_KW
            | UNTIL_KW
            | WHILE_KW
            | AT_KW
            | AFTER_KW
            | WHEN_KW
            | FIRST_KW
            | ACCEPT_KW
            | ASSIGN_KW
            | CONNECT_KW
            | BIND_KW
            | ALLOCATE_KW
            | COMMA
    )
}

/// The words that introduce an `OwnedExpression`, which may be a body,
/// `while { n > 1 } { }`, or a choice, `after if c ? 1 else 2`:
/// `BaseExpression = ... | BodyExpression`.
fn introduces_an_expression(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        VIA_KW | UNTIL_KW | WHILE_KW | AT_KW | AFTER_KW | WHEN_KW | ASSIGN_KW
    )
}

/// What cannot be the thing such a word introduces: the end of the
/// statement, or the next word that introduces something of its own.
fn ends_what_is_owed(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SEMICOLON
            | L_BRACE
            | THEN_KW
            | DO_KW
            | IF_KW
            | TO_KW
            | FROM_KW
            | VIA_KW
            | BY_KW
            | COMMA
            | EQ
            | COLON_EQ
    )
}

/// A keyword as it is written, for a message.
fn said(kind: SyntaxKind) -> String {
    match kind {
        COMMA => String::from("`,`"),
        _ => crate::KEYWORDS
            .iter()
            .find(|(_, keyword, _)| *keyword == kind)
            .map_or_else(|| format!("{kind:?}"), |(word, ..)| format!("`{word}`")),
    }
}

struct Parser<'t> {
    text: &'t str,
    tokens: Vec<Token>,
    /// Index into `tokens`, pointing at the next not-yet-consumed token
    /// (trivia included).
    pos: usize,
    builder: GreenNodeBuilder<'static>,
    errors: Vec<Diagnostic>,
    /// How much of it was spent on the values of the lists around.
    listed: usize,
    /// How much of [`MAX_DEPTH`] the tree under construction has spent.
    depth: usize,
    /// Set once the limit is reached; from then on the parser reports
    /// nothing further and the rest of the file is flat.
    gave_up: bool,
    /// While reading what a `perform`/`include`/`satisfy` adapts, a `[`
    /// opens the usage's multiplicity rather than an index into the
    /// thing being adapted: `include 'add fuel'[0..*]` includes it zero
    /// or more times.
    plain_target: bool,
    /// While reading a `flow`, `succession flow` or `message`, what
    /// follows `of` is the payload -- even when an `=` comes after it.
    /// KerML's `binding ab of a = b` writes the same shape and means a
    /// connector end, so which statement it is decides which it means.
    carries_payload: bool,
    /// Inside the body of a metadata usage, where a bare `x = 1;` is
    /// what `:>> x = 1;` says: `MetadataBodyUsage = 'ref'? (':>>' |
    /// 'redefines')? OwnedRedefinition ...`. The name is the feature of
    /// the metadata definition being given a value, not a new one.
    in_metadata_body: bool,
    /// The body the element being read opens, if it opens one, is such
    /// a body.
    opens_metadata_body: bool,
    /// The declaration about to be read is the action a transition's `do`
    /// writes, which a `then` may follow straight after its name.
    declaring_effect: bool,
    /// The declaration being read is such an effect, which ends where the
    /// transition's `then` begins.
    stops_at_then: bool,
    /// While reading the ends an n-ary connector lists.
    connector_ends: bool,
    /// The declaration whose tail is about to be read is a binding, whose
    /// `=` joins two ends and gives no value.
    joins_two: bool,
    /// While reading an entry of a parameter list, where a comma may end the entry.
    in_list: bool,
    /// The declaration whose tail is about to be read has a name, which
    /// a reference or a value may not follow without a word between.
    named: bool,
    /// The expression about to be read is a transition's guard, the one
    /// place an `if` stands without the `?` of a conditional expression:
    /// `accept S if ready then on`.
    guard: bool,
    /// The declaration about to be read is the body an `if` or a `while`
    /// is handed, `if c action t { } else ...`, whose `else` is the
    /// node's own and not this declaration's.
    handed_body: bool,
    /// The declaration to come is one another goes on to -- `end [1] #M
    /// feature x`, `then action b` -- and so a usage: a definition stands
    /// by itself.
    gone_on_to: bool,
    /// Set for the tail of an `action` usage, which may go on to the node it
    /// names: `action q if c action t { }`.
    declares_action: bool,
}

impl Parser<'_> {
    // --- cursor primitives -------------------------------------------------

    /// Kind of the n-th upcoming non-trivia token (`EOF` past the end).
    fn nth(&self, n: usize) -> SyntaxKind {
        self.tokens[self.pos..]
            .iter()
            .filter(|t| !t.kind.is_trivia())
            .nth(n)
            .map_or(EOF, |t| t.kind)
    }

    fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    /// Whether the statement being read has a `then` ahead, outside braces:
    /// what tells the effect of a transition from the `do action` of a state.
    fn goes_on_to_then(&self) -> bool {
        let mut depth = 0_usize;
        for token in &self.tokens[self.pos..] {
            match token.kind {
                L_BRACE => depth += 1,
                R_BRACE if depth == 0 => return false,
                R_BRACE => depth -= 1,
                THEN_KW if depth == 0 => return true,
                SEMICOLON if depth == 0 => return false,
                _ => {}
            }
        }
        false
    }

    /// Whether what stands in the braces here is followed by a body, or by
    /// the `action` that is handed one.
    fn is_followed_by_a_body(&self) -> bool {
        let mut depth = 0_usize;
        let after = self.tokens[self.pos..]
            .iter()
            .filter(|t| !t.kind.is_trivia())
            .skip_while(|t| {
                match t.kind {
                    L_BRACE => depth += 1,
                    R_BRACE => depth = depth.saturating_sub(1),
                    _ => {}
                }
                depth > 0
            })
            .nth(1);
        after.is_some_and(|t| matches!(t.kind, L_BRACE | ACTION_KW))
    }

    /// Is the n-th upcoming non-trivia token a name spelled `word`?
    fn nth_is_word(&self, n: usize, word: &str) -> bool {
        self.tokens[self.pos..]
            .iter()
            .filter(|t| !t.kind.is_trivia())
            .nth(n)
            .is_some_and(|t| t.kind == IDENT && &self.text[t.range.clone()] == word)
    }

    fn at(&self, kind: SyntaxKind) -> bool {
        self.current() == kind
    }

    /// Byte range of the current non-trivia token (empty range at EOF).
    fn current_range(&self) -> std::ops::Range<usize> {
        self.tokens[self.pos..]
            .iter()
            .find(|t| !t.kind.is_trivia())
            .map_or(self.text.len()..self.text.len(), |t| t.range.clone())
    }

    fn token_into_builder(&mut self) {
        let token = self.tokens[self.pos].clone();
        self.builder
            .token(token.kind.into(), &self.text[token.range]);
        self.pos += 1;
    }

    fn flush_trivia(&mut self) {
        while self
            .tokens
            .get(self.pos)
            .is_some_and(|t| t.kind.is_trivia())
        {
            self.token_into_builder();
        }
    }

    /// Consume the current non-trivia token (attaching preceding trivia to
    /// the currently open node). No-op at EOF.
    fn bump(&mut self) {
        self.flush_trivia();
        if self.pos < self.tokens.len() {
            self.token_into_builder();
        }
    }

    fn eat(&mut self, kind: SyntaxKind) -> bool {
        if self.at(kind) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: SyntaxKind) {
        if !self.eat(kind) {
            self.error(format!("expected {kind:?}, found {:?}", self.current()));
        }
    }

    fn error(&mut self, message: impl Into<String>) {
        // Once the depth limit has been reported there is nothing left to
        // say: every enclosing construct is about to find its body missing
        // and would report the same thing again.
        if self.gave_up {
            return;
        }
        let range = self.current_range();
        self.errors.push(Diagnostic::new(&range, message));
    }

    /// Claim one more level of nesting, or give up.
    ///
    /// Giving up means swallowing the rest of the file as loose tokens in
    /// whatever node is open: the text is still reproduced exactly, no
    /// deeper node is built, and every enclosing loop sees EOF and unwinds.
    fn deepen(&mut self) -> bool {
        if self.gave_up {
            return false;
        }
        if self.depth < MAX_DEPTH {
            self.depth += 1;
            return true;
        }
        let mut message = format!(
            "nested more than {MAX_DEPTH} deep, which is as far as this reader goes: \
             the limit is its own and not the language's"
        );
        if self.listed * 2 > MAX_DEPTH {
            message.push_str(
                ". A list nests one level for each value, and a longer one is written \
                 as a list of lists, `((1, 2), (3, 4))`",
            );
        }
        self.error(message);
        self.gave_up = true;
        while self.pos < self.tokens.len() {
            self.token_into_builder();
        }
        false
    }

    /// Claim the level the next value of a sequence is at. `(a, b, c)` is
    /// flat as it is written and nests in the model, `SequenceOperatorExpression
    /// = OwnedExpressionMember ',' SequenceExpressionListMember`: the third
    /// value is three levels down, and a list of some thousands of values
    /// overflowed the stack of whoever went through it.
    fn deepen_for_a_value(&mut self) -> bool {
        self.listed += 1;
        self.deepen()
    }

    /// Give back the levels claimed for the values of a list.
    fn end_of_list(&mut self, depth: usize, listed: usize) {
        self.depth = depth;
        self.listed = listed;
    }

    // --- node primitives ---------------------------------------------------

    fn start_node(&mut self, kind: SyntaxKind) {
        self.flush_trivia();
        self.builder.start_node(kind.into());
    }

    fn checkpoint(&mut self) -> Checkpoint {
        self.flush_trivia();
        self.builder.checkpoint()
    }

    fn start_node_at(&mut self, checkpoint: Checkpoint, kind: SyntaxKind) {
        self.builder.start_node_at(checkpoint, kind.into());
    }

    fn finish_node(&mut self) {
        self.builder.finish_node();
    }

    /// Wrap the current token in an `ERROR` node and report `message`.
    fn error_and_bump(&mut self, message: impl Into<String>) {
        self.error(message);
        self.start_node(ERROR);
        self.bump();
        self.finish_node();
    }

    // --- token classes -----------------------------------------------------

    fn at_name(&self) -> bool {
        matches!(self.current(), IDENT | UNRESTRICTED_NAME)
    }

    fn nth_is_name(&self, n: usize) -> bool {
        matches!(self.nth(n), IDENT | UNRESTRICTED_NAME)
    }

    /// Whether a qualified name starts `n` tokens on: a name, or the
    /// `$::` of `QualifiedName = ( '$' '::' )? ( Name '::' )* Name` that
    /// roots it at the global namespace. Where only a reference can stand
    /// -- after `@`, `#`, or `metadata` with no name of its own -- a test
    /// for a name alone turned `@$::P::code` away.
    fn nth_starts_qualified(&self, n: usize) -> bool {
        self.nth_is_name(n) || (self.nth(n) == DOLLAR && self.nth(n + 1) == COLON_COLON)
    }

    /// A bare name that the next token confirms to be a declaration
    /// (`level = 3;`, `x : T;`, enum values `red;`).
    fn at_anonymous_usage(&self) -> bool {
        self.at_anonymous_usage_from(0)
    }

    /// [`Self::at_anonymous_usage`], `n` tokens on: past the `<a>` of
    /// `<a> b : T;`, which `Identification = ( '<' declaredShortName '>'
    /// )? declaredName?` lets a kind-less usage open with as well.
    ///
    /// `ordered` and `nonunique` alone are a `MultiplicityPart`, which is
    /// a `FeatureSpecializationPart` of its own: `x ordered;`.
    fn at_anonymous_usage_from(&self, n: usize) -> bool {
        self.nth_is_name(n)
            && (self.nth(n + 1).specializes_a_feature()
                || matches!(
                    self.nth(n + 1),
                    EQ | COLON_EQ
                        | SEMICOLON
                        | L_BRACE
                        | L_BRACKET
                        | DEFAULT_KW
                        | ORDERED_KW
                        | NONUNIQUE_KW
                ))
    }

    /// Does `(` open a parameter list (rather than an expression)?
    fn at_param_list(&self) -> bool {
        let k1 = self.nth(1);
        k1.is_modifier_kw()
            || k1.is_def_kind_kw()
            || k1 == L_BRACKET // `([1] myCart, [0..1] products)`
            || (matches!(k1, IDENT | UNRESTRICTED_NAME)
                && (self.nth(2).specializes_a_feature() || matches!(self.nth(2), COLON_EQ | DEFAULT_KW)))
    }

    /// Whether the `(` that lists the ends of a connector lists one that is
    /// more than a feature it refers to: counted, or with a name of its own.
    /// `ConnectorEnd = ( ownedRelationship += OwnedCrossMultiplicityMember )?
    /// ( declaredName = NAME REFERENCES )? ownedRelationship +=
    /// OwnedReferenceSubsetting`, at any place of the list and not only the
    /// first. A list of features alone is read as a sequence.
    fn lists_an_end_of_its_own(&self) -> bool {
        let mut depth = 0_usize;
        let mut before = EOF;
        for token in self.tokens[self.pos..]
            .iter()
            .filter(|t| !t.kind.is_trivia())
        {
            match token.kind {
                L_BRACKET if depth == 1 && matches!(before, L_PAREN | COMMA) => return true,
                COLON_COLON_GT | REFERENCES_KW if depth == 1 => return true,
                L_PAREN | L_BRACKET => depth += 1,
                R_PAREN | R_BRACKET if depth <= 1 => return false,
                R_PAREN | R_BRACKET => depth -= 1,
                SEMICOLON | L_BRACE | R_BRACE | EOF => return false,
                _ => {}
            }
            before = token.kind;
        }
        false
    }

    /// Whether an end with a name of its own begins `n` tokens on: `m ::>
    /// b`, `m references b`.
    fn nth_names_an_end(&self, n: usize) -> bool {
        self.nth_is_name(n) && matches!(self.nth(n + 1), COLON_COLON_GT | REFERENCES_KW)
    }

    /// Whether `binding n ::> a = b;` or `succession n ::> a then b;` stands
    /// here: `BindingConnectorDeclaration = .. | 'all'? ( 'of'?
    /// ConnectorEndMember '=' ConnectorEndMember )?` (KerML 8.2.5.5.2, and
    /// 8.2.5.5.3 the same) has a declaration only in front of the `of` or
    /// the `first`, so without one the name is the first end's.
    fn names_its_first_end(&self, kind: SyntaxKind) -> bool {
        let joins = match kind {
            BINDING_KW => EQ,
            SUCCESSION_KW => THEN_KW,
            _ => return false,
        };
        self.nth_names_an_end(0)
            && self.tokens[self.pos..].iter().map(|t| t.kind).find(|it| {
                *it == joins
                    || matches!(
                        it,
                        OF_KW | BIND_KW | FIRST_KW | SEMICOLON | L_BRACE | R_BRACE | EOF
                    )
            }) == Some(joins)
    }

    /// What stands behind the `[3] ordered` that may stand `n` tokens on.
    fn behind_a_count(&self, n: usize) -> usize {
        let mut after = n;
        if self.nth(after) == L_BRACKET {
            while !matches!(
                self.nth(after),
                R_BRACKET | SEMICOLON | L_BRACE | R_BRACE | EOF
            ) {
                after += 1;
            }
            after += 1;
            while matches!(self.nth(after), ORDERED_KW | NONUNIQUE_KW) {
                after += 1;
            }
        }
        after
    }

    /// The type an `accept` written with no payload name waits for.
    ///
    /// The name after `accept` is that type unless what follows it
    /// declares it as the payload's name.
    fn opt_accepted_type(&mut self) {
        // `accept K [3];` waits for three `K`s: `PayloadFeature = ... |
        // OwnedFeatureTyping OwnedMultiplicity?`. Only where what is counted
        // is specialized behind the brackets, `accept s [3] : K;`, is the
        // name the payload's: `MultiplicityPart FeatureSpecialization+`.
        if self.at(L_BRACKET) {
            // `accept [2] K;`: `OwnedMultiplicity OwnedFeatureTyping`
            self.multiplicity();
            if self.at_name() || self.at(DOLLAR) {
                self.start_node(TYPING);
                self.type_ref();
                self.finish_node();
            }
            return;
        }
        let after = self.behind_a_count(1);
        let names_the_payload = matches!(
            self.nth(after),
            COLON
                | TYPED_KW
                | DEFINED_KW
                | COLON_GT
                | SPECIALIZES_KW
                | SUBSETS_KW
                | CROSSES_KW | FAT_ARROW
                | COLON_GT_GT
                | REDEFINES_KW
                | COLON_COLON_GT
                | REFERENCES_KW
                | EQ
                | COLON_EQ
                | DEFAULT_KW
                | DOT
                // `accept sig after 10[s]` names the payload a trigger
                // gives a value: `Identification ... TriggerValuePart`
                | WHEN_KW
                | AT_KW
                | AFTER_KW
        );
        if self.at_name() && !names_the_payload {
            self.start_node(TYPING);
            self.type_ref();
            self.finish_node();
        } else if self.nth(1) != DOT {
            // `accept s : Sig` declares the payload `s`: `PayloadFeature =
            // Identification PayloadFeatureSpecializationPart ...`. Read as
            // a reference, it was a name that resolved to nothing standing
            // where the payload's name belongs.
            self.opt_name();
        }
    }

    fn at_expr_start(&self) -> bool {
        matches!(
            self.current(),
            IDENT
                | UNRESTRICTED_NAME
                | DECIMAL
                | REAL
                | STRING
                | TRUE_KW
                | FALSE_KW
                | NULL_KW
                // `ExtentExpression = 'all' TypeResultMember`
                | ALL_KW
                | L_PAREN
                | MINUS
                | PLUS
                | TILDE
                | NOT_KW
                | IF_KW
                | AT
                | STAR
                | DOLLAR
                | NEW_KW
        )
    }

    // --- grammar: file and members -----------------------------------------

    fn source_file(&mut self) {
        self.builder.start_node(SOURCE_FILE.into());
        while !self.at(EOF) {
            self.member();
        }
        self.flush_trivia();
        self.finish_node();
    }

    /// One member of a namespace/definition body (or of the root namespace).
    fn member(&mut self) {
        let outer = self.depth;
        if self.deepen() {
            self.member_inner();
        }
        self.depth = outer;
    }

    fn member_inner(&mut self) {
        let cp = self.checkpoint();
        let mut seen_visibility = false;
        // visibility and `#name` user-defined-keyword prefixes, in any order
        loop {
            if self.at(HASH) && self.nth_starts_qualified(1) {
                self.opt_prefix_metadata();
            } else if self.current().is_visibility_kw() {
                if seen_visibility {
                    self.error_and_bump("a member has one visibility, and it is already given");
                    continue;
                }
                seen_visibility = true;
                self.bump();
            } else {
                break;
            }
        }
        match self.current() {
            PACKAGE_KW | LIBRARY_KW | STANDARD_KW | NAMESPACE_KW => self.package(cp),
            IMPORT_KW => self.import(cp, IMPORT),
            EXPOSE_KW => self.import(cp, EXPOSE),
            ALIAS_KW => self.alias(cp),
            DOC_KW => self.documentation(cp),
            COMMENT_KW => self.comment_elem(cp),
            COMMENT_BODY => {
                // a bare `/* ... */` is a comment element about its owner
                self.start_node_at(cp, COMMENT_ELEM);
                self.bump();
                self.finish_node();
            }
            REP_KW | LANGUAGE_KW => self.rep(cp),
            FILTER_KW => self.filter_member(cp),
            AT | AT_AT => self.metadata_annotation(cp),
            // `ref level = 3;` in metadata sets `level` as `level = 3;` does:
            // `MetadataBodyUsage = 'ref'? ( ':>>' | 'redefines' )?
            // OwnedRedefinition ...` (SysML 8.2.2.27)
            REF_KW
                if self.in_metadata_body
                    && self.nth_is_name(1)
                    && self.at_anonymous_usage_from(1) =>
            {
                self.start_node_at(cp, USAGE);
                self.bump();
                self.start_node(REDEFINITION);
                self.type_ref();
                self.finish_node();
                self.usage_tail();
                self.finish_node();
            }
            DEPENDENCY_KW => self.lead_stmt(cp, DEPENDENCY),
            CONNECT_KW | BIND_KW | ALLOCATE_KW => self.lead_stmt(cp, CONNECTOR_STMT),
            IF_KW => self.if_member(cp),
            FIRST_KW | THEN_KW | ELSE_KW | WHILE_KW | UNTIL_KW | FOR_KW | LOOP_KW | MERGE_KW
            | DECIDE_KW | FORK_KW | JOIN_KW | SEND_KW | ACCEPT_KW | ASSIGN_KW | TERMINATE_KW
            | DO_KW | ENTRY_KW | EXIT_KW => self.lead_stmt(cp, CONTROL_STMT),
            TRANSITION_KW => self.transition(cp),
            SPECIALIZATION_KW | SUBCLASSIFIER_KW | SUBTYPE_KW | SUBSET_KW | REDEFINITION_KW
            | CONJUGATION_KW | DISJOINING_KW | DISJOINT_KW | INVERTING_KW | INVERSE_KW
            | FEATURING_KW | TYPING_KW => self.lead_stmt(cp, RELATION_STMT),
            // `conjugate A ~ B;` -- `Conjugation = ( 'conjugation'
            // Identification )? 'conjugate' ...`, the way `subtype A :> B;`
            // goes without its `specialization`
            CONJUGATE_KW => self.lead_stmt(cp, RELATION_STMT),
            // `render asElementTable { ... }` renders by the rendering it
            // names, the way `perform` performs by the action it names;
            // `render rendering r1 : R` declares one instead.
            PERFORM_KW | EXHIBIT_KW | EVENT_KW | INCLUDE_KW | SATISFY_KW | ASSERT_KW
            | ASSUME_KW | REQUIRE_KW | VERIFY_KW | FRAME_KW | RENDER_KW => self.adapter_usage(cp),
            NOT_KW
                if matches!(
                    self.nth(1),
                    PERFORM_KW
                        | EXHIBIT_KW
                        | EVENT_KW
                        | INCLUDE_KW
                        | SATISFY_KW
                        | ASSERT_KW
                        | ASSUME_KW
                        | REQUIRE_KW
                        | VERIFY_KW
                        | FRAME_KW
                ) =>
            {
                self.adapter_usage(cp)
            }
            // `#service def X { ... }` — definition with only user keywords
            DEF_KW => self.definition_or_usage(cp),
            // bare `locale "en_US" /* ... */` comment element
            LOCALE_KW => {
                self.start_node_at(cp, COMMENT_ELEM);
                self.bump();
                self.expect(STRING);
                self.expect(COMMENT_BODY);
                self.finish_node();
            }
            SUBJECT_KW | ACTOR_KW | STAKEHOLDER_KW | OBJECTIVE_KW | RETURN_KW | VARIANT_KW
            | DEFAULT_KW => self.kw_usage(cp),
            // a message carries a payload, and only `definition_or_usage`
            // knows that, so `message m of x = v` must go the same way
            // `abstract message m of x = v` already does
            MESSAGE_KW => self.definition_or_usage(cp),
            k if k.is_modifier_kw() || k.is_def_kind_kw() => self.definition_or_usage(cp),
            // `:>> quantity = isq.L;` — a kind-less usage starting with a
            // feature specialization
            COLON_GT | COLON_GT_GT | COLON_COLON_GT | SPECIALIZES_KW | SUBSETS_KW
            | REDEFINES_KW | REFERENCES_KW | CROSSES_KW | FAT_ARROW | EQ | COLON_EQ => {
                self.start_node_at(cp, USAGE);
                self.usage_tail();
                self.finish_node();
            }
            // `x = 1;` in a metadata body gives a feature of the metadata
            // definition its value, as `:>> x = 1;` would
            _ if self.in_metadata_body && self.at_anonymous_usage() => {
                self.start_node_at(cp, USAGE);
                self.start_node(REDEFINITION);
                self.type_ref();
                self.finish_node();
                self.usage_tail();
                self.finish_node();
            }
            // `<r> red;` in an enumeration, `<a> b : T;` -- a kind-less
            // usage with a short name: `EnumeratedValue = 'enum'? Usage`
            LT if self.nth_is_name(1)
                && self.nth(2) == GT
                && (self.at_anonymous_usage_from(3)
                    || self.nth(3).specializes_a_feature()
                    || matches!(self.nth(3), SEMICOLON | L_BRACE | L_BRACKET)) =>
            {
                self.start_node_at(cp, USAGE);
                self.opt_short_name();
                self.opt_name();
                self.element_tail();
                self.finish_node();
            }
            // `level = 3;` / `x : T;` — a kind-less (anonymous) usage
            _ if self.at_anonymous_usage() => {
                self.start_node_at(cp, USAGE);
                self.opt_name();
                self.element_tail();
                self.finish_node();
            }
            _ if self.at_expr_start() => {
                self.start_node_at(cp, EXPR_STMT);
                self.expression();
                self.end_expression_statement();
                self.finish_node();
            }
            _ => self.error_and_bump(format!(
                "expected a member (definition, usage, package, import, ...), found {:?}",
                self.current()
            )),
        }
    }

    /// `standard? library? (package | namespace) Name? Body`
    fn package(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, PACKAGE);
        self.eat(STANDARD_KW);
        self.eat(LIBRARY_KW);
        if !self.eat(PACKAGE_KW) && !self.eat(NAMESPACE_KW) {
            self.error(format!("expected `package`, found {:?}", self.current()));
        }
        self.opt_short_name();
        self.named = self.at_name();
        self.opt_name();
        self.goes_on_to_a_body("a package");
        self.element_tail();
        self.finish_node();
    }

    /// Whether a declaration that is a name and a body and nothing between
    /// them -- `PackageDeclaration = 'package' Identification`, an import, an
    /// alias -- goes on to its body. `package P [1] { }` was read without a
    /// word, and the count was nowhere in the model.
    fn goes_on_to_a_body(&mut self, what: &str) {
        if !matches!(self.current(), SEMICOLON | L_BRACE | R_BRACE | EOF) {
            self.error(format!("{what} goes on to its body: expected `;` or `{{`"));
        }
    }

    /// `import all? A::B(::* | ::**)? [filter]* Body`
    fn import(&mut self, cp: Checkpoint, node: SyntaxKind) {
        self.start_node_at(cp, node);
        self.bump();
        self.eat(ALL_KW);
        self.qualified_name(true);
        while self.at(L_BRACKET) {
            self.start_node(FILTER);
            self.bump();
            if !self.at(R_BRACKET) {
                self.expression();
            }
            self.expect(R_BRACKET);
            self.finish_node();
        }
        // `import SI::mm mm;` imports one name, and nothing follows it
        self.named = true;
        self.goes_on_to_a_body("an import");
        self.element_tail();
        self.finish_node();
    }

    /// `alias <s>? Name for A::B ;`
    fn alias(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, ALIAS);
        self.bump();
        self.opt_short_name();
        self.opt_name();
        self.expect(FOR_KW);
        self.qualified_name_chain();
        self.named = true;
        self.goes_on_to_a_body("an alias");
        self.element_tail();
        self.finish_node();
    }

    /// `doc Name? (locale "...")? /* ... */`
    fn documentation(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, DOCUMENTATION);
        self.bump();
        self.opt_short_name();
        self.opt_name();
        if self.eat(LOCALE_KW) {
            self.expect(STRING);
        }
        self.expect(COMMENT_BODY);
        self.finish_node();
    }

    /// `comment Name? (about A, B)? (locale "...")? /* ... */`
    fn comment_elem(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, COMMENT_ELEM);
        self.bump();
        self.opt_short_name();
        self.opt_name();
        if self.at(ABOUT_KW) {
            self.about_part();
        }
        if self.eat(LOCALE_KW) {
            self.expect(STRING);
        }
        self.expect(COMMENT_BODY);
        self.finish_node();
    }

    fn about_part(&mut self) {
        self.start_node(ABOUT);
        self.bump();
        self.type_ref();
        while self.eat(COMMA) {
            self.type_ref();
        }
        self.finish_node();
    }

    /// `rep Name? language "lang" /* ... */` (or bare `language "lang" /* */`)
    fn rep(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, REP);
        if self.eat(REP_KW) {
            self.opt_short_name();
            self.opt_name();
            self.expect(LANGUAGE_KW);
        } else {
            self.bump(); // `language`
        }
        self.expect(STRING);
        self.expect(COMMENT_BODY);
        self.finish_node();
    }

    /// `filter expr ;`
    fn filter_member(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, FILTER);
        self.bump();
        self.expression();
        self.expect(SEMICOLON);
        self.finish_node();
    }

    /// `@M about x; | @M { ... } | @@M ...`
    fn metadata_annotation(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, METADATA_ANNOTATION);
        self.bump();
        // `@n : M`, `@<s> n typed by M`: `MetadataUsageDeclaration = (
        // Identification ( ':' | 'typed' 'by' ) )? OwnedFeatureTyping`, as
        // after `metadata`
        let short = self.at(LT);
        self.opt_short_name();
        let typed = matches!(self.nth(1), COLON | TYPED_KW)
            || (self.nth(1) == DEFINED_KW || self.nth_is_word(1, "typed")) && self.nth(2) == BY_KW;
        // and `@ typed by M` says no name (`Identification` may be empty)
        let unnamed = self.at(TYPED_KW) || self.nth_is_word(0, "typed") && self.nth(1) == BY_KW;
        if unnamed {
            self.start_node(TYPING);
            self.bump();
            self.bump();
            self.type_ref();
            self.finish_node();
            self.named = true;
        } else if short && self.at(COLON) || self.at_name() && typed {
            self.opt_typing_name();
            self.named = true;
        } else if self.nth_starts_qualified(0) {
            self.qualified_name_chain();
            self.named = true;
        } else {
            self.error("expected the metadata definition the annotation is of");
        }
        self.metadata_tail();
        self.finish_node();
    }

    /// `connect a to b;`, `first a then b;`, `specialization s subtype ...`
    fn lead_stmt(&mut self, cp: Checkpoint, node: SyntaxKind) {
        self.start_node_at(cp, node);
        let led = self.current();
        self.bump();
        if self.at(led) {
            self.error_and_bump("this is written twice");
        }
        self.opt_statement_name(led);
        self.element_tail_from(led);
        self.finish_node();
    }

    /// The name a relationship written as a statement of its own declares:
    /// `specialization Gen subtype A specializes B;`, `dependency Use from
    /// A to B;`. It is there only where the keyword that introduces what
    /// is related follows it -- `specialization subtype A ...` names
    /// nothing -- and read as a reference, it was a name that resolved to
    /// nothing and a relationship with no name.
    fn opt_statement_name(&mut self, led: SyntaxKind) {
        let relates = |kind: SyntaxKind| match led {
            SPECIALIZATION_KW => matches!(
                kind,
                SUBTYPE_KW | SUBCLASSIFIER_KW | SUBSET_KW | REDEFINITION_KW | TYPING_KW
            ),
            CONJUGATION_KW => kind == CONJUGATE_KW,
            DISJOINING_KW => kind == DISJOINT_KW,
            INVERTING_KW => kind == INVERSE_KW,
            FEATURING_KW => kind == OF_KW,
            DEPENDENCY_KW => kind == FROM_KW,
            _ => false,
        };
        if led == FOR_KW {
            // `for i in xs` and `for n : T in xs` declare the loop
            // variable: `ForVariableDeclarationMember = UsageDeclaration`,
            // and so does `for n references p [3] in xs`
            if self.at_name() {
                self.opt_name();
                self.named = true;
            }
            return;
        }
        self.opt_short_name();
        if self.at_name() && (relates(self.nth(1)) || led.is_control_node_kw()) {
            self.opt_name();
            self.named = true;
        }
    }

    /// `merge m;`, `then fork F { ... }`: the name after a control node's
    /// keyword is the one it declares -- `MergeNode = ControlNodePrefix
    /// 'merge' UsageDeclaration ActionBody` -- however the statement goes
    /// on.
    fn control_node(&mut self) -> bool {
        self.bump();
        self.opt_short_name();
        let named = self.at_name();
        self.opt_name();
        named
    }

    /// `transition <shortName>? Name? first a then b;`
    ///
    /// `TransitionUsage = 'transition' ( UsageDeclaration 'first' )? ...`
    /// puts the declaration before `first`, so a transition that reads its
    /// own name as a reference is a transition nothing can name -- the same
    /// trap `connection k connect a to b` sets.
    fn transition(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, CONTROL_STMT);
        self.bump();
        self.opt_short_name();
        self.opt_decl_name();
        self.element_tail();
        self.finish_node();
    }

    /// `perform action a ...`, `assert not constraint ...`, `event x.y;`, ...
    fn adapter_usage(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, USAGE);
        self.eat(NOT_KW); // `not satisfy r1 by p;`
        let led = self.current();
        self.bump();
        if self.at(led) {
            self.error_and_bump("this is written twice");
        }
        self.eat(NOT_KW);
        // `SatisfyRequirementUsage = OccurrenceUsagePrefix 'assert' 'not'?
        // 'satisfy' ( OwnedReferenceSubsetting ... | 'requirement'
        // UsageDeclaration ) ...` (SysML 8.2.2.21.2)
        if led == ASSERT_KW {
            self.eat(SATISFY_KW);
        }
        let before = self.pos;
        self.opt_prefix_metadata(); // `assume #goal constraint c;`
        let annotated = self.pos != before;
        if self.current().is_def_kind_kw() {
            self.def_kind_keywords();
            self.opt_short_name();
            // after a kind keyword the name is always the one declared --
            // `ActionUsageDeclaration`, `'requirement' UsageDeclaration` --
            // so whatever follows it says nothing about that: checked
            // against the tokens a declaration is known to go on with,
            // `exhibit state s parallel { ... }` lost its name to a
            // reference that resolved to nothing
            let before = self.pos;
            self.opt_name();
            if self.at(L_PAREN) {
                self.param_list();
            }
            self.named = self.pos != before;
        } else if self.at_expr_start() {
            self.plain_target = true;
            self.expression();
            self.plain_target = false;
            self.named = true;
        } else if ends_what_is_owed(self.current())
            && !(annotated
                && matches!(
                    led,
                    ASSUME_KW | REQUIRE_KW | FRAME_KW | VERIFY_KW | RENDER_KW
                ))
        {
            // `perform ;`, `satisfy by p;`: `OwnedReferenceSubsetting` or
            // the kind keyword of a declaration, and here is neither.
            // `require #goal;` is whole: `( UsageExtensionKeyword*
            // 'constraint' | UsageExtensionKeyword+ )
            // ConstraintUsageDeclaration`, and so are the members of its
            // shape
            self.error(format!("what {} introduces is missing", said(led)));
        }
        self.element_tail();
        self.finish_node();
    }

    /// `subject x : T;`, `return x;`, `variant part v;`, `render asTree;`
    fn kw_usage(&mut self, cp: Checkpoint) {
        self.start_node_at(cp, USAGE);
        let led = self.current();
        self.bump();
        // `variant w;` names a usage the model already has: `VariantReference
        // = OwnedReferenceSubsetting FeatureSpecialization* UsageBody`, and
        // only a kind keyword -- `variant part w;` -- declares one. Read as a
        // declaration, it made a second `w` that refers to nothing.
        if led == VARIANT_KW && self.at_name() {
            self.plain_target = true;
            self.expression();
            self.plain_target = false;
            self.named = true;
            self.element_tail();
            self.finish_node();
            return;
        }
        // `ActorUsage : PartUsage = 'actor' UsageExtensionKeyword* Usage`,
        // and the same shape for `subject`, `stakeholder`, `objective`,
        // `return` and `variant`: the keyword comes first and the
        // user-defined keywords the model declares come after it, so
        // `actor #safetyEngineer a;` is a member of a requirement.
        self.opt_prefix_metadata();
        if led == VARIANT_KW
            && self.tokens[..self.pos]
                .iter()
                .rfind(|t| !t.kind.is_trivia())
                .is_some_and(|t| t.kind == VARIANT_KW)
            && matches!(self.current(), SEMICOLON | L_BRACE)
        {
            // `variant ;`: every `VariantUsageElement` says what it is
            self.error("what `variant` introduces is missing");
        }
        // `return ref result[0..*] { ... }`: what stands between the keyword
        // and the name says how the usage is, `RefPrefix`, and the name is
        // the one it declares. Read as a reference, it was the name of
        // nothing and the usage had none.
        let mut ahead = 0;
        while self.nth(ahead).is_modifier_kw() {
            ahead += 1;
        }
        if ahead > 0 && self.nth_is_name(ahead) {
            while self.current().is_modifier_kw() {
                self.bump();
            }
        }
        self.opt_short_name();
        let before = self.pos;
        self.opt_decl_name();
        self.named = self.pos != before;
        // `return part x;`, `variant part v;`: the keyword leads a
        // declaration its kind keyword comes after
        self.element_tail_licensed(led, Licence::Next);
        self.finish_node();
    }

    /// Bump a definition/usage kind keyword sequence (`part`, `use case`,
    /// `assoc struct`, `succession flow`, ...).
    fn def_kind_keywords(&mut self) {
        while self.current().is_def_kind_kw() {
            let k = self.current();
            self.carries_payload |= matches!(k, FLOW_KW | MESSAGE_KW);
            self.bump();
            if k == USE_KW {
                self.eat(CASE_KW);
            }
            if self.at(k) {
                self.error_and_bump("this is already said of the declaration");
            }
            if !matches!(k, ASSOC_KW | SUCCESSION_KW) {
                break;
            }
        }
    }

    /// Definitions and usages share modifiers and kind keywords; `def` (or a
    /// KerML classifier kind) decides definition vs usage.
    fn opt_prefix_metadata(&mut self) {
        while self.at(HASH) && self.nth_starts_qualified(1) {
            self.start_node(PREFIX_METADATA);
            self.bump();
            self.qualified_name_chain();
            self.finish_node();
        }
    }

    /// A declaration may lead straight into another one -- `end x feature y
    /// : T` -- so this recurses through `element_tail` without ever passing
    /// through `member`, and needs its own share of the depth budget.
    fn definition_or_usage(&mut self, cp: Checkpoint) {
        let outer = self.depth;
        if self.deepen() {
            self.definition_or_usage_inner(cp);
        }
        self.depth = outer;
    }

    fn definition_or_usage_inner(&mut self, cp: Checkpoint) {
        let effect = std::mem::take(&mut self.declaring_effect);
        let handed = std::mem::take(&mut self.handed_body);
        let gone_on_to = std::mem::take(&mut self.gone_on_to);
        let mut ended = false;
        let mut prefixed = false;
        let mut written: Vec<SyntaxKind> = Vec::new();
        loop {
            if self.current().is_modifier_kw() {
                let here = self.current();
                ended |= here == END_KW;
                prefixed = true;
                let direction = |k: SyntaxKind| matches!(k, IN_KW | OUT_KW | INOUT_KW);
                if written.contains(&here) {
                    self.error_and_bump("this is already said of the declaration");
                    continue;
                }
                if direction(here) && written.iter().any(|&k| direction(k)) {
                    self.error_and_bump("a feature has one direction, and it is already given");
                    continue;
                }
                written.push(here);
                self.bump();
            } else if self.at(HASH) && self.nth_starts_qualified(1) {
                self.opt_prefix_metadata();
            } else {
                break;
            }
        }
        // `abstract message messages : M ...` — message declarations after
        // modifiers behave like a usage kind
        self.carries_payload = self.at(MESSAGE_KW);
        if self.eat(MESSAGE_KW) && self.at(MESSAGE_KW) {
            self.error_and_bump("this is already said of the declaration");
        }
        let is_classifier = matches!(
            self.current(),
            TYPE_KW
                | CLASSIFIER_KW
                | CLASS_KW
                | DATATYPE_KW
                | STRUCT_KW
                | ASSOC_KW
                | BEHAVIOR_KW
                | FUNCTION_KW
                | PREDICATE_KW
                | INTERACTION_KW
                | METACLASS_KW
        );
        // `MetadataUsageDeclaration = ( Identification ( ':' | 'typed'
        // 'by' ) )? OwnedFeatureTyping` -- what follows the keyword is
        // the metadata definition, not a name, unless a name is spelled
        // out in front of it. `metadata Classified { ... }` says what
        // `@Classified { ... }` says.
        let is_metadata = self.at(METADATA_KW);
        let is_connector = matches!(self.current(), CONNECTOR_KW | INTERFACE_KW);
        let kinded = self.current().is_def_kind_kw();
        let kind_kw = self.current();
        self.def_kind_keywords();
        let node = if self.at(DEF_KW) || is_classifier {
            DEFINITION
        } else {
            USAGE
        };
        if gone_on_to && node == DEFINITION {
            // `for #M part def P { }` was read without a word, and the
            // definition taken for the body of the loop
            self.error("a definition stands by itself: a declaration goes on to a usage");
        }
        self.start_node_at(cp, node);
        self.eat(DEF_KW);
        self.eat(ALL_KW); // `struct all Curve` — sufficiency marker
                          // `inv false x { ... }` negates the invariant: `Invariant =
                          // FeaturePrefix 'inv' ( 'true' | isNegated ?= 'false' )?
                          // FeatureDeclaration? ...`, before the name it declares
        if kind_kw == INV_KW && matches!(self.current(), TRUE_KW | FALSE_KW) {
            self.bump();
        }
        self.opt_prefix_metadata();
        self.opt_short_name();
        let before = self.pos;
        // what a nameless definition may go straight on to:
        // `DefinitionDeclaration = Identification? SubclassificationPart?`,
        // and KerML's `TypeRelationshipPart`s after it
        let relates = matches!(
            self.current(),
            SPECIALIZES_KW
                | CONJUGATES_KW
                | DISJOINT_KW
                | UNIONS_KW
                | INTERSECTS_KW
                | DIFFERENCES_KW
        ) && (self.nth_is_name(1) || self.nth(1) == FROM_KW);
        if node == DEFINITION {
            // `def` has been read, and a definition's name is the only
            // thing that belongs after it
            if self.current().is_keyword() && !relates {
                self.keyword_as_name();
            } else {
                self.opt_name();
            }
        } else if is_metadata {
            self.opt_typing_name();
        } else {
            // usages: only take a name the next token confirms, so that
            // `flow p1.torque to p2.torque;` keeps `p1.torque` an expression
            self.declaring_effect = effect;
            // `end x part p;`: what stands before the declaration of the end
            // is the name of its cross feature (`OwnedCrossFeature =
            // BasicUsagePrefix UsageDeclaration`), counted or not
            if ended && !kinded && self.at_name() && self.nth_begins_a_declaration(1) {
                self.opt_name();
            } else if !self.names_its_first_end(kind_kw) {
                self.opt_decl_name();
            }
            self.declaring_effect = false;
        }
        // Only what connects may open on the features it connects --
        // `flow a.b to c.d`, `succession a then b`, `binding x = y`;
        // anything else has a name there or nothing, and `part 123;` or
        // `part x :: A;` read as a usage with a stray expression after it
        let connects = matches!(
            kind_kw,
            FLOW_KW
                | SUCCESSION_KW
                | BINDING_KW
                | CONNECTOR_KW
                | CONNECTION_KW
                | INTERFACE_KW
                | ALLOCATION_KW
        );
        // Some words that start an expression also belong straight after
        // the kind keyword of a nameless declaration: `action if c { }`
        // (`ActionNodeUsageDeclaration = 'action' UsageDeclaration?`
        // before an `IfNode`), `inv false { ... }` (`'inv' ( 'true' |
        // 'false' )?`) and `type ~ A;` (`ConjugationPart`). A name the
        // next token did not confirm is only wrong here when a path goes
        // on from it; `part x` still being typed has its own error.
        let belongs = match self.current() {
            IF_KW | TILDE => true,
            IDENT | UNRESTRICTED_NAME => !matches!(self.nth(1), COLON_COLON | DOT),
            _ => false,
        };
        if self.pos == before
            && !is_metadata
            && (kind_kw.is_def_kind_kw()
                || node == DEFINITION
                // `end true [1] part x;`: the name of a cross feature
                || ended && matches!(self.current(), TRUE_KW | FALSE_KW | NULL_KW))
            && !connects
            && self.at_expr_start()
            && !self.at(L_PAREN)
            && !belongs
        {
            let word = &self.text[self.current_range()];
            let message = if self.at_name() {
                format!("expected the name it declares: `{word}` goes on into a path, and a declared name is one name")
            } else {
                format!("expected the name it declares, found `{word}`")
            };
            self.error(message);
        }
        let unnamed = self.pos == before && self.at(L_BRACKET);
        // `end [*] ref cause : Situation;` writes a cross multiplicity
        // between the `end` and the declaration of the end, as `end [1]
        // part x : T;` does: `EndUsagePrefix = 'end'
        // OwnedCrossMultiplicityMember? ...`. With no kind keyword after
        // it the declaration went on as the end's own, and its name was
        // read as a reference to nothing.
        if ended && !kinded && node == USAGE && unnamed {
            self.multiplicity();
            // only the run of prefixes straight up to the name: `end [1] in
            // ordered part bead` names its end after a kind keyword, which
            // reads the way it always has
            let mut ahead = 0;
            while self.nth(ahead).is_modifier_kw() {
                ahead += 1;
            }
            if ahead > 0 && self.nth_is_name(ahead) {
                let nested = self.checkpoint();
                self.definition_or_usage(nested);
                self.finish_node();
                return;
            }
            self.opt_decl_name();
        }
        if self.at(L_PAREN) && is_connector {
            // KerML's `connector c (a, b, c);` lists the ends it connects,
            // and so does `interface (a, b);` (`InterfaceUsageDeclaration
            // = .. | InterfacePart`)
            self.connector_ends();
        } else if self.at(L_PAREN) {
            self.param_list();
        }
        let stops = std::mem::replace(&mut self.stops_at_then, effect);
        self.named = self.pos != before;
        self.handed_body = handed;
        self.joins_two = kind_kw == BINDING_KW && node == USAGE;
        self.declares_action = kind_kw == ACTION_KW && node == USAGE;
        if is_metadata && node == USAGE {
            self.metadata_tail();
        } else if ended {
            // `end x [1..*] feature y : T;` goes on to declare the end's
            // feature, which is what lets a kind keyword follow
            let licence = match kinded {
                true => Licence::Throughout,
                false => Licence::Crossing,
            };
            self.element_tail_licensed(EOF, licence);
        } else if prefixed && !kinded {
            // `in event occurrence e;`, `variation perform action a;`:
            // the modifiers lead a declaration their kind keyword comes
            // after, by way of the word that adapts it
            self.element_tail_licensed(EOF, Licence::Next);
        } else {
            self.element_tail();
        }
        self.stops_at_then = stops;
        self.carries_payload = false;
        self.finish_node();
    }

    /// Everything after the lead-in of a declaration or statement, up to and
    /// including the body (`;` or `{ ... }`). Tolerant by design: feature
    /// specializations, multiplicities, values, statement continuation
    /// keywords and expressions may appear in any order.
    fn element_tail(&mut self) {
        self.element_tail_from(EOF);
    }

    /// [`element_tail`], told which keyword the statement's lead-in
    /// consumed. Only a flow keyword matters: a nameless declaration
    /// written after `then` is the action the succession runs into,
    /// where the same shape after `do` is the statement's own body.
    fn element_tail_from(&mut self, led: SyntaxKind) {
        let licence = match led {
            // `for i in xs { ... }`: the `in` is the statement's own
            FOR_KW => Licence::Throughout,
            _ => Licence::No,
        };
        self.element_tail_licensed(led, licence);
    }

    /// [`element_tail_from`], told whether what leads the statement lets
    /// a kind keyword follow.
    fn element_tail_licensed(&mut self, led: SyntaxKind, licence: Licence) {
        // What the last turn of the loop dispatched on, starting from
        // the lead-in, so `then action { ... }` reads alike whether the
        // `then` opened the statement or came part-way through it.
        let mut previous = led;
        // where that stands: the last token read
        let mut previous_range = self.tokens[..self.pos]
            .iter()
            .rfind(|t| !t.kind.is_trivia())
            .map_or(0..0, |t| t.range.clone());
        let handed = std::mem::take(&mut self.handed_body);
        // `if c action t { }` and `while c action b { }` hand the node its
        // body as a declaration: `ActionBodyParameter = ( 'action'
        // UsageDeclaration? )? '{' ActionBodyItem* '}'`, once, after what
        // the node asks
        let mut hands = matches!(led, IF_KW | WHILE_KW);
        let names_a_node = std::mem::take(&mut self.declares_action);
        let joins_two = std::mem::take(&mut self.joins_two) || led == BIND_KW;
        if led == ACCEPT_KW {
            let before = self.pos;
            self.opt_accepted_type();
            self.named |= self.pos != before;
        }
        // Whether a kind keyword may come next. Only a few words declare
        // something part-way through a statement -- `then action b`, `do
        // action D`, `end x [1] feature y` -- with any modifiers between
        // (`then event occurrence e`). Anywhere else a kind keyword is the
        // next declaration, and this one was left without its `;`: `part
        // def A` then `part a : A;` on the next line read as one
        // declaration owning the other, with no error, and the formatter
        // then joined the two lines into one.
        let opens = |kind: SyntaxKind| {
            matches!(
                kind,
                THEN_KW | ELSE_KW | FIRST_KW | DO_KW | ENTRY_KW | EXIT_KW | LOOP_KW
            )
        };
        // and what may stand between that word and the kind keyword
        let keeps = |kind: SyntaxKind| {
            kind.is_def_kind_kw()
                || kind.is_modifier_kw()
                || kind.is_visibility_kw()
                || matches!(
                    kind,
                    PERFORM_KW
                        | EXHIBIT_KW
                        | EVENT_KW
                        | INCLUDE_KW
                        | SATISFY_KW
                        | ASSERT_KW
                        | ASSUME_KW
                        | REQUIRE_KW
                        | VERIFY_KW
                        | FRAME_KW
                )
        };
        let mut throughout = matches!(licence, Licence::Throughout | Licence::Crossing);
        // `end x [1] nonunique part :> p;`, `end [1] part :> p;`: what stands
        // before the word that says the kind is the cross feature, and the
        // end behind it need not have a name (`EndUsagePrefix = 'end' (
        // OwnedCrossFeatureMember )?`)
        let crosses = licence == Licence::Crossing;
        let mut licensed = licence != Licence::No || opens(led);
        // Whether what was read last ends an operand -- a name, a type, a
        // value, a multiplicity -- that another may not follow until some
        // word joins them: `part x y;`, `part x : A B;`, `part x = 1 2;`
        // and `part x [1] [2];` say nothing a model can mean.
        let mut operand = std::mem::take(&mut self.named);
        let mut counted = false;
        let mut flowing = false;
        // What a declaration says once: its typing, its value and each
        // of `ordered` and `nonunique`. A word that joins a second
        // operand -- `connect a to b`, `first a then b` -- starts afresh.
        let mut given: Vec<SyntaxKind> = Vec::new();
        // What the statement has yet to say before it may end: a `while`,
        // an `if` and a `for` hand on to a body, and `assign` gives a value
        let owes = |kind: SyntaxKind| match kind {
            WHILE_KW | FOR_KW => Some("`{`: a loop goes on to the body it repeats"),
            IF_KW => Some("`{` or `then`: an `if` goes on to what it decides"),
            ASSIGN_KW => Some("`:=`: `assign` goes on to the value it gives"),
            DEPENDENCY_KW => Some("`to`: a dependency goes on to what it depends on"),
            _ => None,
        };
        let mut owing = owes(led).map(|what| (what, previous_range.clone()));
        // the word before this tail, which `led` does not say of a declaration
        let mut after_a_kind = self.tokens[..self.pos]
            .iter()
            .rfind(|t| !t.kind.is_trivia())
            .map(|t| t.kind);
        let mut stands_for_a_name = false;
        let mut sends = led == SEND_KW;
        let mut loops = led == FOR_KW;
        let mut decides = led == IF_KW;
        loop {
            let here = self.current();
            // no keyword of a statement is written twice in a row, and
            // no comma: `send send x`, `via via p`, `a, , b`
            // -- save the words that each lead an operand of their own:
            // `redefines a redefines b`, `unions A unions B`
            let leads_operand = matches!(
                here,
                TYPED_KW
                    | DEFINED_KW
                    | SPECIALIZES_KW
                    | SUBSETS_KW
                    | CROSSES_KW
                    | FAT_ARROW
                    | REDEFINES_KW
                    | REFERENCES_KW
                    | CHAINS_KW
                    | UNIONS_KW
                    | INTERSECTS_KW
                    | DIFFERENCES_KW
                    | DISJOINT_KW
                    | INVERSE_KW
                    | FEATURED_KW
                    | CONJUGATES_KW
                    | ABOUT_KW
            );
            if here == previous && !leads_operand && (here.is_keyword() || here == COMMA) {
                self.error_and_bump("this is written twice");
                continue;
            }
            // a typing may be said again: `FeatureSpecializationPart =
            // FeatureSpecialization+ ..`, of which `Typings` is one
            let once = match here {
                EQ | COLON_EQ | DEFAULT_KW => Some(EQ),
                ORDERED_KW | NONUNIQUE_KW => Some(here),
                _ => None,
            };
            if let Some(once) = once {
                if given.contains(&once) {
                    self.error(match once {
                        EQ => "the declaration is already given a value",
                        _ => "this is already said of the declaration",
                    });
                }
                given.push(once);
            } else if matches!(
                here,
                OF_KW
                    | FROM_KW
                    | TO_KW
                    | VIA_KW
                    | THEN_KW
                    | ELSE_KW
                    | FIRST_KW
                    | DO_KW
                    | BY_KW
                    | ACCEPT_KW
                    | SEND_KW
                    | ASSIGN_KW
                    | CONNECT_KW
                    | BIND_KW
                    | ALLOCATE_KW
                    | FOR_KW
                    | AT_KW
                    | AFTER_KW
                    | WHEN_KW
                    | IF_KW
                    | COMMA
                    | L_PAREN
            ) {
                given.clear();
            }
            let was_operand = std::mem::replace(
                &mut operand,
                matches!(
                    here,
                    COLON
                        | TYPED_KW
                        | DEFINED_KW
                        | COLON_GT
                        | SPECIALIZES_KW
                        | SUBSETS_KW
                        | CROSSES_KW
                        | FAT_ARROW
                        | COLON_GT_GT
                        | REDEFINES_KW
                        | COLON_COLON_GT
                        | REFERENCES_KW
                        | EQ
                        | COLON_EQ
                        | DEFAULT_KW
                        | CHAINS_KW
                        | UNIONS_KW
                        | INTERSECTS_KW
                        | DIFFERENCES_KW
                        | DISJOINT_KW
                        | INVERSE_KW
                        | FEATURED_KW
                        | CONJUGATES_KW
                        | CONJUGATE_KW
                        | TILDE
                        | ABOUT_KW
                ),
            );
            // A word that introduces something is followed by it: `connect p
            // to ;`, `accept S via ;`, `loop { } until ;` and `dependency p
            // to q, ;` were read as statements that say less than was
            // written, and nobody was told.
            // Said at the word, and not of one that is refused itself.
            let range = std::mem::replace(&mut previous_range, self.current_range());
            sends |= here == SEND_KW;
            loops |= here == FOR_KW;
            decides |= here == IF_KW;
            // `action a while c action b { }`: a loop with a name is handed
            // its body as one without a name is
            hands |= names_a_node && here == WHILE_KW;
            // `send 1 to { p };`, `for i in { xs } { }`, and `to` is an
            // expression in a `send` alone
            let asks = !was_operand
                && (introduces_an_expression(previous)
                    || sends && previous == TO_KW
                    || loops && previous == IN_KW);
            // `part after { }`: the word stands where the name does, and is
            // told of as one. `action while { c } { }` goes on to a body.
            let named_so = std::mem::replace(
                &mut stands_for_a_name,
                after_a_kind.take().unwrap_or(previous).is_def_kind_kw() && !was_operand,
            ) && !(previous == WHILE_KW && self.is_followed_by_a_body());
            let begins = asks && !named_so && matches!(here, L_BRACE | IF_KW);
            let ends = here == SEMICOLON || here == L_BRACE && !begins;
            match (here, owing.take()) {
                // a body is what a loop and an `if` go on to
                (L_BRACE, Some((what, _)))
                    if ends && [owes(WHILE_KW), owes(IF_KW)].contains(&Some(what)) => {}
                (THEN_KW | COLON_EQ, _) => {}
                (TO_KW, Some((what, _))) if owes(DEPENDENCY_KW) == Some(what) => {}
                (_, Some((what, at))) if ends => self.error_at(&at, format!("expected {what}")),
                (_, before) => {
                    owing = owes(here)
                        .filter(|_| !begins)
                        .map(|what| (what, self.current_range()))
                        .or(before);
                }
            }
            let owed =
                !was_operand && !begins && owes_what_follows(previous) && ends_what_is_owed(here)
                    || here == SEMICOLON && matches!(previous, THEN_KW | ELSE_KW);
            if owed {
                self.error_at(
                    &range,
                    format!("what {} introduces is missing", said(previous)),
                );
            }
            let was_counted = std::mem::replace(&mut counted, here == L_BRACKET);
            let after_flow = matches!(previous, THEN_KW | ELSE_KW | FIRST_KW);
            // ... or behind words that stand before a kind: `then ref
            // snapshot s;`
            flowing =
                after_flow || flowing && (previous.is_modifier_kw() || previous.is_visibility_kw());
            let after_connect = matches!(previous, CONNECT_KW | ALLOCATE_KW);
            // `#M perform a [3];`: the brackets count what is performed, as
            // they do without the `#M` ([`Self::adapter_usage`])
            let adapts = matches!(
                previous,
                PERFORM_KW
                    | EXHIBIT_KW
                    | EVENT_KW
                    | INCLUDE_KW
                    | SATISFY_KW
                    | ASSERT_KW
                    | ASSUME_KW
                    | REQUIRE_KW
                    | VERIFY_KW
                    | FRAME_KW
            );
            let after_do = previous == DO_KW;
            previous = here;
            let may_declare = throughout || licensed;
            licensed = opens(here) || (licensed && keeps(here));
            match here {
                // `do action D then S2;` -- the `then` is the transition's
                THEN_KW if self.stops_at_then => return,
                SEMICOLON => {
                    self.start_node(BODY);
                    self.bump();
                    self.finish_node();
                    return;
                }
                L_BRACE if begins => {
                    self.expression();
                    operand = true;
                }
                L_BRACE => {
                    self.body();
                    // `if c { ... } else { ... }` carries on past its
                    // first body; nothing else in the language does --
                    // and a body handed to an `if` leaves its `else` to it
                    // -- as `then action terminate { } else b;` leaves it to
                    // the next (`ActionTargetSuccessionMember`)
                    if self.at(ELSE_KW) && !handed && decides {
                        if self.else_if() {
                            return;
                        }
                        continue;
                    }
                    return;
                }
                EOF | R_BRACE => {
                    self.error("expected `;` or `{`");
                    return;
                }
                COLON | TYPED_KW | DEFINED_KW => self.typing_part(),
                COLON_GT | SPECIALIZES_KW | SUBSETS_KW | CROSSES_KW | FAT_ARROW => {
                    self.relationship_part(SUBSETTING)
                }
                COLON_GT_GT | REDEFINES_KW => self.relationship_part(REDEFINITION),
                COLON_COLON_GT | REFERENCES_KW => self.relationship_part(REFERENCES),
                CHAINS_KW | UNIONS_KW | INTERSECTS_KW | DIFFERENCES_KW | DISJOINT_KW
                | INVERSE_KW | FEATURED_KW | CONJUGATES_KW | CONJUGATE_KW | TILDE => {
                    self.kerml_relation_part()
                }
                L_BRACKET if was_counted => {
                    self.error("a multiplicity is already given");
                    self.multiplicity();
                }
                L_BRACKET => self.multiplicity(),
                // `bind a = m ::> b;`: the second end names itself, and the
                // `=` stands before it alone, as before one that is counted
                EQ if joins_two && self.nth_names_an_end(1) => {
                    self.start_node(VALUE);
                    self.bump();
                    self.finish_node();
                    operand = false;
                }
                EQ | COLON_EQ | DEFAULT_KW => self.value_part(),
                ABOUT_KW => self.about_part(),
                // `( cause1 ::> causer1, ... )` is a parameter list;
                // `for n in (1, 2, 3)` is an expression
                // `connect ([1] w.a, [1] w.b, [2] w.c)` lists the ends
                L_PAREN
                    if after_connect
                        && (self.at_param_list() || self.lists_an_end_of_its_own()) =>
                {
                    self.connector_ends()
                }
                L_PAREN if self.at_param_list() => self.param_list(),
                L_PAREN if after_connect => {
                    self.expression();
                    self.ends_with_an_end();
                }
                L_PAREN => self.expression(),
                // statement continuation keywords and misc glue
                // `flow f of Fuel from a to b` carries a payload; KerML's
                // `binding b of a = c` names a connector end with the same
                // keyword, and the `=` after it is what tells them apart
                // KerML also writes `binding instant[n] of [0..1] a = ...`,
                // where what follows `of` is a multiplicity rather than the
                // payload's type
                // `inverting i inverse a of b;` and `featuring f of g by T;`
                // relate the feature after `of`, and carry no payload
                OF_KW
                    if (self.nth_is_name(1)
                        || self.carries_payload && self.nth(1) == L_BRACKET)
                        // `binding c of n ::> a = b;` names its first end
                        && !(joins_two && self.nth_names_an_end(1))
                        && !matches!(led, INVERTING_KW | INVERSE_KW | FEATURING_KW) =>
                {
                    self.payload_part();
                    operand = true;
                }
                // `flow of true [2] : T`: a payload has a name there, and no
                // value, which `true [2]` would be
                OF_KW
                    if self.carries_payload
                        && matches!(self.nth(1), TRUE_KW | FALSE_KW | NULL_KW) =>
                {
                    self.bump();
                    self.keyword_as_name();
                    operand = true;
                }
                // `accept S;` waits for an `S`: `PayloadFeature = ... |
                // OwnedFeatureTyping OwnedMultiplicity?`. A lone name is the
                // type, since naming the payload takes the `:` (or a value)
                // that `accept s : S` writes after it. Read as a name, the
                // payload was called `S` and typed by nothing.
                ACCEPT_KW => {
                    self.bump();
                    let before = self.pos;
                    self.opt_accepted_type();
                    operand = self.pos != before;
                }
                // `for i in all P { }`: `ExtentExpression`, and not the `all`
                // of a declaration
                ALL_KW if asks => {
                    self.expression();
                    operand = true;
                }
                OF_KW | FROM_KW | TO_KW | VIA_KW | THEN_KW | ELSE_KW | FIRST_KW | AT_KW
                | AFTER_KW | WHEN_KW | UNTIL_KW | WHILE_KW | DO_KW | BY_KW | ALL_KW
                | PARALLEL_KW | ASSIGN_KW | SEND_KW | TERMINATE_KW | LOOP_KW | ORDERED_KW
                | NONUNIQUE_KW | CONNECT_KW | BIND_KW | ALLOCATE_KW | SUBTYPE_KW | SUBSET_KW
                | REDEFINITION_KW | TYPING_KW | SPECIALIZATION_KW | SUBCLASSIFIER_KW | COMMA
                | QUESTION | QUESTION_QUESTION | LANGUAGE_KW => self.bump(),
                k if k.is_control_node_kw() => operand = self.control_node(),
                // `action f for i in xs { ... }` declares its loop variable
                // as the statement form does
                FOR_KW => {
                    self.bump();
                    self.opt_statement_name(FOR_KW);
                    // the loop variable is this tail's operand, and left
                    // in the flag it would be taken by the first member
                    // of the body: `action f for i in xs { first a then
                    // b; }` read `a` as following a name
                    operand = std::mem::take(&mut self.named);
                    // `for i : T in xs`: the `in` is the loop's own
                    throughout = true;
                }
                // `then timeslice bob { ... }`, `then ref individual snapshot
                // s;` declare the occurrence the flow runs into, as `then
                // part p;` does, and `end x snapshot p;` the end behind the
                // cross feature `x`: neither needs a word for its kind
                // (`IndividualUsage`, `PortionUsage`, SysML 8.2.2.9.2)
                TIMESLICE_KW | SNAPSHOT_KW | INDIVIDUAL_KW if flowing || crosses => {
                    let nested = self.checkpoint();
                    self.gone_on_to = true;
                    self.definition_or_usage(nested);
                    return;
                }
                // `then message m of T` declares the message the flow
                // runs into, before what it carries
                MESSAGE_KW => {
                    self.bump();
                    let before = self.pos;
                    self.opt_decl_name();
                    operand = self.pos != before;
                }
                // `then event o.e[1];`, `then perform body;`, `then include
                // u { ... }`: the step the flow runs into, declared the way
                // the same words declare it as a member -- `then action a`
                // already is. Read as loose words of the statement, what
                // the step adapts was never looked up, and `then perform
                // nope;` passed.
                PERFORM_KW | EXHIBIT_KW | EVENT_KW | INCLUDE_KW | SATISFY_KW | ASSERT_KW
                | ASSUME_KW | REQUIRE_KW | VERIFY_KW | FRAME_KW => {
                    if after_flow {
                        let nested = self.checkpoint();
                        let outer = self.depth;
                        if self.deepen() {
                            self.adapter_usage(nested);
                        }
                        self.depth = outer;
                        return;
                    }
                    self.bump();
                    // `end assert not c;`: the `not` is the assertion's and no
                    // part of what is asserted, as in `assert not c;`
                    if here == ASSERT_KW {
                        self.eat(NOT_KW);
                    }
                }
                k if k.is_visibility_kw() && !may_declare => {
                    self.error_and_bump("a visibility stands before the member it is of")
                }
                k if k.is_visibility_kw() => self.bump(),
                // `connect [1] lugNutPort ::> wheel.lugNutPort to ...` — a
                // named connector end; parse just the name and its
                // reference so `to`/`from` stay with the enclosing statement
                _ if self.at_name() && matches!(self.nth(1), COLON_COLON_GT | REFERENCES_KW) => {
                    if was_operand {
                        self.error("a connector end names itself before what it references, and nothing joins it to what comes before");
                    }
                    self.start_node(USAGE);
                    self.opt_name();
                    self.relationship_part(REFERENCES);
                    self.finish_node();
                    operand = true;
                }
                // `end [0..1] #M feature x : X;` — a prefix metadata
                // annotation may follow the multiplicity, since
                // `FeaturePrefix` puts the `PrefixMetadataMember`s after
                // the cross feature an `end` may carry. What it
                // annotates is the feature the declaration goes on to
                // name, so it opens the nested declaration rather than
                // being read as part of the one already open.
                HASH if self.nth_starts_qualified(1) && may_declare => {
                    let nested = self.checkpoint();
                    self.gone_on_to = true;
                    self.definition_or_usage(nested);
                    return;
                }
                // `end x [1..*] feature y : T redefines z;` — a nested
                // feature declaration ends the enclosing element, and so
                // does the nameless `then action { ... }`, which declares
                // the action the succession runs into, and the nameless `do
                // action { ... } then b` of a transition, whose braces are
                // no body of the transition: `TransitionPerformActionUsage =
                // PerformActionUsageDeclaration ( '{' ActionBodyItem* '}' )?`
                k if may_declare
                    && k.is_def_kind_kw()
                    && (self.nth_is_name(1)
                        || crosses
                        || (after_flow && self.nth(1) == L_BRACE)
                        || (after_do
                            && matches!(self.nth(1), L_BRACE | COLON)
                            && self.goes_on_to_then())) =>
                {
                    let nested = self.checkpoint();
                    self.declaring_effect = after_do;
                    self.gone_on_to = true;
                    self.definition_or_usage(nested);
                    if after_do && self.at(THEN_KW) {
                        continue;
                    }
                    return;
                }
                ACTION_KW
                    if hands && was_operand && (self.nth_is_name(1) || self.nth(1) == L_BRACE) =>
                {
                    hands = false;
                    let nested = self.checkpoint();
                    self.handed_body = true;
                    self.definition_or_usage(nested);
                    // the `until` after a loop's body closes it as a
                    // statement of its own, as after `loop action b { }`
                    if self.at(ELSE_KW) {
                        if self.else_if() {
                            return;
                        }
                        continue;
                    }
                    return;
                }
                k if may_declare && (k.is_def_kind_kw() || k.is_modifier_kw()) => self.bump(),
                // the next declaration, where this one should have ended:
                // said here, and left for the body to read as its own
                k if k.is_def_kind_kw() || k.is_modifier_kw() => {
                    let word = self.tokens[self.pos..]
                        .iter()
                        .find(|t| !t.kind.is_trivia())
                        .map_or("", |t| &self.text[t.range.clone()]);
                    self.error(format!(
                        "expected `;` or `{{` before `{word}`: the declaration before it is not ended"
                    ));
                    return;
                }
                // `if` guards a transition: `accept S if ready then on`
                _ if self.at_expr_start() && was_operand && !matches!(here, L_PAREN | IF_KW) => {
                    let word = self.tokens[self.pos..]
                        .iter()
                        .find(|t| !t.kind.is_trivia())
                        .map_or("", |t| &self.text[t.range.clone()]);
                    self.error(format!(
                        "unexpected `{word}`: nothing joins it to what comes before"
                    ));
                    self.expression();
                    operand = true;
                }
                _ if self.at_expr_start() => {
                    self.guard = here == IF_KW && !asks;
                    // `action q if c action t { }`: a named `if` is handed
                    // its body as one without a name is
                    hands |= names_a_node && self.guard;
                    self.plain_target = adapts;
                    self.expression();
                    self.plain_target = false;
                    operand = true;
                }
                _ => self.error_and_bump(format!(
                    "unexpected token {:?} in declaration",
                    self.current()
                )),
            }
        }
    }

    /// `else if d { ... }` hands the branch an `if` of its own --
    /// `ActionBodyParameterMember | IfNodeParameterMember` -- and read on in
    /// the statement before it its condition was a loose expression and its
    /// body a second `else`. Whether that is what the `else` here goes on to.
    fn else_if(&mut self) -> bool {
        if self.nth(1) != IF_KW {
            return false;
        }
        self.bump(); // `else`
        let cp = self.checkpoint();
        // the branch is an `if` inside this one, however flat it is written
        let outer = self.depth;
        if self.deepen() {
            self.if_member(cp);
        }
        self.depth = outer;
        true
    }

    /// `if c then a else b;` and `if c { ... } else { ... }` are one action
    /// usage -- `IfNode : IfActionUsage = ... 'if' ExpressionParameterMember
    /// ActionBodyParameterMember ( 'else' ActionBodyParameterMember )?` --
    /// while `if c ? t else f` is the conditional expression.
    ///
    /// The `?` is what tells them apart and it only turns up after the
    /// condition, so the node is wrapped once the condition has been read.
    fn if_member(&mut self, cp: Checkpoint) {
        self.bump(); // `if`
        self.expression();
        if self.at(QUESTION) {
            self.bump();
            self.expression();
            if self.eat(ELSE_KW) {
                self.expression();
            } else {
                self.error("expected `else`: a conditional expression gives both values");
            }
            self.start_node_at(cp, COND_EXPR);
            self.finish_node();
            self.start_node_at(cp, EXPR_STMT);
            self.end_expression_statement();
            self.finish_node();
            return;
        }
        self.start_node_at(cp, CONTROL_STMT);
        // `if f f.image then shoot;`: the condition is one expression
        self.named = true;
        self.element_tail_from(IF_KW);
        self.finish_node();
    }

    /// What ends an expression written as a member: a `;`, or the end
    /// of the body it is the result of. Anything else -- `speed speed :
    /// T;`, `{ a.b b.c < 1 }`, `xs->forAll forAll { ... }` -- runs two
    /// members together.
    fn end_expression_statement(&mut self) {
        if self.eat(SEMICOLON) || matches!(self.current(), R_BRACE | EOF) {
            return;
        }
        if self.at(L_BRACE) {
            // read as a body all the same, so what it holds is not
            // taken for members of the one around it
            self.error("an expression has no body: expected `;`");
            self.body();
            return;
        }
        self.error("expected `;` after the expression");
    }

    /// `{ member* }`
    fn body(&mut self) {
        self.start_node(BODY);
        self.bump();
        let outer = self.in_metadata_body;
        self.in_metadata_body = std::mem::take(&mut self.opens_metadata_body);
        let stops = std::mem::take(&mut self.stops_at_then);
        let listed = std::mem::take(&mut self.in_list);
        while !matches!(self.current(), R_BRACE | EOF) {
            self.member();
        }
        self.in_list = listed;
        self.stops_at_then = stops;
        self.in_metadata_body = outer;
        self.expect(R_BRACE);
        self.finish_node();
    }

    /// The rest of a kind-less usage, whose body is a metadata body when
    /// it is itself written in one.
    fn usage_tail(&mut self) {
        if self.in_metadata_body {
            self.metadata_tail();
        } else {
            self.element_tail();
        }
    }

    /// Read the rest of an element whose body, if it has one, is the body
    /// of a metadata usage.
    fn metadata_tail(&mut self) {
        self.opens_metadata_body = true;
        self.element_tail();
        self.opens_metadata_body = false;
    }

    /// A comma continues a type-reference list only when what follows looks
    /// like another plain reference — `in x : X, out y : Y` must leave the
    /// comma to the parameter list.
    ///
    /// A value may follow the last of them: `attribute <H> henry :
    /// PermeanceUnit, InductanceUnit = Wb/A` types the attribute by two
    /// units and then says what it is. Read as a declaration the comma
    /// belonged to, `henry` was typed by the first alone.
    fn continues_ref_list(&self) -> bool {
        // Outside of a parameter list nothing else stands after a comma: `part both :>> horn, whistle : T;`
        // redefines two (`Redefinitions = Redefines ( ',' OwnedRedefinition )*`) and is typed.
        self.at(COMMA)
            && (self.nth_is_name(1) || self.nth(1) == TILDE)
            // only the symbols: `subsets step, usage subsets M::items`
            // continues the list and then opens another clause, which a
            // keyword here would have read as a declaration of `usage`
            && (!self.in_list
                || !matches!(
                    self.nth(2),
                    COLON | COLON_GT | COLON_GT_GT | COLON_COLON_GT | COLON_EQ | DEFAULT_KW
                ))
    }

    /// `: T, U` / `typed by T` / `defined by T`
    fn typing_part(&mut self) {
        self.start_node(TYPING);
        if self.eat(TYPED_KW) || self.eat(DEFINED_KW) {
            self.expect(BY_KW);
        } else {
            self.bump(); // `:`
        }
        self.type_ref();
        while self.continues_ref_list() {
            self.bump();
            self.type_ref();
        }
        self.finish_node();
    }

    /// `(:> | specializes | subsets | crosses | :>> | redefines | ::> | references) T, U`
    fn relationship_part(&mut self, kind: SyntaxKind) {
        self.start_node(kind);
        self.bump();
        self.type_ref();
        // `References = REFERENCES OwnedReferenceSubsetting` names one
        // feature and no list: in `connect (a ::> w.a, b references w.b)`
        // the comma ends the connector end, and taken as a second target
        // it swallowed the next end's name
        while kind != REFERENCES && self.continues_ref_list() {
            self.bump();
            self.type_ref();
        }
        self.finish_node();
    }

    /// `of Fuel` / `of fuelCommand : FuelCommand` -- what a flow, a
    /// succession flow or a message carries.
    ///
    /// The payload may be written either way: `PayloadFeature =
    /// Identification PayloadFeatureSpecializationPart ValuePart? | ...
    /// ownedRelationship += OwnedFeatureTyping ...`, so a bare name after
    /// `of` is the payload's *type* unless what follows declares it.
    ///
    /// KerML writes `binding ab of a = b` with the same keyword, where
    /// what follows `of` is a connector end; the `=` after it is what
    /// tells the two apart, so the node is only wrapped once that is known.
    fn payload_part(&mut self) {
        let cp = self.checkpoint();
        self.bump(); // `of`
                     // `of CallGiveItems[1]` is the shorthand with a multiplicity on
                     // it, not a payload named `CallGiveItems`: a declaration must say
                     // what the payload specializes -- or, in a flow, give it a value,
                     // which is `PayloadFeature = Identification ValuePart`.
                     // `of p [2] : T` counts the payload before what it specializes
                     // (`MultiplicityPart FeatureSpecialization+`)
        let declared = self.nth(self.behind_a_count(1)).specializes_a_feature()
            || (self.carries_payload && matches!(self.nth(1), EQ | COLON_EQ | DEFAULT_KW));
        if declared {
            self.opt_name();
            loop {
                match self.current() {
                    COLON | TYPED_KW | DEFINED_KW => self.typing_part(),
                    COLON_GT | SPECIALIZES_KW | SUBSETS_KW | CROSSES_KW | FAT_ARROW => {
                        self.relationship_part(SUBSETTING)
                    }
                    COLON_GT_GT | REDEFINES_KW => self.relationship_part(REDEFINITION),
                    COLON_COLON_GT | REFERENCES_KW => self.relationship_part(REFERENCES),
                    L_BRACKET => self.multiplicity(),
                    EQ | COLON_EQ | DEFAULT_KW => self.value_part(),
                    ORDERED_KW | NONUNIQUE_KW => self.bump(),
                    _ => break,
                }
            }
        } else if self.at(L_BRACKET) {
            // `of [2] T`, and in KerML `of [2]`: `OwnedMultiplicity
            // OwnedFeatureTyping`
            self.multiplicity();
            if self.at_name() || self.at(DOLLAR) {
                self.start_node(TYPING);
                self.type_ref();
                self.finish_node();
            }
        } else {
            let typing = self.checkpoint();
            self.type_ref();
            if self.at(EQ) && !self.carries_payload {
                return; // a KerML connector end, not a payload
            }
            self.start_node_at(typing, TYPING);
            self.finish_node();
            // `flow f of CallGiveItems[1]` -- the multiplicity counts the
            // payload, not the flow
            if self.at(L_BRACKET) {
                self.multiplicity();
            }
        }
        self.start_node_at(cp, PAYLOAD);
        self.finish_node();
    }

    /// KerML: `chains a.b`, `disjoint from T`, `inverse of f`, `featured by T`,
    /// `unions T`, `conjugates T` and its spelling `~ T`, ...
    fn kerml_relation_part(&mut self) {
        self.start_node(RELATION);
        let lead = self.current();
        self.bump();
        match lead {
            DISJOINT_KW => {
                self.eat(FROM_KW);
            }
            INVERSE_KW => {
                self.eat(OF_KW);
            }
            FEATURED_KW => {
                self.eat(BY_KW);
            }
            // `~ ~ A` says nothing `A` does not: the type it conjugates
            // is named once
            CONJUGATES_KW | CONJUGATE_KW | TILDE if self.at(TILDE) => {
                self.error_and_bump("this is written twice");
            }
            _ => {}
        }
        self.type_ref();
        while self.continues_ref_list() {
            self.bump();
            self.type_ref();
        }
        self.finish_node();
    }

    /// `[ ... ]` — the contents are kept as loose tokens without
    /// further structure.
    fn multiplicity(&mut self) {
        self.start_node(MULTIPLICITY);
        self.bump();
        // `[n * 2]` and `[1..count]` bound by expressions, whose names
        // are references like any other: read as tokens, a name in a
        // bound was never looked up, and one that names nothing passed
        // as a bound nobody could read. `0..*` is one range expression,
        // and `*` alone is the literal it is anywhere else.
        if self.at_expr_start() {
            self.expr_bp(0);
        } else if self.at(R_BRACKET) {
            // `MultiplicityRange = '[' ( MultiplicityExpressionMember '..'
            // )? MultiplicityExpressionMember ']'`
            self.error("expected a bound: a multiplicity is one bound or one range");
        }
        if !matches!(
            self.current(),
            R_BRACKET | SEMICOLON | L_BRACE | R_BRACE | EOF
        ) {
            // `[2 2]`, `[ [*]`: a multiplicity is one bound or one range
            self.error("expected `]`: a multiplicity is one bound or one range");
            while !matches!(
                self.current(),
                R_BRACKET | SEMICOLON | L_BRACE | R_BRACE | EOF
            ) {
                self.bump();
            }
        }
        self.expect(R_BRACKET);
        self.finish_node();
    }

    /// `= expr` / `:= expr` / `default (= | :=)? expr`
    fn value_part(&mut self) {
        self.start_node(VALUE);
        if self.eat(DEFAULT_KW) {
            let _ = self.eat(EQ) || self.eat(COLON_EQ);
        } else {
            self.bump(); // `=` or `:=`
        }
        if self.at_expr_start() || self.at(L_BRACE) {
            self.expression();
        } else if !self.at(L_BRACKET) {
            // KerML's `binding [1] a = [1] b` gives the other end its
            // multiplicity first
            self.error("expected the value it is given");
        }
        self.finish_node();
    }

    /// `( param, param )` where each param is a lightweight usage.
    fn param_list(&mut self) {
        self.start_node(PARAM_LIST);
        self.bump();
        while !matches!(self.current(), R_PAREN | EOF) {
            if self.at(COMMA) {
                self.error_and_bump("expected a parameter before the `,`");
                continue;
            }
            self.param();
            if !self.eat(COMMA) {
                break;
            }
        }
        self.expect(R_PAREN);
        self.finish_node();
    }

    /// `( end, end, ... )`: what an n-ary connector connects.
    ///
    /// Read as a parameter list, with one difference: an end names a
    /// feature it references, and declares a name of its own only with
    /// `references` -- `ConnectorEnd = OwnedCrossMultiplicityMember? (
    /// NAME REFERENCES )? OwnedReferenceSubsetting`. Read as a parameter,
    /// `connector c (a, b, cc);` declared three features beside its ends.
    fn connector_ends(&mut self) {
        self.connector_ends = true;
        self.param_list();
        self.connector_ends = false;
        self.ends_with_an_end();
    }

    /// An error at a place already read past, said in the order of the text
    /// and not of a place that is refused already.
    fn error_at(&mut self, range: &std::ops::Range<usize>, message: impl Into<String>) {
        let said = Diagnostic::new(range, message);
        if self.gave_up || self.errors.iter().any(|it| it.range == said.range) {
            return;
        }
        let at = self
            .errors
            .iter()
            .rposition(|it| it.range.start() <= said.range.start())
            .map_or(0, |last| last + 1);
        self.errors.insert(at, said);
    }

    /// Whether the list of ends just read ends with one: `connect (p, );`
    /// lists nothing after its `,`, where a sequence may be written so.
    /// `NaryConnectorPart = '(' ConnectorEndMember ',' ConnectorEndMember
    /// ( ',' ConnectorEndMember )* ')'`.
    fn ends_with_an_end(&mut self) {
        let mut read = self.tokens[..self.pos]
            .iter()
            .rev()
            .filter(|t| !t.kind.is_trivia());
        if let (Some(R_PAREN), Some(comma)) = (read.next().map(|t| t.kind), read.next()) {
            if comma.kind == COMMA {
                let at = comma.range.clone();
                self.error_at(&at, "what `,` introduces is missing");
            }
        }
    }

    fn param(&mut self) {
        let outer = std::mem::replace(&mut self.in_list, true);
        self.param_in_list();
        self.in_list = outer;
    }

    fn param_in_list(&mut self) {
        self.start_node(USAGE);
        while self.current().is_modifier_kw() {
            self.bump();
        }
        if self.current().is_def_kind_kw() {
            self.def_kind_keywords();
        }
        if self.at(L_BRACKET) {
            // `[1] myCart` — multiplicity before the parameter name
            self.multiplicity();
        }
        // `connect ([1] w.a, [1] w.b)`: a connector end may write the
        // feature it references as a chain, and a chain is never the name
        // of a declaration -- `ConnectorEnd = OwnedCrossMultiplicityMember?
        // ( NAME REFERENCES )? OwnedReferenceSubsetting`
        let referenced = matches!(self.nth(1), DOT | COLON_COLON)
            || (self.connector_ends && !matches!(self.nth(1), COLON_COLON_GT | REFERENCES_KW));
        if self.at_name() && referenced {
            self.start_node(REFERENCES);
            self.type_ref();
            self.finish_node();
            self.finish_node();
            return;
        }
        self.opt_short_name();
        self.opt_name();
        loop {
            match self.current() {
                COLON | TYPED_KW | DEFINED_KW => self.typing_part(),
                COLON_GT | SPECIALIZES_KW | SUBSETS_KW => self.relationship_part(SUBSETTING),
                COLON_GT_GT | REDEFINES_KW => self.relationship_part(REDEFINITION),
                COLON_COLON_GT | REFERENCES_KW => self.relationship_part(REFERENCES),
                L_BRACKET => self.multiplicity(),
                EQ | COLON_EQ | DEFAULT_KW => self.value_part(),
                ORDERED_KW | NONUNIQUE_KW => self.bump(),
                _ => break,
            }
        }
        self.finish_node();
    }

    // --- names -------------------------------------------------------------

    fn opt_name(&mut self) {
        if self.at_name() {
            self.start_node(NAME);
            self.bump();
            self.finish_node();
        }
    }

    /// A reserved word written where a definition's name belongs.
    ///
    /// Both notations reserve their keywords, and a name that collides
    /// with one is written in single quotes: `part def 'frame';`. Bare,
    /// the keyword would fall through to [`Self::element_tail`], which
    /// sweeps up loose keywords -- so the definition would come out with
    /// no name at all, and nothing would be said, because nothing asked
    /// for one.
    ///
    /// Only after `def` (or a KerML classifier keyword), where a name is
    /// the one thing that belongs. A usage's name is not so certain:
    /// `return part : Engine;` is a return parameter that is a part, and
    /// `succession first [0..1] a then b;` opens the succession's own
    /// clause -- in both the keyword is doing its own job in the very
    /// position a name would take, and the official corpus writes both.
    ///
    /// The word is taken as the name it was written as, so the rest of
    /// the declaration still reads as one, and the message says how to
    /// spell it.
    fn keyword_as_name(&mut self) {
        let word = &self.text[self.current_range()];
        let message = format!("`{word}` is reserved; write `'{word}'` to use it as a name");
        self.error(message);
        self.start_node(NAME);
        self.bump();
        self.finish_node();
    }

    /// A name is only consumed when the following token confirms this is a
    /// declaration (used for `return x;` vs `return x * 2;`).
    /// The name of a metadata usage, which only a `:`, a `typed by` or a
    /// `defined by` after it makes one. Without one the name is the
    /// metadata definition the usage is typed by, and the typing that
    /// says so is built around it here -- `metadata Classified { ... }`
    /// reads as `metadata : Classified { ... }`, and so does `metadata
    /// $::P::Classified { ... }`, whose `$::` no name can begin.
    ///
    /// `defined by` is SysML's `DEFINED_BY = ':' | 'defined' 'by'`, the
    /// spelling of the `:` everywhere else a usage is typed; read as
    /// typings, `metadata m defined by M;` had two and no name.
    fn opt_typing_name(&mut self) {
        if self.at(DOLLAR) && self.nth(1) == COLON_COLON {
            self.start_node(TYPING);
            self.type_ref();
            self.finish_node();
            return;
        }
        if !self.at_name() {
            return;
        }
        if matches!(self.nth(1), COLON | TYPED_KW)
            || (self.nth(1) == DEFINED_KW && self.nth(2) == BY_KW)
        {
            self.opt_name();
            return;
        }
        // `MetadataUsageDeclaration = ( Identification ( ':' | 'typed' 'by'
        // ) )? ...` writes `typed by` here though SysML reserves no
        // `typed`, so it comes as a name
        if self.nth_is_word(1, "typed") && self.nth(2) == BY_KW {
            self.opt_name();
            self.start_node(TYPING);
            self.bump(); // `typed`
            self.bump(); // `by`
            self.type_ref();
            self.finish_node();
            return;
        }
        self.start_node(TYPING);
        self.type_ref();
        self.finish_node();
    }

    /// Whether the word `n` ahead is one a usage may begin with: of its
    /// kind, before its kind, or its prefix metadata.
    fn nth_begins_a_declaration(&self, n: usize) -> bool {
        let word = self.nth(n);
        word.is_def_kind_kw()
            || word.is_modifier_kw()
            || matches!(
                word,
                HASH | PERFORM_KW | EXHIBIT_KW | INCLUDE_KW | EVENT_KW | ASSERT_KW | SATISFY_KW
            )
    }

    fn opt_decl_name(&mut self) {
        if self.at_name()
            && matches!(
                self.nth(1),
                COLON
                    | COLON_GT
                    | COLON_GT_GT
                    | COLON_COLON_GT
                    | L_BRACKET
                    | L_PAREN
                    | EQ
                    | COLON_EQ
                    | SEMICOLON
                    | L_BRACE
                    | DEFAULT_KW
                    | ORDERED_KW
                    | NONUNIQUE_KW
                    | OF_KW
                    | FROM_KW
                    | TO_KW
                    | VIA_KW
                    | SPECIALIZES_KW
                    | SUBSETS_KW
                    | REDEFINES_KW
                    | REFERENCES_KW
                    | CROSSES_KW | FAT_ARROW
                    | TYPED_KW
                    | DEFINED_KW
                    // the KerML relations, which follow a declared name
                    // exactly as `chains` does -- leaving one out reads
                    // the name as a reference and the declaration loses
                    // its name entirely
                    | CHAINS_KW
                    | UNIONS_KW
                    | INTERSECTS_KW
                    | DIFFERENCES_KW
                    | DISJOINT_KW
                    | INVERSE_KW
                    | FEATURED_KW
                    | CONJUGATES_KW
                    | CONJUGATE_KW
                    // `ConjugationPart = ( 'conjugates' | '~' ) ...`:
                    // `feature g ~ B::f;` conjugates the same way, and
                    // read as an expression it declared no `g` at all
                    | TILDE
                    // `connection k connect a to b;` -- the same trap: a
                    // named connector whose name is read as a reference
                    // is a connector nothing can name
                    | CONNECT_KW
                    | BIND_KW
                    | ALLOCATE_KW
                    // `succession s first a then b;` and `transition t
                    // first a then b;` declare themselves before `first`
                    | FIRST_KW
                    // `action aa accept S;`, `state s parallel { ... }`,
                    // `action stop terminate;`, `action a assign x := 1;`:
                    // an action node or a state written with its own name
                    // in front of what it does. Read as a reference, the
                    // action had no name at all.
                    | ACCEPT_KW
                    | SEND_KW
                    | TERMINATE_KW
                    | ASSIGN_KW
                    | PARALLEL_KW
                    // `then action aLoop while i > 0 { ... }`: a loop
                    // node, and an `if`, named before what it asks
                    | WHILE_KW
                    | LOOP_KW
                    | FOR_KW
                    | IF_KW
            )
            // `accept s do action D then S2;` declares the effect `D` of
            // the transition, which goes on to its target; anywhere
            // else `succession a then b` makes `a` where the flow starts
            || self.at_name() && self.declaring_effect && self.nth(1) == THEN_KW
        {
            self.opt_name();
        }
    }

    /// `<shortName>`
    fn opt_short_name(&mut self) {
        if self.at(LT) {
            self.start_node(SHORT_NAME);
            self.bump();
            // `'<' NAME '>'`: one name, as `< <'3'>` is not
            if self.at_name() {
                self.bump();
            } else {
                self.error(format!("expected a short name, found {:?}", self.current()));
            }
            if !matches!(self.current(), GT | SEMICOLON | L_BRACE | R_BRACE | EOF) {
                self.error("expected `>`: a short name is one name");
                while !matches!(self.current(), GT | SEMICOLON | L_BRACE | R_BRACE | EOF) {
                    self.bump();
                }
            }
            self.expect(GT);
            self.finish_node();
        }
    }

    /// A (possibly conjugated `~`) reference to a type or feature chain.
    fn type_ref(&mut self) {
        self.start_node(TYPE_REF);
        self.eat(TILDE);
        if self.at_name() || self.at(DOLLAR) {
            self.qualified_name_chain();
        } else {
            self.error(format!("expected a name, found {:?}", self.current()));
        }
        self.finish_node();
    }

    /// `A::B::C`, optionally ending in `::*` / `::**` (imports).
    ///
    /// `QualifiedName = ('$' '::')? (NAME '::')* NAME`: a leading `$` is the
    /// global root, and an import may start there like anything else.
    fn qualified_name(&mut self, allow_wildcards: bool) {
        self.start_node(QUALIFIED_NAME);
        if self.at_name()
            || self.at(DOLLAR)
            || (allow_wildcards && matches!(self.current(), STAR | STAR_STAR))
        {
            self.bump();
        } else {
            self.error(format!("expected a name, found {:?}", self.current()));
        }
        while self.at(COLON_COLON) {
            self.bump();
            match self.current() {
                IDENT | UNRESTRICTED_NAME => self.bump(),
                STAR | STAR_STAR if allow_wildcards => self.bump(),
                _ => {
                    self.error(format!(
                        "expected a name after `::`, found {:?}",
                        self.current()
                    ));
                    break;
                }
            }
        }
        self.finish_node();
    }

    /// `A::B.c.d` — qualified name that may continue as a feature chain
    /// (`$::A::B` roots at the global namespace).
    fn qualified_name_chain(&mut self) {
        self.start_node(QUALIFIED_NAME);
        if self.at_name() || self.at(DOLLAR) {
            self.bump();
        } else {
            self.error(format!("expected a name, found {:?}", self.current()));
        }
        while matches!(self.current(), COLON_COLON | DOT) && self.nth_is_name(1) {
            self.bump();
            self.bump();
        }
        self.finish_node();
    }

    // --- expressions (Pratt) ----------------------------------------------

    fn expression(&mut self) {
        self.expr_bp(0);
    }

    fn expr_bp(&mut self, min_bp: u8) {
        let outer = self.depth;
        if self.deepen() {
            self.expr_bp_inner(min_bp);
        }
        self.depth = outer;
    }

    fn expr_bp_inner(&mut self, min_bp: u8) {
        let cp = self.checkpoint();
        match self.current() {
            NOT_KW | MINUS | PLUS | TILDE | ALL_KW => {
                let all = self.at(ALL_KW);
                self.start_node(UNARY_EXPR);
                self.bump();
                // `ExtentExpression = 'all' TypeResultMember`: a type
                if all && !self.at_name() {
                    self.error(format!(
                        "expected the type `all` gives the extent of, found {:?}",
                        self.current()
                    ));
                }
                self.expr_bp(13);
                self.finish_node();
            }
            AT | AT_AT => {
                self.start_node(UNARY_EXPR);
                self.bump();
                if self.at_name() {
                    self.qualified_name_chain();
                } else {
                    self.error("expected the type it tests for");
                }
                self.finish_node();
            }
            // `(as Safety)` — classification with elided subject
            AS_KW | ISTYPE_KW | HASTYPE_KW | META_KW => {
                self.start_node(UNARY_EXPR);
                self.bump();
                self.type_ref();
                self.finish_node();
            }
            // `new Translation(args)` — constructor expression
            NEW_KW => {
                self.start_node(UNARY_EXPR);
                self.bump();
                if self.at_name() {
                    self.qualified_name_chain();
                } else {
                    self.error("expected a type name after `new`");
                }
                self.finish_node();
            }
            IF_KW => {
                // `if c ? t else f` (a lone `if c` is left open for
                // transition guards: `accept x if c then s`)
                let guard = std::mem::take(&mut self.guard);
                self.start_node(COND_EXPR);
                self.bump();
                self.expr_bp(0);
                if self.eat(QUESTION) {
                    self.expr_bp(0);
                    if self.eat(ELSE_KW) {
                        self.expr_bp(0);
                    } else {
                        self.error("expected `else`: a conditional expression gives both values");
                    }
                } else if !guard {
                    self.error("expected `?`: a conditional expression says what it gives");
                }
                self.finish_node();
            }
            DECIMAL | REAL | STRING | TRUE_KW | FALSE_KW | NULL_KW | STAR => {
                self.start_node(LITERAL);
                self.bump();
                self.finish_node();
            }
            // `$` is the global root, so `$::A::b` is a reference like any
            // other and reads its `::` segments the same way
            IDENT | UNRESTRICTED_NAME | DOLLAR => {
                self.start_node(NAME_REF);
                self.bump();
                while self.at(COLON_COLON) && self.nth_is_name(1) {
                    self.bump();
                    self.bump();
                }
                self.finish_node();
            }
            L_PAREN => {
                let (outer, listed) = (self.depth, self.listed);
                self.start_node(PAREN_EXPR);
                self.bump();
                if !self.at(R_PAREN) {
                    self.expr_bp(0);
                    while self.eat(COMMA) {
                        if self.at(R_PAREN) || !self.deepen_for_a_value() {
                            break;
                        }
                        self.expr_bp(0);
                    }
                    self.end_of_list(outer, listed);
                }
                self.expect(R_PAREN);
                self.finish_node();
            }
            // `{ true }` — an expression body (e.g. parameter defaults)
            L_BRACE => self.body_expr(),
            _ => {
                self.error(format!(
                    "expected an expression, found {:?}",
                    self.current()
                ));
                return;
            }
        }
        // Each postfix and each binary operator wraps everything read so
        // far in a new node, so `a.a.a...` and `1 + 1 + 1 ...` grow the tree
        // one level per operator without ever recursing. Dropping such a
        // tree is what overflows, so the loop spends the budget too.
        while self.deepen() {
            match self.current() {
                DOT | DOT_QUESTION if self.nth_is_name(1) => {
                    self.start_node_at(cp, PATH_EXPR);
                    self.bump();
                    self.bump();
                    self.finish_node();
                    continue;
                }
                // `MetadataAccessExpression = ElementReferenceMember
                // '.' 'metadata'` — what a metadata access is written
                // as, and `metadata` is a keyword rather than a name
                DOT if self.nth(1) == METADATA_KW => {
                    self.start_node_at(cp, METADATA_ACCESS_EXPR);
                    self.bump();
                    self.bump();
                    self.finish_node();
                    continue;
                }
                // `list.?{in p; cond}` — filtering with a body expression
                DOT | DOT_QUESTION if self.nth(1) == L_BRACE => {
                    self.start_node_at(cp, PATH_EXPR);
                    self.bump();
                    self.body_expr();
                    self.finish_node();
                    continue;
                }
                ARROW => {
                    self.start_node_at(cp, ARROW_EXPR);
                    self.bump();
                    // `InstantiatedTypeReference : Type = [QualifiedName]`
                    // (KerML 8.2.5.8.2): `xs->ControlFunctions::reduce '+'`
                    if self.at_name() {
                        self.bump();
                        while self.at(COLON_COLON) && self.nth_is_name(1) {
                            self.bump();
                            self.bump();
                        }
                        // `a->p.f(b)`: `InstantiatedTypeMember = ... |
                        // OwnedFeatureChainMember`. What it takes stands
                        // behind the whole path
                        let mut path = 0;
                        while self.nth(path) == DOT && self.nth_is_name(path + 1) {
                            path += 2;
                        }
                        if matches!(self.nth(path), L_PAREN | L_BRACE) || self.nth_is_name(path) {
                            for _ in 0..path {
                                self.bump();
                            }
                        }
                    } else {
                        self.error("expected a function name after `->`");
                    }
                    match self.current() {
                        L_PAREN => self.arg_list(false),
                        L_BRACE => self.body_expr(),
                        // `xs->reduce max` and `xs->reduce '+'` hand over the
                        // function they name: `FunctionReferenceExpression =
                        // FunctionReferenceMember`, a reference like any
                        // other. Left outside the expression, `max` was
                        // looked up by nothing.
                        IDENT | UNRESTRICTED_NAME => {
                            self.start_node(NAME_REF);
                            self.bump();
                            while self.at(COLON_COLON) && self.nth_is_name(1) {
                                self.bump();
                                self.bump();
                            }
                            self.finish_node();
                            // `xs->size size()`: one of the three, not two
                            if matches!(self.current(), L_PAREN | L_BRACE) {
                                self.error("`->` takes its arguments, a body or a function, and only one of them");
                            }
                        }
                        _ => {}
                    }
                    self.finish_node();
                    continue;
                }
                L_PAREN => {
                    self.start_node_at(cp, CALL_EXPR);
                    self.arg_list(false);
                    self.finish_node();
                    continue;
                }
                L_BRACKET if !self.plain_target => {
                    self.start_node_at(cp, INDEX_EXPR);
                    self.bump();
                    if !self.at(R_BRACKET) {
                        let (outer, listed) = (self.depth, self.listed);
                        self.expr_bp(0);
                        while self.eat(COMMA) && self.deepen_for_a_value() {
                            self.expr_bp(0);
                        }
                        self.end_of_list(outer, listed);
                    }
                    self.expect(R_BRACKET);
                    self.finish_node();
                    continue;
                }
                HASH if self.nth(1) == L_PAREN => {
                    self.start_node_at(cp, INDEX_EXPR);
                    self.bump();
                    self.arg_list(true);
                    self.finish_node();
                    continue;
                }
                _ => {}
            }
            let Some((lbp, type_rhs)) = binary_bp(self.current()) else {
                break;
            };
            if lbp < min_bp {
                break;
            }
            self.start_node_at(cp, BINARY_EXPR);
            self.bump();
            if type_rhs {
                if self.at_name() || self.at(TILDE) {
                    self.type_ref();
                } else if matches!(
                    self.current(),
                    ISTYPE_KW | HASTYPE_KW | AS_KW | META_KW | AT | AT_AT
                ) {
                    self.error_and_bump("this is written twice");
                    self.expr_bp(13);
                } else {
                    self.expr_bp(13);
                }
            } else {
                // `a * * (b)`: `*` stands for a bound only in a range
                if self.at(STAR) && lbp >= 10 {
                    self.error("expected an operand, found `*`");
                }
                self.expr_bp(lbp + 1);
            }
            self.finish_node();
        }
    }

    /// `( expr, name = expr, ... )`, whose arguments stand beside each
    /// other; or the indices of `a#(1, 2)`, which are a sequence.
    fn arg_list(&mut self, sequence: bool) {
        let (outer, listed) = (self.depth, self.listed);
        self.start_node(ARG_LIST);
        self.bump();
        while !matches!(self.current(), R_PAREN | EOF) {
            if self.at_name() && self.nth(1) == EQ {
                self.start_node(NAME_REF);
                self.bump();
                self.finish_node();
                self.bump();
                self.expr_bp(0);
            } else if self.eat(REDEFINES_KW) {
                self.opt_name();
                if self.eat(EQ) {
                    self.expr_bp(0);
                }
            // `f({ a < b })`: a `BodyExpression` is a value like any other
            } else if self.at_expr_start() || self.at(L_BRACE) {
                self.expr_bp(0);
            } else {
                self.error_and_bump("expected an argument");
            }
            if !self.eat(COMMA) || sequence && !self.deepen_for_a_value() {
                break;
            }
            if self.at(R_PAREN) && !sequence {
                // `PositionalArgumentList = ArgumentMember ( ','
                // ArgumentMember )*`
                self.error("expected an argument after the `,`");
            }
        }
        self.end_of_list(outer, listed);
        self.expect(R_PAREN);
        self.finish_node();
    }

    /// `{ ... }` used as an expression body (after `->collect` etc.)
    fn body_expr(&mut self) {
        self.start_node(BODY_EXPR);
        self.bump();
        while !matches!(self.current(), R_BRACE | EOF) {
            self.member();
        }
        self.expect(R_BRACE);
        self.finish_node();
    }
}

/// Left binding power of a binary operator; `true` marks operators whose
/// right operand is a type reference (`istype`, `as`, ...).
fn binary_bp(kind: SyntaxKind) -> Option<(u8, bool)> {
    let bp = match kind {
        QUESTION_QUESTION => (1, false),
        IMPLIES_KW => (2, false),
        OR_KW | PIPE => (3, false),
        XOR_KW => (4, false),
        AND_KW | AMP => (5, false),
        EQ_EQ | NOT_EQ | EQ_EQ_EQ | NOT_EQ_EQ => (6, false),
        // `ClassificationTestOperator = 'istype' | 'hastype' | '@'` and
        // `MetaClassificationTestOperator = '@@'`: left out, `xs @ T` read
        // as `xs` with a stray annotation after it, and `T` went unread
        ISTYPE_KW | HASTYPE_KW | AS_KW | META_KW | AT | AT_AT => (7, true),
        LT | GT | LT_EQ | GT_EQ => (8, false),
        DOT_DOT => (9, false),
        PLUS | MINUS => (10, false),
        STAR | SLASH | PERCENT => (11, false),
        STAR_STAR | CARET => (12, false),
        _ => return None,
    };
    Some(bp)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_ok(text: &str) -> Parse {
        let parse = parse(text);
        assert_eq!(parse.errors(), &[], "unexpected errors for:\n{text}");
        assert_eq!(parse.syntax().text().to_string(), text, "lossless violated");
        parse
    }

    /// A declaration left without its `;` is an error where the next one
    /// begins, and the next one is a declaration of its own. It is not
    /// read as owned by the one before it with no error at all, which
    /// would let `fmt --write` join the two lines into one.
    #[test]
    fn a_declaration_without_its_semicolon_is_an_error() {
        for text in [
            "part def A\npart a : A;\n",
            "package P\npart x;\n",
            "part x\npart y;\n",
            "attribute a = 1\nattribute b = 2;\n",
            "part def A :> B\npart c;\n",
            "part def A\nabstract part c;\n",
            "part def A\nprivate part c;\n",
            "part def A\nref part c;\n",
            "port def A\nport p;\n",
            "enum def E\nenum a;\n",
            "part def A part;\n",
            "part part part;\n",
            "part def A abstract ref in out;\n",
        ] {
            let parse = parse(text);
            let said: Vec<&str> = parse
                .errors()
                .iter()
                .map(|it| it.message.as_str())
                .collect();
            let unended = said
                .iter()
                .any(|it| it.contains("the declaration before it is not ended"));
            assert!(unended, "{text:?}: {said:?}");
            assert_eq!(parse.syntax().text().to_string(), text, "lossless violated");
        }
        // the next declaration is a sibling, not a member
        let parse = parse("part def A\npart a : A;\n");
        let top: Vec<SyntaxKind> = parse.syntax().children().map(|it| it.kind()).collect();
        assert_eq!(top, [DEFINITION, USAGE]);
        let parse = parse_dialect("classifier A\nfeature a : A;\n", crate::Dialect::KerML);
        assert!(!parse.errors().is_empty());

        // and every place the language does declare part-way through a
        // statement still does
        for text in [
            "action a { then action b; }",
            "action a { first start; then action b; then done; }",
            "action a { then event occurrence e; }",
            "action a { then private action w { } }",
            "state def S { entry action e; do action d; exit action x; }",
            "state def S { state s1; accept T do action D then s1; }",
            // `feature` is a kind keyword of KerML alone: SysML names
            // the kind of an owned cross feature's end with its own
            "connection def C { end x [1] part y : T; end [0..1] item z : T; }",
            "action a { in event occurrence e; }",
            "action a { variation perform action p { variant action q; } }",
            "calc def C { return part :>> r : T; return attribute v : T; }",
            "part def V { variation part p : T { variant part a; } }",
            "part x : A : B, C;",
            "item x defined by A defined by B subsets f redefines g;",
            "part x : A :> f : B [2] ordered : C = 1;",
            "action a { loop action b { } until c; }",
            "action a { for i in xs { } }",
            "action a { for n : T in (1, 2) { } }",
            "action a { then for t in 1..3 { action f; } }",
            "action a { action aFor for u : T in 1..3 { action g; } }",
        ] {
            check_ok(text);
        }
    }

    /// What a declaration says once is an error said twice, and two
    /// operands with nothing between them say nothing a model can mean.
    #[test]
    fn a_declaration_says_each_thing_once_and_joins_what_it_lists() {
        for (text, wanted) in [
            ("private private part x;", "one visibility"),
            ("abstract abstract part def A;", "already said"),
            ("in out part x;", "one direction"),
            ("part x ordered ordered;", "written twice"),
            ("part x ordered [1] ordered;", "already said"),
            ("part x = 1 = 2;", "already given a value"),
            ("part x = ;", "expected the value"),
            ("part x [1] [2];", "a multiplicity is already given"),
            ("part x y z;", "unexpected `y`"),
            ("part def A B;", "unexpected `B`"),
            ("part x : A B;", "unexpected `B`"),
            ("part x = 1 2;", "unexpected `2`"),
            ("part x \"s\";", "unexpected `\"s\"`"),
            ("part def A private;", "stands before the member"),
            ("attribute x = if c ? 1;", "expected `else`"),
            ("if c ? 1;", "expected `else`"),
            ("action a { accept S via via p; }", "written twice"),
            ("part def A :> B, , C;", "written twice"),
            ("attribute attribute x;", "already said"),
        ] {
            let parse = parse(text);
            let said: Vec<&str> = parse
                .errors()
                .iter()
                .map(|it| it.message.as_str())
                .collect();
            assert!(
                said.iter().any(|it| it.contains(wanted)),
                "{text:?}: {said:?}"
            );
            assert_eq!(parse.syntax().text().to_string(), text, "lossless violated");
        }
        // and what the language does write twice, or back to back, still reads
        for text in [
            "part x : A, B :> c, d ordered nonunique [1] = 1;",
            "action a { accept S if ready then b; }",
            "action a { first x if g then b; }",
            "connection c connect [1] a to [1] b;",
            "attribute x = if c ? 1 else 2;",
            "action a { action b : B (x, y); }",
            "action a { then private action w { } }",
        ] {
            check_ok(text);
        }
        for text in [
            "feature x1 subsets g typed by A subsets f typed by B;",
            "binding [1] a.b = [1] c;",
            "assoc A { end x [1] feature y : T; }",
            "classifier F unions A unions B;",
            "feature f redefines a redefines b;",
        ] {
            let parse = parse_dialect(text, crate::Dialect::KerML);
            assert!(parse.ok(), "{text:?}: {:?}", parse.errors());
        }
    }

    /// What a declaration names, imports, references or relates is one
    /// thing, and what follows it is joined to it by a word -- wherever
    /// the statement starts, not only after a kind keyword.
    #[test]
    fn what_a_member_names_is_one_thing_and_says_where_it_ends() {
        for (text, wanted) in [
            ("part x :: A;", "a declared name is one name"),
            ("part 123;", "expected the name it declares"),
            ("part def 123;", "expected the name it declares"),
            ("package P P { }", "unexpected `P`"),
            ("private import SI::mm mm;", "unexpected `mm`"),
            ("private import Views::* *;", "unexpected `*`"),
            ("alias T for A::B B;", "unexpected `B`"),
            ("part x { @M M { } }", "unexpected `M`"),
            ("part x { @ { } }", "expected the metadata definition"),
            ("metadata def M M :> N;", "unexpected `M`"),
            ("part x { metadata M M; }", "unexpected `M`"),
            ("part x { perform perform a; }", "written twice"),
            ("part x { event event a.b; }", "written twice"),
            ("part x { perform a.b b; }", "unexpected `b`"),
            ("part x { variant v v; }", "unexpected `v`"),
            ("part x { message message m; }", "already said"),
            ("flow f of F F from a to b;", "unexpected `F`"),
            ("action a { join j j; }", "unexpected `j`"),
            ("action a { first s then merge m m; }", "unexpected `m`"),
            ("action a { accept s S S; }", "unexpected `S`"),
            ("action a { if f f.g then b; }", "unexpected `f`"),
            ("action a { then if if c < 1 { } }", "expected `?`"),
            ("speed speed : V;", "expected `;`"),
            ("constraint c { a.b b.c < 1 }", "expected `;`"),
            ("constraint c { if a ? b else c c }", "expected `;`"),
            ("calc c { xs->forAll forAll { } }", "only one of them"),
            ("calc c { xs->size size() }", "only one of them"),
            (
                "part wheel[2 2];",
                "a multiplicity is one bound or one range",
            ),
            (
                "part c : C[ [*];",
                "a multiplicity is one bound or one range",
            ),
            ("part def < <'3'> T;", "expected a short name"),
            ("part def <a b> T;", "a short name is one name"),
            ("attribute x = a meta meta T;", "written twice"),
            ("attribute x = (a as as T);", "written twice"),
            ("attribute x = all all T;", "expected the type `all`"),
            ("attribute x = a * * (b);", "expected an operand"),
            ("filter @ @Safety;", "expected the type it tests for"),
            ("action a (x : X, , y : Y);", "expected a parameter"),
            ("connection c connect a ::> b.c c to d;", "unexpected `c`"),
            ("connection c connect a a ::> b.c to d;", "nothing joins it"),
            ("part x { ref #M n #N z; }", "unexpected token HASH"),
        ] {
            let parse = parse(text);
            let said: Vec<&str> = parse
                .errors()
                .iter()
                .map(|it| it.message.as_str())
                .collect();
            assert!(
                said.iter().any(|it| it.contains(wanted)),
                "{text:?}: {said:?}"
            );
            assert_eq!(parse.syntax().text().to_string(), text, "lossless violated");
        }
        for (text, wanted) in [
            ("classifier C unions A A, B;", "unexpected `A`"),
            ("classifier D disjoint from C C;", "unexpected `C`"),
            ("feature f chains a.b b;", "unexpected `b`"),
            ("feature g ~ ~ B::f;", "written twice"),
            ("type C4 conjugates ~ C1;", "written twice"),
            ("disjoint disjoint a from b;", "written twice"),
            ("inverse inverse g of f;", "written twice"),
            ("feature x featured by T T;", "unexpected `T`"),
            ("comment about a a /* c */", "expected COMMENT_BODY"),
        ] {
            let parse = parse_dialect(text, crate::Dialect::KerML);
            let said: Vec<&str> = parse
                .errors()
                .iter()
                .map(|it| it.message.as_str())
                .collect();
            assert!(
                said.iter().any(|it| it.contains(wanted)),
                "{text:?}: {said:?}"
            );
        }
        // and what the language does write in those places still reads
        for text in [
            "package P { }",
            "private import Views::*;",
            "part def <'1.1'> T;",
            "part x { @M { a = 1; } metadata m : M; metadata M about x; }",
            "part x { perform a.b; event a.b[1]; variant v; }",
            "flow of F from a.b to c.d;",
            "flow f of F[1] from a to b;",
            "succession a then b;",
            "action a { join j; first s then merge m; accept S; accept s : S via p; }",
            "action a { accept S if ready then b; if c then d; }",
            "constraint c { a.b < 1 }",
            "constraint c { a; b }",
            "constraint c { if a ? b else c }",
            "calc c { xs->forAll { in x; x > 0 } and xs->reduce max }",
            "part wheel[2..*] ordered;",
            "attribute x = (a as T) meta T;",
            "attribute x = - - 1 * 2;",
            "attribute x = not not a;",
            "attribute x = all T;",
            "attribute x = [*];",
            "filter @Safety;",
            "action a (x : X, y : Y);",
            "connection c connect a ::> b.c to [1] d ::> e;",
            "part x { end #cause cause ::> a; }",
        ] {
            let parse = parse(text);
            assert!(parse.ok(), "{text:?}: {:?}", parse.errors());
        }
        for text in [
            "classifier C unions A, B;",
            "classifier D disjoint from C;",
            "feature f chains a.b = 1;",
            "feature g ~ B::f;",
            "type C4 conjugates C1;",
            "disjoint a from b;",
            "feature x featured by T;",
        ] {
            let parse = parse_dialect(text, crate::Dialect::KerML);
            assert!(parse.ok(), "{text:?}: {:?}", parse.errors());
        }
    }

    /// Every name written where the grammar declares one comes out as a
    /// `NAME`, and every name it refers to as a reference, wherever the
    /// statement goes on to.
    #[test]
    fn a_name_is_declared_where_the_grammar_declares_one() {
        let declared = |text: &str| -> Vec<String> {
            let parse = check_ok(text);
            parse
                .syntax()
                .descendants()
                .filter(|it| it.kind() == NAME)
                .map(|it| it.text().to_string())
                .collect()
        };
        for (text, names) in [
            ("accept s : S;", &["s"][..]),
            ("accept sig after 10;", &["sig"]),
            ("accept S;", &[]),
            ("merge m;", &["m"]),
            ("then fork <f> F { }", &["F"]),
            ("for i in xs { }", &["i"]),
            ("for n : T in xs { }", &["n"]),
            ("then timeslice bob { }", &["bob"]),
            ("then snapshot s[1];", &["s"]),
            ("then message m of T;", &["m"]),
            ("action aa accept S;", &["aa"]),
            ("action s2 send x via p;", &["s2"]),
            ("action stop terminate;", &["stop"]),
            ("action a1 assign x := 1;", &["a1"]),
            ("state s parallel { }", &["s"]),
            ("then action aLoop while c { }", &["aLoop"]),
            ("action l loop { }", &["l"]),
            ("action f for i in xs { }", &["f", "i"]),
            ("action i if c { }", &["i"]),
            ("end [*] ref cause : T;", &["cause"]),
            ("end [1] in ordered part bead : T;", &["bead"]),
            ("end [1] x : T;", &["x"]),
            ("accept s : S do action D then S2;", &["s", "D"]),
            ("succession a then b;", &[]),
            ("then event o.e[1];", &[]),
            ("then perform p;", &[]),
            ("accept S do perform p then s2;", &[]),
        ] {
            assert_eq!(declared(text), names, "{text}");
        }
        // `do action D then S2;` -- the transition goes on to `S2`, which
        // the action it declares on the way does not take for its own
        let parse = check_ok("accept s : S do action D then S2;");
        let statement = parse.syntax().first_child().expect("one statement");
        let target = statement
            .children()
            .filter(|it| it.kind() == NAME_REF)
            .map(|it| it.text().to_string())
            .collect::<Vec<_>>();
        assert_eq!(target, ["S2"]);
        // `then event o.e[1];` is the event the flow runs into, which
        // adapts `o.e` once
        let parse = check_ok("then event o.e[1];");
        let event = parse
            .syntax()
            .descendants()
            .find(|it| it.kind() == USAGE)
            .expect("the event is declared");
        assert!(event.children().any(|it| it.kind() == MULTIPLICITY));
    }

    #[test]
    fn minimal_definition() {
        let parse = check_ok("part def Vehicle;");
        let tree = format!("{:#?}", parse.syntax());
        let expected = r#"SOURCE_FILE@0..17
  DEFINITION@0..17
    PART_KW@0..4 "part"
    WHITESPACE@4..5 " "
    DEF_KW@5..8 "def"
    WHITESPACE@8..9 " "
    NAME@9..16
      IDENT@9..16 "Vehicle"
    BODY@16..17
      SEMICOLON@16..17 ";"
"#;
        assert_eq!(tree, expected);
    }

    #[test]
    fn package_with_members() {
        check_ok(
            "package VehicleModel {\n    import ScalarValues::*;\n    part def Vehicle {\n        attribute mass : Real = 1200.0;\n        part wheels : Wheel[4];\n    }\n}\n",
        );
    }

    #[test]
    fn specialization_and_redefinition() {
        check_ok("abstract part def PowerSource;");
        check_ok("part def Engine :> PowerSource, Producer { port fuelIn : FuelPort; }");
        check_ok("part e :>> engine { attribute :>> mass = 90.0; }");
        check_ok("part def Engine specializes PowerSource;");
        check_ok("ref part best subsets vehicles;");
    }

    #[test]
    fn docs_comments_aliases() {
        check_ok("package P { doc /* documented */ alias V for Q::Vehicle; }");
        check_ok("comment about Vehicle, Engine /* both of them */");
        check_ok("package P { // note\n //* block note */ part def X; }");
        check_ok("package P { /* bare comment */ }");
    }

    #[test]
    fn imports() {
        check_ok("import A;");
        check_ok("import A::B::C;");
        check_ok("import all Q::*;");
        check_ok("import Q::**;");
        check_ok("private import Q::'quoted name';");
        check_ok("import Q::* [@Safety];");
    }

    /// `QualifiedName = ('$' '::')? (NAME '::')* NAME`: the global root is
    /// a qualified name's first segment wherever a qualified name may go.
    #[test]
    fn the_global_root_starts_a_name_in_every_position() {
        check_ok("import $::Objects::*;");
        check_ok("import all $::A::B;");
        check_ok("alias O for $::Objects::Object;");
        check_ok_kerml("class E :> $::Objects::Object;");
        check_ok("attribute a = $::A::b;");
        check_ok("attribute b = $::A::b + 1;");
        // and it is a reference, not a literal
        let parse = check_ok("attribute a = $::A::b;");
        assert!(format!("{:#?}", parse.syntax()).contains("NAME_REF"));
    }

    /// A statement that reads its own name as a reference is a statement
    /// nothing can name -- and a reference to something that is not there.
    #[test]
    fn a_succession_and_a_transition_declare_their_names() {
        for text in [
            "succession s first a then b;",
            "transition t first a then b;",
            "transition <t1> t first a then b;",
        ] {
            let parse = check_ok(text);
            let tree = format!("{:#?}", parse.syntax());
            assert!(
                tree.contains("NAME@"),
                "{text} has no declared name:\n{tree}"
            );
        }
        // a nameless one still reads `a` as where it starts
        let tree = format!("{:#?}", check_ok("succession first a then b;").syntax());
        assert!(!tree.contains("NAME@"), "{tree}");
    }

    /// Every error-recovery arm keeps the full text and reports something.
    #[test]
    fn error_paths_recover() {
        for text in [
            "standard;",                 // `standard` without `package`
            "part x",                    // missing body at EOF
            "part x % ;",                // junk token in a declaration
            "part x : ;",                // missing type name
            "import *;",                 // wildcard head
            "import A::%;",              // junk after `::`
            "alias a for ;",             // missing alias target
            "attribute a = new ;",       // `new` without type
            "attribute b = (1, 2, );",   // trailing comma sequence
            "attribute c = x-> ;",       // arrow without function name
            "attribute d = a[1, 2];",    // multi-index
            "attribute e = x istype 5;", // classification with non-name
            "attribute f = f(%%);",      // broken argument
            "attribute g = f(redefines x = 1);",
            "attribute h = f(y = 2);",
            "calc sum(in x);", // usage with parameter list
            "action def A (part p : P, q :> r, s :>> t, u ::> v, w[2], k = 1 ordered);",
            "doc",                     // missing comment body
            "part p { @ }",            // annotation without name
            "#;",                      // stray hash
            "part x =",                // value at EOF
            "part y [1",               // unterminated multiplicity
            "part def <s",             // unterminated short name
            "perform action f(in x);", // adapter with parameter list
            "import ;",                // import without a target
            "attribute i = a[];",      // empty index
        ] {
            let parse = parse(text);
            assert_eq!(parse.syntax().text().to_string(), text, "lossless: {text}");
        }
    }

    /// Nesting past the limit must not take the process down: the recursion
    /// would overflow the stack while parsing, and where the tree is built by
    /// a loop instead it would overflow again when rowan dropped it.
    #[test]
    fn nesting_past_the_limit_is_reported_once_and_left_flat() {
        for text in [
            format!("part def A {{{}", "part b {".repeat(20_000)),
            format!("attribute x = {};", "(".repeat(50_000)),
            format!("attribute x = a{};", ".a".repeat(20_000)),
            format!("attribute x = 1{};", " + 1".repeat(20_000)),
            format!("attribute x = f{};", "(1)".repeat(20_000)),
        ] {
            let parse = parse(&text);
            assert_eq!(parse.syntax().text().to_string(), text, "lossless");
            let deep: Vec<_> = parse
                .errors()
                .iter()
                .filter(|e| e.message.contains("nested more than"))
                .collect();
            assert_eq!(deep.len(), 1, "for {}...", &text[..20]);
            // and nothing is said after it
            assert_eq!(parse.errors().last(), deep.first().copied());
            // the tree is shallow enough to walk -- and to drop
            let deepest = parse
                .syntax()
                .descendants()
                .map(|node| node.ancestors().count())
                .max()
                .unwrap();
            assert!(deepest <= MAX_DEPTH + 8, "{deepest} levels");
        }
    }

    /// `part a0 part a1 part a2 ... ;` must not nest each declaration in
    /// the one before it until the depth limit gives up. Each is a
    /// declaration of its own that is missing its `;`, so nothing nests.
    #[test]
    fn declarations_run_together_are_siblings_not_a_nest() {
        let text = (0..20_000).fold(String::new(), |text, n| text + &format!("part a{n} ")) + ";";
        let parse = parse(&text);
        assert_eq!(parse.syntax().text().to_string(), text, "lossless");
        assert!(parse
            .errors()
            .iter()
            .all(|e| !e.message.contains("nested more than")));
        assert_eq!(
            parse
                .errors()
                .iter()
                .filter(|e| e.message.contains("not ended"))
                .count(),
            19_999
        );
        assert_eq!(parse.syntax().children().count(), 20_000);
    }

    /// A definition named after a reserved word must not lose its name,
    /// as `element_tail` sweeping the keyword up would, silently, because
    /// nothing asked for a name. The word is kept -- as the name it
    /// was written as, so an editor can still find and rename it -- and
    /// the message says how to spell it.
    #[test]
    fn a_reserved_word_where_a_definition_is_named() {
        for (text, word) in [
            ("part def frame;", "frame"),
            ("part def action;", "action"),
            // a word the modifier loop would otherwise have taken
            ("part def end;", "end"),
        ] {
            let parse = parse(text);
            assert_eq!(parse.syntax().text().to_string(), text, "lossless: {text}");
            let said: Vec<&str> = parse.errors().iter().map(|e| e.message.as_str()).collect();
            assert_eq!(
                said,
                [format!(
                    "`{word}` is reserved; write `'{word}'` to use it as a name"
                )],
                "for {text}"
            );
            // kept, so the name is still there to resolve and to rename
            let tree = format!("{:#?}", parse.syntax());
            assert!(tree.contains("NAME@"), "no name node for {text}:\n{tree}");
        }
    }

    /// And the same words where they are doing their own job in the very
    /// position a name would take: `part` here is the parameter's kind,
    /// and `first` opens the succession's own clause. Both are written
    /// in the official corpus, which is why the check above is only
    /// where a definition is named and not wherever a name may stand.
    #[test]
    fn a_keyword_in_a_name_s_place_that_is_not_a_name() {
        check_ok("calc def C { in part : Engine; return part : Engine; }");
        check_ok("action def A { succession first [0..1] a then [1] b; }");
        // and a name that only needed quoting is taken as written
        check_ok("part def 'frame';");
    }

    /// A word that joins something -- the ends of a connector, what a flow carries, a trigger -- after a declaration
    /// of a kind whose production has no such part is an error at that word, for every such kind and every such word:
    /// what stood behind it was in the tree and in no model. After a kind that has the part it is read.
    #[test]
    fn nothing_is_joined_to_a_declaration_of_a_kind_that_only_declares() {
        let kinds = [
            "",
            "ref ",
            "attribute ",
            "enum ",
            "occurrence ",
            "part ",
            "item ",
            "port ",
            "calc ",
            "constraint ",
            "requirement ",
            "concern ",
            "case ",
            "analysis ",
            "verification ",
            "use case ",
            "view ",
            "viewpoint ",
            "rendering ",
            "snapshot ",
            "timeslice ",
            "individual ",
            "state ",
            "connection ",
            "interface ",
            "allocation ",
            "flow ",
            "message ",
            "in ref part ",
            "abstract part ",
            "event occurrence ",
            "exhibit state ",
        ];
        let joined = [
            ("connect", "a.x to b.y"),
            ("connect", "(a, b)"),
            ("bind", "a = b"),
            ("allocate", "a to b"),
            ("from", "a to b"),
            ("to", "b"),
            ("of", "T"),
            ("via", "p"),
            ("first", "a then b"),
            ("then", "b"),
            ("at", "t"),
            ("after", "t"),
            ("when", "c"),
            ("until", "c"),
            ("while", "c"),
            ("if", "c"),
            ("do", "b"),
            ("by", "b"),
            ("accept", "e"),
            ("send", "e"),
            ("assign", "a := b"),
            ("parallel", ""),
        ];
        let has = |kind: &str, word: &str| match kind.trim() {
            "connection" | "interface" => matches!(word, "connect" | "to"),
            "allocation" => matches!(word, "allocate" | "to"),
            "flow" | "message" => matches!(word, "of" | "from" | "to"),
            "state" | "exhibit state" => word == "parallel",
            _ => false,
        };
        for kind in kinds {
            for (word, rest) in joined {
                for count in ["", " [1]"] {
                    let before = format!("part def P {{ {kind}x : T{count} ");
                    let text = format!("{before}{word} {rest}; }}");
                    let parse = parse(&text);
                    assert_eq!(parse.syntax().text().to_string(), text, "lossless: {text}");
                    let said: Vec<_> = parse
                        .errors()
                        .iter()
                        .map(|e| (usize::from(e.range.start()), usize::from(e.range.end())))
                        .collect();
                    if has(kind, word) {
                        assert!(said.is_empty(), "{text}: {:?}", parse.errors());
                    } else {
                        assert_eq!(said, [(before.len(), before.len() + word.len())], "{text}");
                    }
                }
            }
        }
    }

    /// Every name of a list belongs to it, whatever stands after the last: a typing, a specialization or a value. Only
    /// in a parameter list does a comma end the entry.
    #[test]
    fn a_list_of_names_goes_on_to_its_last() {
        let signs = [
            (":", TYPING),
            (":>", SUBSETTING),
            (":>>", REDEFINITION),
            ("redefines", REDEFINITION),
        ];
        for (sign, node) in signs {
            for after in [
                "",
                " : T",
                " :> s",
                " :>> r",
                " = 3",
                " := 3",
                " default 3",
                " [2]",
                " { }",
            ] {
                if sign == ":" && after == " : T" {
                    continue;
                }
                for count in 1..5 {
                    let names: Vec<String> = (0..count).map(|n| format!("n{n}")).collect();
                    let end = if after == " { }" { "" } else { ";" };
                    let text = format!("part both {sign} {}{after}{end}", names.join(", "));
                    let parse = parse(&text);
                    assert!(parse.errors().is_empty(), "{text}: {:?}", parse.errors());
                    let list = parse
                        .syntax()
                        .descendants()
                        .find(|n| n.kind() == node)
                        .unwrap();
                    let held = list.children().filter(|n| n.kind() == TYPE_REF).count();
                    assert_eq!(held, count, "{text}");
                }
            }
        }
        let parse = parse("action def A(in x : X, y : Y, z :>> a, b);");
        assert!(parse.errors().is_empty(), "{:?}", parse.errors());
        let entries = parse
            .syntax()
            .descendants()
            .filter(|n| n.kind() == USAGE)
            .count();
        assert_eq!(entries, 3);
    }

    /// A usage named after a reserved word, which the tail took as one
    /// more keyword of the declaration: the usage came out with no name,
    /// or as another kind of element, and nothing was said. The reference
    /// implementation refuses every one of these ("no viable alternative
    /// at input"); the word goes in quotes.
    #[test]
    fn a_reserved_word_where_a_usage_is_named() {
        for (member, word) in [
            ("ref action join : A;", "join"),
            ("action fork : A;", "fork"),
            ("ref action merge : A;", "merge"),
            ("action decide : A;", "decide"),
            ("action perform : A;", "perform"),
            ("ref action send : A;", "send"),
            ("action terminate : A;", "terminate"),
            ("action loop : A;", "loop"),
            ("attribute to : Integer;", "to"),
            ("attribute accept : Integer;", "accept"),
            ("ref part join : T;", "join"),
            ("ref join : T;", "join"),
            ("exhibit state join : S;", "join"),
            ("perform action join : A;", "join"),
            ("event occurrence join : T;", "join"),
            ("part first : T;", "first"),
            ("attribute when [0..1];", "when"),
            ("attribute until :> base;", "until"),
            ("attribute to = 1;", "to"),
            ("attribute ordered : Integer [1];", "ordered"),
            ("state while;", "while"),
        ] {
            let text = format!("part def P {{ {member} }}");
            let parse = parse(&text);
            assert_eq!(parse.syntax().text().to_string(), text, "lossless: {text}");
            let said: Vec<&str> = parse.errors().iter().map(|e| e.message.as_str()).collect();
            assert_eq!(
                said,
                [format!(
                    "`{word}` is reserved; write `'{word}'` to use it as a name"
                )],
                "for {text}"
            );
            let at = parse.errors()[0].range;
            assert_eq!(&text[at], word, "said at the word, for {text}");
        }
        for (text, word) in [
            ("action def B { in to : T; }", "to"),
            ("calc def C { return join : T; }", "join"),
        ] {
            let said: Vec<String> = parse(text)
                .errors()
                .iter()
                .map(|e| e.message.clone())
                .collect();
            assert_eq!(
                said,
                [format!(
                    "`{word}` is reserved; write `'{word}'` to use it as a name"
                )],
                "for {text}"
            );
        }
        // in quotes each is the name
        check_ok("part def P { ref action 'join' : A; attribute 'to' : Integer; }");
    }

    /// Every other declaration the grammar gives an `Identification`, drawn
    /// with every word SysML reserves in the place of its name: the word is
    /// said to be reserved, at the word, and in quotes it is the name. What
    /// each declaration leaves out are the words the language itself writes
    /// there, for which the bare text is another declaration.
    #[test]
    fn a_reserved_word_where_any_declaration_is_named() {
        const ORDER: &[&str] = &["ordered", "nonunique"];
        const PREFIX: &[&str] = &["ordered", "nonunique", "all", "def"];
        for (before, after, own) in [
            (
                "state def S { state a; state b; transition ",
                " first a then b; }",
                &[][..],
            ),
            (
                "state def S { state a; state b; transition ",
                " first a accept E then b; }",
                &[],
            ),
            (
                "state def S { state a; state b; transition first a accept ",
                " : E then b; }",
                &[],
            ),
            (
                "state def S { state a; state b; transition t first a accept ",
                " : E then b; }",
                &[],
            ),
            (
                "state def S { entry accept ",
                " : E; then a; state a; }",
                &[],
            ),
            ("action def A { accept ", " : E; }", &[]),
            ("action def A { action a accept ", " : E; }", &[]),
            ("action def A { action ", " accept e : E; }", &[]),
            ("action def A { action ", " send new E() to b; }", &[]),
            ("action def A { action ", " terminate a; }", &[]),
            ("action def A { action ", " if a > 3 { } }", &[]),
            ("action def A { action ", " while a > 3 { } }", &[]),
            ("action def A { for ", " in a { } }", &[]),
            ("action def A { for ", " : T in a { } }", &[]),
            ("action def A { then merge ", "; }", ORDER),
            ("action def A { then join ", "; }", ORDER),
            (
                "action def A { succession ",
                " first a then b; }",
                &["flow", "all"],
            ),
            ("part def P { state ", " parallel { } }", ORDER),
            ("part def P { attribute <a> ", " : T; }", ORDER),
            (
                "part def P { part ",
                " { doc /* a */ } }",
                &["ordered", "nonunique", "def"],
            ),
            (
                "part def P { part ",
                " ordered; }",
                &["ordered", "nonunique", "def"],
            ),
            ("part def P { connection ", " connect a to b; }", PREFIX),
            ("part def P { connection ", " : C connect a to b; }", PREFIX),
            ("part def P { interface ", " : C connect a to b; }", PREFIX),
            ("part def P { allocation ", " allocate a to b; }", PREFIX),
            ("part def P { flow ", " of T from a.b to c.d; }", PREFIX),
            ("part def P { message ", " of T from a to b; }", PREFIX),
            ("part def P { #M attribute ", " : T; }", PREFIX),
            (
                "part def P { #M state ",
                "; }",
                &["ordered", "nonunique", "def", "parallel"],
            ),
            ("enum def E { ", "; }", &["enum", "ordered", "nonunique"]),
            ("package ", " { }", &[]),
            ("library package ", " { }", &[]),
            ("dependency ", " from a to b;", &[]),
            ("part def ", ";", &[]),
            ("abstract item def ", " :> A { }", &[]),
        ] {
            for (word, _, reserved) in crate::KEYWORDS {
                // `new` begins an expression the grammar reserves no word for.
                if matches!(reserved, crate::Reserved::KerML | crate::Reserved::Neither)
                    || *word == "new"
                    || own.contains(word)
                {
                    continue;
                }
                let text = format!("{before}{word}{after}");
                let parse = parse(&text);
                assert_eq!(parse.syntax().text().to_string(), text, "lossless: {text}");
                assert!(!parse.errors().is_empty(), "nothing is said of {text}");
                let quoted = format!("{before}'{word}'{after}");
                check_ok(&quoted);
            }
            check_ok(&format!("{before}plain{after}"));
        }
        // The words of the language in those places stay what they are.
        check_ok("part def P { in part : T; ref item : T; end port : T; timeslice item : T; }");
        check_ok("part def P { ref part ordered; part nonunique ordered : T; in derived : T; }");
        check_ok("action def A { then merge; then fork; #M join : T; do action { } }");
    }

    /// The same words where the language writes them straight after the
    /// keywords of a usage with no name: as the node an action declares,
    /// a state's parallel regions, how a feature is ordered, its default,
    /// what a succession or a result says first. The reference
    /// implementation accepts each of these.
    #[test]
    fn a_keyword_after_a_usage_s_keywords_that_is_its_own() {
        check_ok("action def B { action accept : Sig; }");
        check_ok("action def B { action terminate; }");
        check_ok("action def B { action loop { } }");
        check_ok("action def B { first start; then merge; }");
        check_ok("action def B { then join; }");
        check_ok("state def S { state parallel { } }");
        check_ok("part def P { attribute ordered : Integer; }");
        check_ok("part def P { attribute default = 3; }");
        check_ok("calc def C { return part : Engine; return attribute : Real; }");
        check_ok("action def B { succession first [0..1] a then [1] b; }");
        // KerML's sufficiency marker on a feature without a name
        let kerml = parse_dialect("feature a; feature all = a;", crate::Dialect::KerML);
        assert!(kerml.ok(), "{:?}", kerml.errors());
    }

    #[test]
    fn error_recovery_keeps_text_and_reports() {
        let text = "part def { \n junk %% tokens \n part def Ok;";
        let parse = parse(text);
        assert!(!parse.errors().is_empty());
        assert_eq!(parse.syntax().text().to_string(), text);
    }

    #[test]
    fn directions_on_usages() {
        check_ok("port def P { in item x : X; out item y : Y; inout ref part z; }");
    }

    #[test]
    fn expressions() {
        check_ok("attribute a = 1 + 2 * 3;");
        check_ok("attribute b = (x >= 0) and not (y < z);");
        check_ok("attribute c = if x > 0 ? x else -x;");
        check_ok("attribute d = vals->select {in v; v > 0}->size();");
        check_ok("attribute e = 10 [SI::kg];");
        check_ok("attribute f = seq#(1);");
        check_ok("attribute g = a.b.c ** 2;");
        check_ok("attribute h = x istype Vehicle;");
        check_ok("constraint c { mass <= maxMass }");
    }

    #[test]
    fn calc_and_constraint_defs() {
        check_ok("calc def Force { in mass : Real; in acc : Real; mass * acc }");
        check_ok("calc def Sum(a : Real, b : Real) : Real { a + b }");
        check_ok("constraint def MaxMass { actual <= allowed }");
        check_ok(
            "requirement def R { subject v : Vehicle; require constraint { v.mass < 100.0 } }",
        );
    }

    #[test]
    fn states_and_actions() {
        check_ok("state def S { entry; then idle; state idle; transition first idle accept sig then busy; state busy; }");
        check_ok("action def A (in x : X, out y : Y) { first start; then s1; action s1; send x to y via p; }");
        check_ok("part p { perform action a { assign x := x + 1; } exhibit state s parallel { } }");
    }

    /// What a message carries is the same thing whether or not a modifier
    /// came first; only the route through the parser differed.
    #[test]
    fn a_message_carries_a_payload_however_it_is_written() {
        let from_the_keyword = |text: &str| {
            let tree = format!("{:#?}", check_ok(text).syntax());
            let kinds: Vec<String> = tree
                .lines()
                .map(|line| line.trim().split('@').next().unwrap().to_string())
                .collect();
            let at = kinds.iter().position(|kind| kind == "MESSAGE_KW").unwrap();
            kinds[at..].to_vec()
        };
        assert_eq!(
            from_the_keyword("message m of x = v from a to b;"),
            from_the_keyword("abstract message m of x = v from a to b;")
        );
        check_ok("message messages : M;");
    }

    #[test]
    fn connections_and_flows() {
        check_ok("part p { connect w.hub to axle; bind a = b; flow of Fuel from tank.fuelOut to eng.fuelIn; }");
        check_ok("part p { message m of Sig from a to b; allocate x to y; }");
        check_ok("interface def I { end p1 : P; end p2 : ~P; }");
    }

    fn check_ok_kerml(text: &str) -> Parse {
        let parse = parse_dialect(text, crate::Dialect::KerML);
        assert_eq!(parse.errors(), &[], "unexpected errors for:\n{text}");
        assert_eq!(parse.syntax().text().to_string(), text, "lossless violated");
        parse
    }

    #[test]
    fn kerml_declarations() {
        check_ok_kerml("classifier Vehicle :> Thing { feature mass : Real; }");
        check_ok_kerml("datatype Real :> ScalarValue;");
        check_ok_kerml("function Plus { in a : Real; in b : Real; return : Real; }");
        check_ok_kerml("assoc struct Owns { end owner : Person; end owned : Thing; }");
        check_ok_kerml("feature f : T chains a.b;");
        check_ok_kerml("classifier A disjoint from B unions C, D;");
        check_ok_kerml("specialization s subtype A specializes B;");
        // SysML-only keywords are plain names in KerML
        check_ok_kerml("feature frame : Frame { feature entry : E; }");
    }

    #[test]
    fn metadata_and_extensions() {
        check_ok("@Safety;");
        check_ok("metadata def Safety { attribute level : Integer; }");
        check_ok("part p { @Safety { level = 3; } }");
        check_ok("#command action doIt;");
        check_ok("filter @Safety;");
    }

    #[test]
    fn short_names_and_quantities() {
        check_ok("attribute def <kg> Kilogram :> MassUnit;");
        check_ok("attribute <A> ampere : Ampere;");
    }

    #[test]
    fn requirements_and_cases() {
        check_ok("requirement r { subject s : System; assume constraint { s.ok } }");
        check_ok("use case def Drive { objective { doc /* drive */ } actor driver : Person; }");
        check_ok("analysis def Fuel { subject v : Vehicle; return fuelEconomy : Real; }");
        check_ok("verification def V { objective verifyMass { verify massReq; } }");
        check_ok("satisfy requirement massReq by vehicle;");
    }

    /// The loop variable of `action f for i in xs` is that declaration's
    /// own; it once leaked into the first member of the body, which then
    /// read its first operand as following a name.
    #[test]
    fn a_loop_variable_stays_with_its_loop() {
        check_ok("action f for i in xs { first a then b; }");
        check_ok("action f for i in xs { send S() to b; }");
        check_ok("action f for i in xs { assign x := 1; }");
        check_ok("action f for i in xs { bind a = b; }");
        check_ok("action f for i in xs { connect a to b; }");
    }

    /// `else if d { ... }` is an `if` of its own, handed to the first as
    /// its else branch, and not a loose `if d` followed by a second `else`.
    #[test]
    fn an_else_if_is_an_if_of_its_own() {
        let text = "action def A { if c { action x; } else if d { action y; } else { action z; } }";
        check_ok(text);
        let tree = parse(text).syntax();
        let ifs = tree
            .descendants()
            .filter(|node| node.kind() == CONTROL_STMT)
            .collect::<Vec<_>>();
        assert_eq!(ifs.len(), 2);
        assert_eq!(ifs[1].parent().as_ref(), Some(&ifs[0]));
        assert!(!ifs[0].children().any(|it| it.kind() == COND_EXPR));
        // the inner `if` has both of the bodies after its condition
        assert_eq!(ifs[1].children().filter(|it| it.kind() == BODY).count(), 2);
        check_ok("action def A { if c { action x; } else if d { action y; } }");
        check_ok("action def A { if a { } else if b { } else if c { } else { } }");
    }

    /// What may follow the kind keyword of a nameless declaration besides
    /// a name, and how many errors a name that is not one earns.
    #[test]
    fn a_nameless_declaration_may_go_on_without_a_name() {
        check_ok("action a { action if c { } }");
        check_ok_kerml("class C { inv false { y > 0 } }");
        check_ok_kerml("class C { inv true { y > 0 } }");
        check_ok_kerml("type ~ A;");
        check_ok_kerml("feature ~ B::f;");
        let count = |text: &str| parse(text).errors().len();
        // a declaration still being typed has one error, not two
        assert_eq!(count("part x"), 1);
        assert_eq!(count("part x y;"), 1);
        assert_eq!(count("attribute x 1;"), 1);
        // and what is no name is still said to be none
        assert_eq!(count("part 123;"), 1);
        assert_eq!(count("part x :: A;"), 1);
        assert!(parse("part x :: A;").errors()[0]
            .message
            .contains("expected the name it declares"));
    }

    /// Forms the grammar writes that were refused as errors.
    #[test]
    fn what_the_grammar_writes_is_read() {
        // `ActionBodyParameter = ( 'action' UsageDeclaration? )? '{' ... '}'`
        // straight after what an `if` or a `while` asks
        let branches = check_ok("action def A { if c action t { } else action e { } action z; }");
        let statement = branches
            .syntax()
            .descendants()
            .find(|it| it.kind() == CONTROL_STMT)
            .unwrap();
        // both bodies are the `if`'s, and what follows is beside it
        assert_eq!(
            statement
                .children()
                .map(|it| it.kind())
                .filter(|&it| it == USAGE)
                .count(),
            2
        );
        assert!(!statement.text().to_string().contains('z'));
        check_ok("action def A { if c action { } }");
        let loop_ = check_ok("action def A { while c action b { } until d; action z; }");
        let statements: Vec<String> = loop_
            .syntax()
            .descendants()
            .filter(|it| it.kind() == CONTROL_STMT)
            .map(|it| it.text().to_string())
            .collect();
        // the `until` closes the loop as it does after `loop action b { }`
        assert_eq!(statements, ["while c action b { }", "until d;"]);
        // `EnumeratedValue = 'enum'? Usage`, and `Identification` may open
        // with a short name
        check_ok("enum def Color { <r> red; }");
        check_ok("part def P { <a> b : T; }");
        // a `MultiplicityPart` alone is a `FeatureSpecializationPart`
        check_ok("part def P { x ordered; y nonunique : T; }");
        // `DefinitionDeclaration = Identification? SubclassificationPart?`
        check_ok("part def specializes X;");
        assert_eq!(parse("part def specializes;").errors().len(), 1);
        // `MetadataUsageDeclaration = ( Identification ( ':' | 'typed'
        // 'by' ) )? ...`, though SysML reserves no `typed`
        let metadata = check_ok("part def P { metadata m typed by M; }");
        let usage = metadata
            .syntax()
            .descendants()
            .filter(|it| it.kind() == USAGE)
            .last()
            .unwrap();
        let kinds: Vec<SyntaxKind> = usage.children().map(|it| it.kind()).collect();
        assert_eq!(kinds, [NAME, TYPING, BODY]);
        // `Invariant = ... 'inv' ( 'true' | isNegated ?= 'false' )?
        // FeatureDeclaration? ...`
        check_ok_kerml("class C { inv true x { y } }");
        check_ok_kerml("class C { inv false x { false } }");
        // `Conjugation = ( 'conjugation' Identification )? 'conjugate' ...`
        check_ok_kerml("class A; class B; conjugate A ~ B;");
    }

    /// The last usage in `text`, by the kinds of its children.
    fn last_usage_shape(parse: &Parse) -> Vec<SyntaxKind> {
        let usage = parse
            .syntax()
            .descendants()
            .filter(|it| it.kind() == USAGE)
            .last()
            .unwrap();
        usage.children().map(|it| it.kind()).collect()
    }

    /// `QualifiedName = ( '$' '::' )? ( Name '::' )* Name`, and every
    /// place a metadata definition is named takes a `QualifiedName`. The
    /// tests for one there asked for a name, so `@$::P::code { }` was
    /// turned away, `#$::P::code part y;` read as a stray `#` before an
    /// expression, and `metadata $::P::code { }` left the reference
    /// standing as an expression rather than the usage's type. An
    /// importer would otherwise have to write `metadata code_ : $::P::code`
    /// to get round it, instead of `@$::P::code`.
    #[test]
    fn a_metadata_definition_may_be_named_from_the_global_root() {
        let annotation = check_ok("part x { @$::P::code { } }");
        let reference = annotation
            .syntax()
            .descendants()
            .find(|it| it.kind() == METADATA_ANNOTATION)
            .and_then(|it| it.children().find(|it| it.kind() == QUALIFIED_NAME))
            .map(|it| it.text().to_string());
        assert_eq!(reference.as_deref(), Some("$::P::code"));
        check_ok("part x { @@$::P::code; }");

        let usage = check_ok("part x { metadata $::P::code { } }");
        assert_eq!(last_usage_shape(&usage), [TYPING, BODY]);
        let named = check_ok("part x { metadata c : $::P::code; }");
        assert_eq!(last_usage_shape(&named), [NAME, TYPING, BODY]);

        let prefixed = check_ok("part x { #$::P::code part y; }");
        assert!(prefixed
            .syntax()
            .descendants()
            .any(|it| it.kind() == PREFIX_METADATA && it.text() == "#$::P::code"));
        check_ok("#$::P::code part def D;");
        check_ok_kerml("#$::P::code class C;");
        check_ok_kerml("class C { @$::P::code; }");
        // a `$` that roots nothing is still no metadata definition
        assert!(!parse("part x { @$ { } }").errors().is_empty());
    }

    /// `metadata m defined by M;` names `m`: `DEFINED_BY = ':' | 'defined'
    /// 'by'` is how SysML spells the `:` of a typing, and a metadata usage
    /// is typed like any other. Only `:` and `typed by` were taken to
    /// mark the name, so this read as two typings, by `m` and by `M`, of
    /// a usage with no name at all.
    #[test]
    fn a_metadata_usage_defined_by_its_definition_is_named() {
        for text in [
            "part def P { metadata m defined by M; }",
            "part def P { metadata m typed by M; }",
            "part def P { metadata m : M; }",
        ] {
            assert_eq!(
                last_usage_shape(&check_ok(text)),
                [NAME, TYPING, BODY],
                "{text}"
            );
        }
        // `@` opens the same declaration: `MetadataUsage = ( '@' |
        // 'metadata' ) MetadataUsageDeclaration` with `( Identification (
        // ':' | 'typed' 'by' ) )?` (SysML 8.2.2.27), and its name is one
        for text in [
            "part def P { @m defined by M; }",
            "part def P { @m typed by M; }",
            "part def P { @m : M; }",
        ] {
            let parse = check_ok(text);
            let annotation = parse
                .syntax()
                .descendants()
                .find(|it| it.kind() == METADATA_ANNOTATION)
                .unwrap();
            let kinds: Vec<SyntaxKind> = annotation.children().map(|it| it.kind()).collect();
            assert_eq!(kinds, [NAME, TYPING, BODY], "{text}");
        }
        // and with nothing after it the name is still the definition
        assert_eq!(
            last_usage_shape(&check_ok("part def P { metadata M; }")),
            [TYPING, BODY]
        );
    }

    /// A word that introduces an expression, where a name stands, is told of
    /// as the name it is not, whatever its body holds.
    #[test]
    fn a_word_that_introduces_an_expression_is_no_name() {
        for word in ["after", "at", "until", "via", "when", "while", "assign"] {
            for text in [
                format!("part def A {{ part {word} {{ part q; }} part r; }}"),
                format!("part def A {{ end part {word} {{ }} }}"),
                format!("action def A {{ action {word} {{ }} }}"),
            ] {
                let said = format!("`{word}` is reserved; write `'{word}'` to use it as a name");
                let errors = parse(&text);
                let errors: Vec<_> = errors.errors().iter().map(|e| &e.message).collect();
                assert_eq!(errors, [&said], "for {text}");
            }
        }
    }

    /// What the grammar of the textual notation gives is read, and what it
    /// asks for and is not written is told: neither list is the other's.
    #[test]
    fn a_statement_says_all_the_grammar_asks_of_it() {
        for whole in [
            "action def A { attribute n; while { true } { } }",
            "action def A { attribute n; action while { n > 1 } { } }",
            "action def A { attribute n; while { n > 1 } { } }",
            "action def A { loop { } until { true }; }",
            "action def A { action a if { true } { } }",
            "action def A { if { true } { } else { } }",
            "action def A { accept when { true }; }",
            "action def A { accept after { 5 }; }",
            "action def A { accept at { 5 }; }",
            "action def A { port p; send 1 via { p }; }",
            "action def A { port p; send 1 to { p }; }",
            "action def A { attribute n; assign n := { 1 }; }",
            "action def A { attribute n; for i in { 1 } { } }",
            "action def A { attribute n; for in n { } }",
            "action def A { action a; perform action; perform action { } }",
            "occurrence def A { event occurrence; }",
            "requirement def A { require #goal; assume constraint; frame concern; }",
            "state def A { state s; state t; transition first s do then t; }",
            "state def A { state s; state t; transition first s accept :Sig then t; }",
            "state def A { state s; accept :Sig then s; }",
            "action def A { action a; first a; then a; }",
            "action def A { action a; action b; first a then b; }",
            "action def A { action a; if true then a; else a; }",
            "part def A { attribute x = (1, ); }",
            "part def A { part p; alias for p; }",
            "part def A { satisfy requirement; }",
            "part def A { satisfy requirement r by A; }",
            "part def A { assert constraint { true } }",
            "interface def I { end; end { } }",
            "part def A { part p; part q; #M connect p to q; }",
            "part def A { part p; metadata M about p; }",
            "action def A { attribute n; accept after if true ? 1 else 2; }",
            "action def A { attribute n; action a while n > 1 { } }",
            "action def A { attribute n; for i in { n } { } }",
            "state def A { state s; state t; transition first s if true then t; }",
            "state def A { state s; state t; transition first s accept after 5 if true do then t; }",
            "action def A { attribute n; action a assign n := 1; then assign n := 2; }",
            "action def A { attribute n; action a; action b; if true { } else if false { } else { } }",
            "action def A { attribute n; loop action b { } until n > 1; }",
            "action def A { attribute n; while true action b { } }",
            "action def A { action a; if true then a; }",
            "action def A { action a; succession first a if true then a; }",
            "requirement def A { assume #goal constraint c { } }",
            "variation part def V { variant part v; }",
        ] {
            assert_eq!(parse(whole).errors(), &[], "for {whole}");
        }
        for unfinished in [
            "action def A { attribute n; while { } }",
            "action def A { attribute n; while n; }",
            "action def A { attribute n; if n; }",
            "action def A { if { } }",
            "action def A { if then a; }",
            "action def A { accept when ; }",
            "action def A { accept via p; }",
            "action def A { attribute n; for i in { } }",
            "part def A { part p; part q; connect (p, ); }",
            "part def A { part p; part q; connect (p, q, ); }",
            "part def A { part p; part q :> p, ; }",
            "part def A { part q :> ; }",
            "part def A { part q : ; }",
            "part def A { attribute x = ; }",
            "part def A { attribute x = 1 + ; }",
            "part def A { attribute x [ ] ; }",
            "part def A { part p; part q; connect p to q, ; }",
            "action def A { succession flow from a to ; }",
            "part def A { assert ; }",
            "requirement def A { require ; }",
            "requirement def A { frame ; }",
            "requirement def A { assume { } }",
            "occurrence def A { event ; }",
            "part def A { include ; }",
            "part def A { part p { alias x for p [1]; } }",
            "package A { alias x for p [1] ; part p; }",
            "package A { alias x for ; }",
            "package A { alias x p; part p; }",
            "part def A { satisfy r by ; requirement r; }",
            "part def A { flow of from a to b; }",
            "part def A { binding of = q; }",
            "state def A { state s; transition first s if then s; }",
            "view def V { render ; }",
            "variation part def V { variant ; }",
            "action def A { attribute n; assign n; }",
            "part def A { part p; dependency p; }",
            "part def A { part p; dependency D from p { } }",
            "action def A { attribute n; action a while n; }",
            "action def A { attribute n; for i in n; }",
            "occurrence def A { event #M; }",
            "action def A { accept :Integer via if true; }",
            "part def A { perform ; }",
            "part def A { exhibit ; }",
            "action def A { accept ; }",
            "action def A { first ; }",
            "action def A { loop { } until ; }",
            "state def A { state s; transition first s accept then s; }",
            "part def A { part p; dependency from p to ; }",
            "part def A { part p; part q; dependency p to q, ; }",
            "package Q [1] { }",
            "action def A { action a; first a then ; }",
            "action def A { send 1 via ; }",
            "action def A { send 1 to ; }",
            "part def A { part p; connect p to ; }",
            "part def A { part q; bind = q; }",
            "action def A { attribute n; assign := 1; }",
            "action def A { attribute n; for #M part def P { } }",
        ] {
            assert_ne!(parse(unfinished).errors(), &[], "for {unfinished}");
        }
    }
}
