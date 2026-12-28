//! Working a written name out to the element it names.
//!
//! A name is looked up from where it was written, outward: the members of
//! the enclosing namespace, then what it inherits, then what it imports,
//! then the namespace that owns it, and so on to the root. Visibility
//! narrows what each step may answer with, and a qualified name walks that
//! whole search once per segment.
//!
//! What a lookup *finds* is here; what is then done with it is in `reify`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use sysml_model::{ElementId, ElementKind, Value, Vis};
use sysml_syntax::{SyntaxKind, SyntaxNode, TextRange};

use crate::syntax::*;
use crate::{
    reaches, Access, Reference, ResolveStats, StandsIn, Unresolved, Workspace, MAX_INHERITANCE,
};

/// How far a lookup may reach past a namespace's own members.
///
/// These four travelled as loose arguments through a chain of three
/// methods, two of them adjacent booleans: `lookup_guarded(sup, name,
/// sub_access, true, false, exclude, guard)` said which was which only
/// in the reader's memory, and swapping them typechecks. Carried as one
/// thing and named where each is built, they cannot be.
#[derive(Clone, Copy)]
pub(crate) struct Reach {
    /// Which members the search may see. A private member answers a
    /// name written inside the namespace and not one written outside.
    access: Access,
    /// Whether what the namespace inherits is searched.
    inherited: bool,
    /// A member the answer must not be -- the declaration whose own
    /// clause is being resolved, which would otherwise answer itself.
    exclude: Option<ElementId>,
}

impl Reach {
    /// Everything a name written in a namespace may reach: what the
    /// namespace has, what it inherits and what it imports.
    pub(crate) fn all(access: Access) -> Reach {
        Reach {
            access,
            inherited: true,
            exclude: None,
        }
    }

    /// ... but never this member.
    pub(crate) fn excluding(self, exclude: Option<ElementId>) -> Reach {
        Reach { exclude, ..self }
    }

    /// ... and the inherited members only where `inherited`.
    pub(crate) fn inheriting(self, inherited: bool) -> Reach {
        Reach { inherited, ..self }
    }

    /// ... and seeing only what `access` allows. The walk narrows this
    /// as it climbs: a private member of a supertype answers a name
    /// written in the subtype, and a private member of what that
    /// supertype imports does not.
    pub(crate) fn narrowed_to(self, access: Access) -> Reach {
        Reach { access, ..self }
    }
}

/// What each namespace answered in one lookup, by the way it was searched;
/// `None` as well while it is still being searched.
type Walked = HashMap<(ElementId, Access, bool), Option<ElementId>>;

impl Workspace {
    /// The element a whole name answers to, read from the root.
    ///
    /// Visibility has no part in it: this is the index a tool searches, not a
    /// name a model wrote, and `Vault::Sealed` names the same element whether
    /// or not the file asking could have written it.
    /// [`resolve_from`](Self::resolve_from) is the other question.
    ///
    /// `Namespace::resolveGlobal` is one of the four the metamodel writes as
    /// prose rather than OCL. The last segment names the candidates and the
    /// whole name picks one out. The answers are kept, and so is which
    /// elements declare which name ([`declaring`](Self::declaring)): found by
    /// a scan of every name in the workspace, each new name asked for cost
    /// one, and resolving the standard library asks for some dozens.
    ///
    /// The candidates are gathered rather than searched for: ranking them the
    /// way [`search_names`](Self::search_names) does is work for a person
    /// choosing between near misses, and taking only the best few first
    /// would let enough elements called `x` push `SomePackage::x`
    /// out of its own answer.
    pub fn named_globally(&mut self, qualified: &str) -> Option<ElementId> {
        if let Some(&found) = self.globals.get(qualified) {
            return found;
        }
        // compared name by name, so that `'My Pkg'::x` is asked for the
        // way it is written and `A::'B::C'` is not `A::B::C`
        let wanted = sysml_syntax::split_qualified(qualified);
        let declared = wanted.last().cloned().unwrap_or_default();
        let candidates = self.declaring(&declared);
        let found = candidates.into_iter().find(|&it| {
            let mut segments = Vec::new();
            let mut current = Some(it);
            while let Some(e) = current.filter(|&e| e != self.root) {
                segments.push(self.model.name(e).unwrap_or("?"));
                current = self.model.owner(e);
            }
            segments.reverse();
            segments == wanted
        });
        self.globals.insert(qualified.to_string(), found);
        found
    }
    /// The elements that declare `name`, in the order the model holds
    /// them: what [`named_elements`](Self::named_elements) filtered by the
    /// name gives.
    ///
    /// An index, entered as the model grows. A declared name is written
    /// where the element is built from its text and nowhere afterwards --
    /// resolution makes elements and relates them, and names none -- so
    /// what was entered stands, and only the elements made since the last
    /// question are read.
    pub(crate) fn declaring(&mut self, name: &str) -> Vec<ElementId> {
        let (entered, by_name) = &mut self.declared;
        for id in self.model.ids().skip(*entered) {
            if let Some(declared) = self.model.name(id) {
                by_name.entry(declared.to_string()).or_default().push(id);
            }
        }
        *entered = self.model.len();
        by_name.get(name).cloned().unwrap_or_default()
    }
    /// Resolve a qualified name starting from the scope that contains
    /// `elem`. `elem` itself is excluded from name matches: a feature's own
    /// (effective) name must not shadow the inherited feature it redefines.
    pub fn resolve_from(&mut self, elem: ElementId, segments: &[String]) -> Option<ElementId> {
        self.resolve_written(elem, segments, true, None)
    }
    /// As `resolve_from`, saying whether the declaration the name is
    /// written on may answer with itself.
    pub(crate) fn resolve_written(
        &mut self,
        elem: ElementId,
        segments: &[String],
        may_name_itself: bool,
        expected: Option<ElementKind>,
    ) -> Option<ElementId> {
        if segments.is_empty() {
            return None;
        }
        if self.depth == 0 {
            self.passed_over = None;
            self.beside = None;
            self.past_itself = None;
        }
        self.depth += 1;
        // Kept for the whole walk and put back afterwards: an import
        // resolving its own path is a reference of its own, written
        // where the import is rather than where the name that woke it
        // was.
        let outer = std::mem::replace(&mut self.origin, elem);
        let in_value = std::mem::take(&mut self.in_value);
        let exclude = (!in_value).then_some(elem);
        let found = self.resolve_segments(elem, segments, exclude).or_else(|| {
            // The declaration is kept out of the first walk so it cannot answer for
            // itself -- but that is about where the walk *ends*, and the name may
            // pass through the declaration on the way: `classifier C specializes
            // C::D { classifier D; }` reaches a member of its own, and the first
            // segment of that path is the name being declared. So the walk is made
            // again with the declaration allowed to answer, and what it landed on
            // decides.
            let hit = self.resolve_segments(elem, segments, None)?;
            if hit != elem {
                return Some(hit);
            }
            // A self-reference (`part p4 :> p4;`) is a legal name where
            // the language allows one. But a feature with no name of its
            // own answers to the name of what it redefines, and that is
            // the very thing being looked up here. Letting it match
            // itself would make the answer its own premise: `attribute
            // :>> nothingHere;` would resolve, and a model naming
            // something that exists nowhere would be reported as sound.
            let names_itself = self.model.name(elem) == segments.last().map(String::as_str);
            (may_name_itself && names_itself).then_some(hit)
        });
        // `in size : size;`: the nearest of the name is the declaration that
        // says it, and no name leads past it (KerML 8.2.3.5.4). What stands
        // further out has a longer one.
        let past = found.filter(|&hit| self.leads_past_itself(elem, segments, hit, in_value));
        let found = found.filter(|_| past.is_none());
        // "The metaclass of the memberElement must conform to the
        // expected metaclass in the context of the name resolution ...
        // if the resulting Element does not have the proper type for
        // its context, then the qualified name has no resolution"
        // (KerML 8.2.3.5.1). `feature aa subsets non;` names nothing
        // when `non` is a classifier, however plainly the name is
        // there: what a feature subsets is a feature.
        let mismatch = found
            .zip(expected)
            .filter(|&(hit, kind)| !self.model.kind(hit).is_a(kind));
        let found =
            found.filter(|&hit| expected.is_none_or(|kind| self.model.kind(hit).is_a(kind)));
        // The published models redefine what stands beside the type (`ref part
        // :>> driver;` in a definition that specializes nothing), which the
        // clause refuses. Where it finds nothing, the name is looked up as any
        // other is, from where it is written, and that is told: one who meant
        // an inherited feature and mistyped has redefined a neighbour.
        let found = match found.is_none() && self.redefines_in(elem).is_some() {
            false => found,
            true => {
                let naming = self.naming_redefined.take();
                let beside = self.resolve_segments(elem, segments, exclude);
                let past =
                    beside.filter(|&hit| self.leads_past_itself(elem, segments, hit, in_value));
                self.naming_redefined = naming;
                let beside = beside.filter(|&hit| {
                    past.is_none() && expected.is_none_or(|kind| self.model.kind(hit).is_a(kind))
                });
                if self.depth == 1 {
                    self.beside = beside;
                }
                beside
            }
        };
        if self.depth == 1 && past.is_some() {
            self.past_itself = past;
        }
        self.depth -= 1;
        // an outermost lookup's, for the miss recorded after it: the
        // lookups made on the way, for imports and the like, are not
        if self.depth == 0 {
            self.wrong_kind = mismatch;
        }
        self.origin = outer;
        if found.is_none() {
            self.misses += 1;
            // A walk that found nothing named nothing. The segments a
            // walk started from inside this one recorded are not this
            // one's, and left behind they are handed to whatever
            // reference is recorded next -- which is how a rename comes
            // to rewrite a token the name never touched.
            self.chain.clear();
        }
        self.forget_provisional();
        found
    }
    /// Where an import's path was written, and what each part of it names. The
    /// wildcard at the end names nothing.
    ///
    /// An import that names nothing is a finding like any other: `import
    /// Vehicles::*;` where the package is spelled `Vehicle` brings in nothing,
    /// and every name the file expected then fails somewhere else -- or, in a
    /// file that only re-exports, goes quietly missing. Saying so at the
    /// import is saying it once, where the typo is.
    pub(crate) fn record_import(
        &mut self,
        import: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let (mut segments, mut at) = node
            .children()
            .find(|c| c.kind() == SyntaxKind::QUALIFIED_NAME)
            .map(|qname| (name_segments(&qname), segment_ranges(&qname)))
            .unwrap_or_default();
        while matches!(segments.last().map(String::as_str), Some("*" | "**")) {
            segments.pop();
            at.pop();
        }
        let (Some(first), Some(last), false) =
            (at.first().copied(), at.last().copied(), segments.is_empty())
        else {
            return;
        };
        let file = self.file_of(import);
        match self.resolve_from(import, &segments) {
            Some(target) => {
                stats.resolved += 1;
                self.record(import, file, last, last, &at, target);
            }
            None => {
                let whole = TextRange::new(first.start(), last.end());
                self.record_miss(file, whole, &segments, stats);
            }
        }
    }
    /// Resolve what an alias names, put it on the membership, and say
    /// where it was written -- renaming the element has to reach the
    /// alias too.
    pub(crate) fn record_alias(
        &mut self,
        alias: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let file = self.file_of(alias);
        // An alias writes exactly one name -- the parser puts one there
        // even where the text does not, empty rather than missing.
        for qname in node
            .children()
            .filter(|c| c.kind() == SyntaxKind::QUALIFIED_NAME)
        {
            let at = segment_ranges(&qname);
            let range = qname.text_range();
            match self.resolve_alias(alias) {
                Some(target) => {
                    stats.resolved += 1;
                    self.try_set(alias, "memberElement", Value::Ref(target));
                    self.record(alias, file, range, last_name_range(&qname), &at, target);
                }
                None => self.record_miss(file, range, &name_segments(&qname), stats),
            }
        }
    }
    /// Whether a word names an argument of a call whose function was not found.
    fn names_an_argument_of_nothing(&self, file: usize, token: &sysml_syntax::SyntaxToken) -> bool {
        let list = token
            .parent()
            .filter(|it| it.kind() == SyntaxKind::NAME_REF)
            .and_then(|it| it.parent())
            .filter(|it| it.kind() == SyntaxKind::ARG_LIST);
        let Some(called) = list.and_then(|it| it.prev_sibling()) else {
            return false;
        };
        let named = token
            .next_sibling_or_token()
            .is_none()
            .then(|| token.parent())
            .flatten()
            .and_then(|it| it.next_sibling_or_token())
            .into_iter()
            .flat_map(|it| std::iter::successors(Some(it), |it| it.next_sibling_or_token()))
            .find(|it| !it.kind().is_trivia())
            .is_some_and(|it| it.kind() == SyntaxKind::EQ);
        named
            && self
                .unresolved
                .iter()
                .any(|it| it.file == file && called.text_range().contains_range(it.range))
    }
    /// Tell of each name of `file` that nothing was made of.
    ///
    /// A name is what an element is called, or it was looked up. One that is
    /// neither stands in a statement the reader took and did not know whole:
    /// `derived perform nope;` passed for years, since the word before
    /// `perform` hid it. It is refused rather than passed over, wherever the
    /// next such statement is.
    pub(crate) fn tell_the_unread(&mut self, file: usize, stats: &mut ResolveStats) {
        let Some(read) = self.files.get(file).filter(|it| it.parse.ok()) else {
            return;
        };
        let syntax = read.parse.syntax();
        let found = self.references.iter().map(|it| (it.file, it.range));
        let missed = self.unresolved.iter().map(|it| (it.file, it.range));
        let mut asked: Vec<TextRange> = found
            .chain(missed)
            .filter(|it| it.0 == file)
            .map(|it| it.1)
            .collect();
        asked.sort_by_key(|it| it.start());
        let mut asked = asked.into_iter().peekable();
        let mut called: HashMap<&str, usize> = HashMap::new();
        for &root in &read.roots {
            for element in std::iter::once(root).chain(self.model.descendants(root)) {
                for says in [
                    "declaredName",
                    "declaredShortName",
                    "memberName",
                    "memberShortName",
                ] {
                    let says = self.model.maybe(element, says).and_then(Value::as_str);
                    if let Some(name) = says {
                        *called.entry(name).or_default() += 1;
                    }
                }
            }
        }
        let mut reached = TextRange::empty(0.into()).end();
        let mut unread = Vec::new();
        for token in syntax
            .descendants_with_tokens()
            .filter_map(|it| it.into_token())
        {
            if !matches!(
                token.kind(),
                SyntaxKind::IDENT | SyntaxKind::UNRESTRICTED_NAME
            ) {
                continue;
            }
            // `Nope(a = 1)`: whose `a` it is, is told of `Nope`
            if self.names_an_argument_of_nothing(file, &token) {
                continue;
            }
            // SysML reserves no `typed`, and `@ typed by M` writes it
            if token
                .parent()
                .is_some_and(|it| it.kind() == SyntaxKind::TYPING)
            {
                continue;
            }
            let at = token.text_range();
            while let Some(range) = asked.next_if(|it| it.start() <= at.start()) {
                reached = reached.max(range.end());
            }
            if at.end() <= reached {
                continue;
            }
            let name = sysml_syntax::unquote(token.text());
            match called.get_mut(name.as_str()) {
                Some(left) if *left > 0 => *left -= 1,
                _ => unread.push((at, token.text().to_string())),
            }
        }
        for (range, name) in unread {
            stats.unresolved += 1;
            self.unresolved.push(Unresolved {
                file,
                range,
                name,
                wrong_kind: None,
                redefined: None,
                past_itself: None,
                unread: true,
            });
        }
    }
    /// Say that a name resolved to nothing, and count it.
    pub(crate) fn record_miss(
        &mut self,
        file: usize,
        range: TextRange,
        segments: &[String],
        stats: &mut ResolveStats,
    ) {
        stats.unresolved += 1;
        let wrong_kind = self.wrong_kind.take();
        let redefined = self.passed_over.take();
        let past_itself = self.past_itself.take();
        // Read from the smallest node holding the name rather than the
        // whole file: rendering the file per miss made a file of many
        // unresolved names cost the square of its length.
        let written = self
            .files
            .get(file)
            .map(|it| it.parse.syntax())
            // what is not in the file has nothing written there to read
            .filter(|root| root.text_range().contains_range(range))
            .and_then(|root| {
                let cover = root.covering_element(range);
                let node = match cover.as_node() {
                    Some(node) => node.clone(),
                    None => cover.parent()?,
                };
                let start = node.text_range().start();
                node.text()
                    .to_string()
                    .get(usize::from(range.start() - start)..usize::from(range.end() - start))
                    .map(str::to_string)
            });
        let name = written
            .and_then(|written| spelled_as_written(segments, &written))
            .unwrap_or_else(|| Self::spell(segments));
        self.unresolved.push(Unresolved {
            file,
            range,
            name,
            wrong_kind,
            redefined,
            past_itself,
            unread: false,
        });
    }
    /// What each name in `operand` was found to be, where all of them were
    /// looked up already. The model says of a name what the lookup says: asked
    /// again from the expression it is in, `num` in `attribute x : LengthValue =
    /// num#(1);` came to the `num` of a `LengthValue`, and to that of the vector
    /// where it was looked up.
    pub(crate) fn said_of(&self, elem: ElementId, operand: &SyntaxNode) -> Option<Vec<ElementId>> {
        let file = self.file_of(elem);
        let names = operand_ranges(operand);
        let found: Option<Vec<ElementId>> = names
            .iter()
            .map(|&range| self.said.get(&(file, range)).copied())
            .collect();
        found.filter(|it| !it.is_empty())
    }
    /// Record a resolved reference, and with it every earlier segment of
    /// the qualified name that got there. `Classes::A` names the package
    /// as well as the class, and an editor renaming the package has to
    /// be told where it was named -- otherwise it rewrites the
    /// declaration and leaves the mentions of it behind.
    pub(crate) fn record(
        &mut self,
        from: ElementId,
        file: usize,
        range: TextRange,
        name_range: TextRange,
        at: &[TextRange],
        target: ElementId,
    ) {
        // the walk that reached `target`, and no other: a lookup that
        // walks no qualified name leaves the last one's steps behind, and
        // paired with these ranges they made `approved` in `(as A::T)
        // .approved` a mention of `A`
        // of the standard's own libraries nobody is told: nobody can write them
        // in another way
        if self.beside.take() == Some(target) && !self.in_standard_library(from) {
            self.beside_the_type.push((file, range, target));
        }
        let walked = std::mem::take(&mut self.chain);
        let walked = match walked.last() == Some(&target) {
            true => walked,
            false => Vec::new(),
        };
        self.references.push(Reference {
            file,
            range,
            name_range,
            target,
            from,
        });
        self.said.insert((file, name_range), target);
        for (&range, &element) in at.iter().zip(walked.iter()) {
            self.said.insert((file, range), element);
        }
        // the last segment is the reference just recorded
        let earlier = walked.len().saturating_sub(1);
        for (&range, &element) in at.iter().zip(walked.iter()).take(earlier) {
            self.references.push(Reference {
                file,
                range,
                name_range: range,
                target: element,
                from,
            });
        }
    }
    /// Whether `found` was reached only by leaving out the declaration the
    /// name is written on, which is nearer.
    fn leads_past_itself(
        &mut self,
        elem: ElementId,
        segments: &[String],
        found: ElementId,
        in_value: bool,
    ) -> bool {
        let [name] = segments else {
            return false;
        };
        found != elem
            && !in_value
            && self.model.name(elem) == Some(name.as_str())
            && self.redefines_in(elem).is_none()
            && self.end_context(elem).is_none()
            && !self.in_standard_library(elem)
            && self.resolve_segments(elem, segments, None) == Some(elem)
    }
    fn resolve_segments(
        &mut self,
        elem: ElementId,
        segments: &[String],
        exclude: Option<ElementId>,
    ) -> Option<ElementId> {
        // a name without a segment names nothing
        let (first, rest) = segments.split_first()?;
        let mut current = match first.is_empty() {
            true => self.root,
            false => self.resolve_first_segment(elem, first, exclude)?,
        };
        // Kept per segment, and only handed over once the whole name has
        // resolved: a walk that gives up halfway named nothing, and one
        // started from inside this one (an import resolving its own
        // path) must not be mistaken for it.
        let mut walked = vec![current];
        for seg in rest {
            current = self.lookup(
                current,
                seg,
                Reach::all(Access::External).excluding(exclude),
            )?;
            walked.push(current);
        }
        self.chain = walked;
        Some(current)
    }
    /// A name read from inside `elem`, which is where a relationship
    /// written in its declaration sits.
    pub(crate) fn resolve_inside(
        &mut self,
        elem: ElementId,
        segments: &[String],
    ) -> Option<ElementId> {
        let first = segments.first().filter(|it| !it.is_empty())?;
        let mut current = self.lookup(elem, first, Reach::all(Access::Internal))?;
        for seg in &segments[1..] {
            current = self.lookup(current, seg, Reach::all(Access::External))?;
        }
        Some(current)
    }
    /// As [`resolve_from`](Self::resolve_from) for a name written in an
    /// element of `within`: `within` is the first namespace on the way out.
    pub(crate) fn resolve_outward(
        &mut self,
        within: ElementId,
        segments: &[String],
    ) -> Option<ElementId> {
        let (first, rest) = segments.split_first().filter(|it| !it.0.is_empty())?;
        let outer = std::mem::replace(&mut self.origin, within);
        let found = self.lookup(within, first, Reach::all(Access::Internal));
        self.origin = outer;
        let Some(mut current) = found else {
            self.in_value = true;
            return self.resolve_from(within, segments);
        };
        let mut walked = vec![current];
        for segment in rest {
            current = self.lookup(current, segment, Reach::all(Access::External))?;
            walked.push(current);
        }
        self.chain = walked;
        Some(current)
    }
    /// The type whose feature `elem` is, where what is being named is what
    /// `elem` redefines.
    fn redefines_in(&self, elem: ElementId) -> Option<ElementId> {
        let owner = self.model.owner(elem)?;
        (elem == self.origin
            && self.naming_redefined == Some(owner)
            && self.model.kind(owner).is_a(ElementKind::Type)
            && !self.model.owning_member(elem))
        .then_some(owner)
    }
    /// "the basic name resolution processes is repeated with the general Type
    /// of each ownedSpecialization of the owningType considered in turn as the
    /// local Namespace, until a resolution is found. If no resolution is found
    /// for any of these, then the overall resolution fails" (KerML 8.2.3.5.1).
    ///
    /// Where several generals have the name, the one that refines the others is
    /// meant, whatever their order: so the published export of the standard's
    /// libraries reads `self` in `ref port :>> participant : Port { ref a :>>
    /// self; }`. Then each in turn, whole: what it has and inherits, and what
    /// stands around it. So a feature is found in the second general that the
    /// first has redefined.
    fn redefined_in_a_general(
        &mut self,
        ty: ElementId,
        name: &str,
        exclude: Option<ElementId>,
    ) -> Option<ElementId> {
        let reach = Reach::all(Access::Inherited).excluding(exclude);
        if let Some(given) = self.inherited(ty, name, reach, &mut Walked::new()) {
            return Some(given);
        }
        for general in self.supertypes_of(ty) {
            let mut around = Some(general);
            while let Some(scope) = around {
                let reach = Reach::all(Access::Internal).excluding(exclude);
                if let Some(hit) = self.lookup(scope, name, reach) {
                    return Some(hit);
                }
                around = self.model.owner(scope);
            }
        }
        // a type that nothing is general to, without the standard's library:
        // the global namespace is around it too
        let reach = Reach::all(Access::Internal).excluding(exclude);
        self.lookup(self.root, name, reach)
    }
    fn resolve_first_segment(
        &mut self,
        elem: ElementId,
        name: &str,
        exclude: Option<ElementId>,
    ) -> Option<ElementId> {
        if let Some(ty) = self.redefines_in(elem) {
            return self.redefined_in_a_general(ty, name, exclude);
        }
        // Connector/association ends resolve against the connector's own
        // ends, then the types those ends relate, then the enclosing scope;
        // members inherited through the container's typing come last (so a
        // connector usage's ends prefer its featuring scope over its type).
        if let Some(container) = self.end_context(elem) {
            if let Some(hit) = self.lookup(
                container,
                name,
                Reach::all(Access::Internal)
                    .inheriting(self.redefining)
                    .excluding(exclude),
            ) {
                return Some(hit);
            }
            for end in self.model.owned(container).to_vec() {
                if !self.is_end_member(end) {
                    continue;
                }
                let mut candidates = self.supertypes_of(end);
                for nested in self.model.owned(end).to_vec() {
                    candidates.extend(self.supertypes_of(nested));
                }
                for candidate in candidates {
                    if let Some(hit) = self.lookup(
                        candidate,
                        name,
                        Reach::all(Access::Inherited).excluding(exclude),
                    ) {
                        return Some(hit);
                    }
                }
            }
            let mut scope = self.model.owner(container);
            while let Some(ns) = scope {
                if let Some(hit) =
                    self.lookup(ns, name, Reach::all(Access::Internal).excluding(exclude))
                {
                    return Some(hit);
                }
                scope = self.model.owner(ns);
            }
            return self.lookup(
                container,
                name,
                Reach::all(Access::Internal).excluding(exclude),
            );
        }
        let mut scope = self.model.owner(elem);
        while let Some(ns) = scope {
            if !self.invokes(ns) {
                let reach = Reach::all(Access::Internal).excluding(exclude);
                if let Some(hit) = self.lookup(ns, name, reach) {
                    return Some(hit);
                }
            }
            scope = self.model.owner(ns);
        }
        None
    }
    /// What takes `inherited` from `ty`, which would inherit it: one of the two
    /// conditions of `removeRedefinedFeatures` (KerML 8.3.3.1.10).
    ///
    /// 1. Another feature `ty` would inherit redefines it, directly or through
    ///    others -- by whichever of its generals that one comes.
    /// 2. A feature of `ty` itself redefines it, or something it redefines:
    ///    `:>> a` takes away the `b :>> a` of a general as well.
    ///
    /// The second is not asked for the name of what is redefined, which `ty`
    /// has not lost while that is being named.
    fn redefined_away(&mut self, ty: ElementId, inherited: ElementId) -> Option<ElementId> {
        if !self.model.kind(inherited).is_a(ElementKind::Feature) {
            return None;
        }
        if self.naming_redefined != Some(ty) {
            let own = self.stands_in(ty);
            if !own.direct.is_empty() {
                let older = self.all_redefined(inherited);
                if let Some((_, by)) = own.direct.iter().find(|it| older.contains(&it.0)) {
                    return Some(*by);
                }
            }
        }
        let mut open = self.supertypes_of(ty);
        let mut seen = HashSet::from([ty]);
        while let Some(general) = open.pop() {
            if !seen.insert(general) {
                continue;
            }
            let others = self.stands_in(general);
            for &other in others.all.get(&inherited).into_iter().flatten() {
                if self.still_reaches(ty, other) {
                    return Some(other);
                }
            }
            open.extend(self.supertypes_of(general));
        }
        None
    }
    /// What the features `ty` owns stand in the place of, worked out once: a
    /// lookup asks it of every general of a type.
    fn stands_in(&mut self, ty: ElementId) -> Rc<StandsIn> {
        if let Some(known) = self.stands_in.get(&ty) {
            return known.clone();
        }
        let (made, settled) = self.settled(|ws| {
            let mut made = StandsIn::default();
            for own in ws.features_of(ty) {
                let direct = ws.redefined_by(own);
                if direct.is_empty() {
                    continue;
                }
                made.direct.extend(direct.iter().map(|&it| (it, own)));
                if ws.visibility(own) != Vis::Private {
                    for older in ws.all_redefined(own) {
                        if older != own {
                            made.all.entry(older).or_default().push(own);
                        }
                    }
                }
            }
            Rc::new(made)
        });
        if settled {
            self.stands_in.insert(ty, made.clone());
        }
        made
    }
    /// Whether `feature` comes down to `ty` by a way on which no type has put
    /// a feature of its own in its place: one that is gone takes nothing away.
    fn still_reaches(&mut self, ty: ElementId, feature: ElementId) -> bool {
        let from = self.model.owner(feature);
        let older = self.all_redefined(feature);
        let mut open = self.supertypes_of(ty);
        let mut seen = HashSet::from([ty]);
        while let Some(general) = open.pop() {
            if Some(general) == from {
                return true;
            }
            if !seen.insert(general) {
                continue;
            }
            let own = self.stands_in(general);
            let replaced = own.direct.iter().any(|it| older.contains(&it.0));
            if !replaced {
                open.extend(self.supertypes_of(general));
            }
        }
        false
    }
    /// The features a type owns.
    fn features_of(&self, ty: ElementId) -> Vec<ElementId> {
        let owned = self.model.owned(ty).iter().copied();
        owned
            .filter(|&it| self.model.kind(it).is_a(ElementKind::Feature))
            .collect()
    }
    /// A feature and all it redefines, directly or through others
    /// (`allRedefinedFeatures`).
    fn all_redefined(&mut self, feature: ElementId) -> HashSet<ElementId> {
        let mut all = HashSet::new();
        let mut open = vec![feature];
        while let Some(it) = open.pop() {
            if all.insert(it) {
                open.extend(self.redefined_by(it));
            }
        }
        all
    }
    /// Whether a namespace belongs to an invocation, where no name written in
    /// an expression is looked up.
    ///
    /// KerML 8.2.3.5.1: the local namespace of what an expression names is the
    /// nearest that is no `FeatureReferenceExpression`, no
    /// `InstantiationExpression`, and no owned feature of one or of the result
    /// of a `ConstructorExpression`. An argument redefines the parameter it is
    /// for and has its features: looked up there, the `target` of `target.n`
    /// was the one the library's `'.'` declares.
    fn invokes(&self, ns: ElementId) -> bool {
        let instantiates = |it: ElementId| {
            let kind = self.model.kind(it);
            kind.is_a(ElementKind::InstantiationExpression)
        };
        let kind = self.model.kind(ns);
        if kind == ElementKind::FeatureReferenceExpression || instantiates(ns) {
            return true;
        }
        let Some(owner) = self
            .model
            .owner(ns)
            .filter(|_| kind == ElementKind::Feature)
        else {
            return false;
        };
        instantiates(owner)
            || self
                .model
                .owner(owner)
                .is_some_and(|it| self.model.kind(it) == ElementKind::ConstructorExpression)
    }
    /// The connector owning the nearest enclosing `end` member, if `elem`
    /// lives inside one.
    fn end_context(&mut self, elem: ElementId) -> Option<ElementId> {
        let mut current = elem;
        loop {
            if self.is_end_member(current) {
                // "If ... its referencingFeature is an end Feature whose
                // owningType is a Connector" (KerML 8.2.3.5.1): a name on an
                // end of a definition is looked up as any other is, and
                // reaches what the definition inherits
                let of = self.model.owner(current)?;
                return (self.model.kind(of).is_a(ElementKind::Connector)).then_some(of);
            }
            current = self.model.owner(current)?;
        }
    }
    /// Look up `name` as a member of `ns`.
    pub(crate) fn lookup(&mut self, ns: ElementId, name: &str, reach: Reach) -> Option<ElementId> {
        let mut guard = Walked::new();
        self.lookup_guarded(ns, name, reach, &mut guard)
    }

    /// The guard is kept per namespace *and* per way of searching it: a
    /// subtype's walk meets its supertype first through the inheritance,
    /// seeing what a subtype may, and an `import all A::*` of the same
    /// supertype later asks for more. Keyed on the namespace alone, the
    /// second search was refused as a cycle and the name went unfound.
    fn lookup_guarded(
        &mut self,
        ns: ElementId,
        name: &str,
        reach: Reach,
        guard: &mut Walked,
    ) -> Option<ElementId> {
        // A type two generals share answers both of them the same: the second
        // is not told that it has nothing. Only one still being walked, in a
        // circle of generals or imports, has no answer yet.
        let asked = (ns, reach.access, reach.inherited);
        if let Some(known) = guard.get(&asked) {
            return *known;
        }
        guard.insert(asked, None);
        // An alias was set aside for being too deep to work out here, and
        // everything until the outermost alias takes it up again is held
        // back and asked again afterwards. Searching on would only pay for
        // answers that are thrown away: a failed lookup goes on to the
        // namespace's imports, the scopes around it and a second walk, and
        // over a long chain of aliases that is a scan of the whole
        // namespace per link.
        if self.deferred_alias.is_some() {
            self.blocked += 1;
            return None;
        }
        // A namespace inherits from a namespace that inherits from a
        // namespace: the walk goes as deep as the model specializes,
        // and a model can specialize deeper than a stack goes. Past
        // this the walk stops and the name is reported unresolved,
        // which is a finding a reader can act on rather than a crash.
        if self.walking >= MAX_INHERITANCE {
            return None;
        }
        self.walking += 1;
        let found = self.lookup_walk(ns, name, reach, guard);
        self.walking -= 1;
        guard.insert(asked, found);
        found
    }
    /// What the generals of `ns` give it under `name`, all of them together.
    fn inherited(
        &mut self,
        ns: ElementId,
        name: &str,
        reach: Reach,
        guard: &mut Walked,
    ) -> Option<ElementId> {
        // Two supertypes may both answer to the name, and one of
        // their answers may be a refinement of the other's --
        // `classifier C specializes A, B` where `B` redefines
        // `A::f`. The refinement is the member, whichever order the
        // supertypes happen to be written in, so the answer is the
        // candidate no other candidate specializes.
        let mut hits = Vec::new();
        for sup in self.supertypes_of(ns) {
            if let Some(hit) = self.lookup_guarded(sup, name, reach, guard) {
                if !hits.contains(&hit) {
                    hits.push(hit);
                }
            }
        }
        // `inheritedMemberships` is `removeRedefinedFeatures(...)` (KerML
        // 8.3.3.1.10): what a feature of the type stands in the place
        // of is no member of it, under any name
        let (mut left, mut gone) = (Vec::new(), Vec::new());
        for hit in hits {
            match self.redefined_away(ns, hit) {
                None => left.push(hit),
                Some(by) => gone.push((hit, by)),
            }
        }
        // A parameter without a name redefines one by where it stands, and is
        // called as that is: `shoot.image` of `action shoot : Shoot { in item; }`
        if left.is_empty() {
            for &(_, by) in &gone {
                if self.is_called_by_its_position(by, name) {
                    return Some(by);
                }
            }
        }
        if left.is_empty() && !gone.is_empty() {
            // The standard's own libraries name by `redefines source`
            // what a general of the type has given another name
            if self.naming_redefined.is_some() && self.in_standard_library(self.origin) {
                for (hit, _) in gone {
                    self.lenient.push((self.origin, hit));
                    left.push(hit);
                }
            } else if self.depth <= 1 {
                // of an outermost lookup alone: the ones made on the way
                // say nothing of the name that was asked for
                self.passed_over = self.passed_over.or(gone.first().copied());
            }
        }
        hits = left;
        if let Some(&most) = hits
            .iter()
            .find(|&&hit| {
                !hits
                    .iter()
                    .any(|&other| other != hit && reaches(&self.model, other, hit))
            })
            .or(hits.first())
        {
            return Some(most);
        }
        None
    }

    fn lookup_walk(
        &mut self,
        ns: ElementId,
        name: &str,
        reach: Reach,
        guard: &mut Walked,
    ) -> Option<ElementId> {
        // Direct members and aliases, in the order they are written.
        let mut candidates = self.members_named(ns, name);
        if ns == self.root && candidates.len() > 1 {
            // Two files may declare a root package of the same name --
            // a model's own `Requirements` and the standard library's.
            // Which one is meant is settled by where the name was
            // written rather than by the order the files were loaded:
            // the library resolves within the library, a model within
            // its own files. `findings` reports the collision.
            let side = self.in_library(self.origin);
            candidates.sort_by_key(|&member| self.in_library(member) != side);
        }
        for child in candidates {
            if Some(child) == reach.exclude
                || self.borrows_the_name_asked_for(child)
                || !self.visible(child, reach.access)
            {
                continue;
            }
            // an import is a member of the namespace but answers to no
            // name of its own, so the index never files one
            if self.model.kind(child) == ElementKind::Membership {
                if let Some(target) = self.resolve_alias(child) {
                    return Some(target);
                }
            } else {
                return Some(child);
            }
        }
        // the alias just asked for was set aside, and with it whatever
        // this walk would find: see `lookup_guarded`
        if self.deferred_alias.is_some() {
            return None;
        }
        // inherited members through specializations/typings. Private members
        // are not inherited; through an external path only public ones are
        // accessible.
        if reach.inherited {
            let sub_access = match reach.access {
                Access::Internal | Access::Inherited => Access::Inherited,
                Access::External => Access::External,
            };
            if let Some(hit) = self.inherited(ns, name, reach.narrowed_to(sub_access), guard) {
                return Some(hit);
            }
        }
        // imported members: all imports apply inside the namespace itself,
        // only `public import`s re-export, and a subtype inherits what a
        // supertype imports unless it imported it privately
        // -- what a supertype imports publicly or protectedly is inherited
        // with the rest of what it has: `inheritableMemberships` takes its
        // `nonPrivateMemberships`, imported ones included
        let imports = match self.imported.get(&ns) {
            Some(known) => known.clone(),
            None => {
                let found: Rc<[ElementId]> = self.imports_of(ns).into();
                self.imported.insert(ns, found.clone());
                found
            }
        };
        for &import in imports.iter() {
            // "If an import is owned by a root namespace, then the
            // memberships imported by it are visible to and within all the
            // top-level elements of the root namespace", and none of them
            // "become globally visible outside of" it (KerML 7.2.5.4). Each
            // file is a root namespace of its own, and all of them stand
            // under one element here
            if ns == self.root && !self.is_of_the_file_asking(import) {
                continue;
            }
            let shown = match reach.access {
                Access::Internal => true,
                Access::Inherited => self.visibility(import) != Vis::Private,
                Access::External => self.visibility(import) == Vis::Public,
            };
            if !shown {
                continue;
            }
            let Some(imp) = self.import_target(import) else {
                continue;
            };
            // `import all` overrides target-side visibility
            let target_access = if imp.all {
                Access::Internal
            } else {
                Access::External
            };
            if imp.scope.brings_the_member() {
                // `import A::B;` makes the member visible under
                // the name the import wrote, and where that is
                // the member's own its short name answers too.
                // Where it is an alias's -- `import A::Alias;`
                // -- the member's own name was not imported,
                // and offering it as well would let a name the
                // importing file never wrote resolve.
                let wrote = imp.leaf.as_deref();
                let by_its_own_name =
                    wrote.is_some_and(|leaf| self.member_name_matches(imp.target, leaf));
                if (wrote == Some(name)
                    || (by_its_own_name && self.member_name_matches(imp.target, name)))
                    && self.admits(imp.target, &imp.filters)
                {
                    return Some(imp.target);
                }
            }
            if imp.scope.brings_its_members() {
                let inherited = self.inherits_into_imports(imp.target);
                if let Some(hit) = self.lookup_guarded(
                    imp.target,
                    name,
                    reach.narrowed_to(target_access).inheriting(inherited),
                    guard,
                ) {
                    if self.admits(hit, &imp.filters) {
                        return Some(hit);
                    }
                }
                if imp.scope.reaches_below() {
                    for desc in self.nested_visible(imp.target, target_access) {
                        if Some(desc) == reach.exclude || !self.member_name_matches(desc, name) {
                            continue;
                        }
                        // an alias answers with what it names, and it is
                        // that which the filters have to admit
                        let found = if self.model.kind(desc) == ElementKind::Membership {
                            match self.resolve_alias(desc) {
                                Some(target) => target,
                                None => continue,
                            }
                        } else {
                            desc
                        };
                        if self.admits(found, &imp.filters) {
                            return Some(found);
                        }
                    }
                }
            }
        }
        None
    }
    /// Whether `member` answers to a name only because it names the same as
    /// the element the name is being looked up for: of `perform a; perform
    /// a;` neither is the `a` the other performs. What a name is borrowed
    /// from cannot be found by the borrowed name.
    fn borrows_the_name_asked_for(&self, member: ElementId) -> bool {
        let borrows = |it: ElementId| {
            let written = self
                .source
                .get(&it)
                .filter(|_| self.model.name(it).is_none());
            written.and_then(adapter_target_segments)
        };
        member != self.origin
            && self.model.owner(member) == self.model.owner(self.origin)
            && borrows(self.origin).is_some_and(|it| borrows(member) == Some(it))
    }
    /// The members of `ns` that answer to `name`, in the order a walk
    /// of the namespace would have met them.
    pub(crate) fn members_named(&mut self, ns: ElementId, name: &str) -> Vec<ElementId> {
        if !self.members.contains_key(&ns) {
            let index = self.member_index(ns);
            self.members.insert(ns, index);
        }
        self.members[&ns].get(name).cloned().unwrap_or_default()
    }
    /// Every member of `ns`, filed under each name it answers to.
    ///
    /// Kept until a file arrives, because what resolution itself adds to
    /// a namespace is relationships and connector ends, and neither has
    /// a name to be found under.
    fn member_index(&self, ns: ElementId) -> HashMap<String, Vec<ElementId>> {
        // An `end` member's body can nest further -- an association
        // whose end holds a feature which itself holds the one being
        // named -- and the whole of it belongs to the connector's
        // scope, so a subtype naming it inherits the lot.
        let mut members = self.model.owned(ns).to_vec();
        for &child in self.model.owned(ns) {
            if self.is_end_member(child) {
                members.extend(self.model.descendants(child));
            }
        }
        let mut index: HashMap<String, Vec<ElementId>> = HashMap::new();
        for member in members {
            for name in self.member_names(member) {
                index.entry(name).or_default().push(member);
            }
        }
        index
    }
    /// Does `import T::*` of this namespace bring in what it inherits?
    ///
    /// A package's members are the ones written in it, but a type's
    /// are its own and every public one it inherits -- KerML puts them
    /// both in `Type::visibleMemberships` -- so importing a type
    /// imports what its supertypes give it.
    fn inherits_into_imports(&self, ns: ElementId) -> bool {
        self.model.kind(ns).is_a(ElementKind::Type)
    }
    /// Which side of the library boundary an element is written on:
    /// whether the root package holding it is a `library package`.
    pub(crate) fn in_library(&self, elem: ElementId) -> bool {
        let mut at = elem;
        while let Some(owner) = self.model.owner(at) {
            if owner == self.root {
                return self.model.kind(at).is_a(ElementKind::LibraryPackage);
            }
            at = owner;
        }
        false
    }
    /// Whether an element is in a `standard library package`, which only the
    /// standard writes: not one a model calls a library.
    fn in_standard_library(&self, elem: ElementId) -> bool {
        std::iter::successors(Some(elem), |&it| self.model.owner(it))
            .take_while(|&it| it != self.root)
            .last()
            .is_some_and(|it| {
                self.model.kind(it).is_a(ElementKind::LibraryPackage)
                    && self.model.flag(it, "isStandard")
            })
    }
    /// One of the standard library's own types, `Actions::Action`, for an
    /// element that specializes it without saying so.
    ///
    /// The path is the library's and not a name the model wrote, so it is
    /// read in the library: a model is free to declare a root package
    /// called `Requirements` or `Actions` of its own -- `SimpleVehicleModel`
    /// does -- and asked from the root as a name written in that model, the
    /// model's package stood in front of the library's, held no
    /// `Actions::Action`, and every action in the workspace specialized
    /// nothing: `start`, `done` and `subj` named nothing.
    /// Where no library package of that name is loaded, the path is asked
    /// as though written at `elem`, which is what it always was.
    pub(crate) fn library_type(&mut self, elem: ElementId, path: &str) -> Option<ElementId> {
        let mut segments = path.split("::");
        let first = segments.next()?;
        let library = self
            .members_named(self.root, first)
            .into_iter()
            .find(|&it| self.in_library(it));
        let Some(mut current) = library else {
            let written: Vec<String> = std::iter::once(String::new())
                .chain(path.split("::").map(String::from))
                .collect();
            return self.resolve_from(elem, &written);
        };
        for seg in segments {
            current = self.lookup(current, seg, Reach::all(Access::External))?;
        }
        Some(current)
    }
    /// Everything an `import N::**` reaches below `ns`: the members
    /// `access` can see, then the members of those, and so on down.
    ///
    /// The walk stops at a member it cannot see rather than stepping
    /// over it. KerML's `visibleMemberships` recurses only into member
    /// namespaces that are themselves visible, so a `private package`
    /// hides what is nested in it however public each of those is.
    pub(crate) fn nested_visible(&mut self, ns: ElementId, access: Access) -> Vec<ElementId> {
        let mut out = Vec::new();
        let mut stack: Vec<ElementId> = self.model.owned(ns).iter().rev().copied().collect();
        while let Some(at) = stack.pop() {
            if !self.visible(at, access) {
                continue;
            }
            // An alias is a membership of the namespace it is written in,
            // and so as much a visible member there as anything declared:
            // `import A::**;` reaches `alias AL for D;` in `A::N` as it
            // reaches `D`. It is the one relationship that is, and it has
            // nothing below it to walk into.
            let kind = self.model.kind(at);
            if kind == ElementKind::Membership {
                out.push(at);
                continue;
            }
            if kind.is_a(ElementKind::Relationship) {
                continue;
            }
            out.push(at);
            stack.extend(self.model.owned(at).iter().rev().copied());
        }
        out
    }
    /// Declared visibility of a member (imports default to private, other
    /// members to public).
    pub(crate) fn visibility(&mut self, elem: ElementId) -> Vis {
        if let Some(cached) = self.visibilities.get(&elem) {
            return *cached;
        }
        // what the member was declared with, read from the model rather
        // than worked out from the syntax a second time
        let vis = self.model.member_visibility(elem).unwrap_or_else(|| {
            // nothing written: an import keeps to itself, a member does not.
            // By the letter so does the import of the package that `import
            // A::*[@X]` imports, and brings nothing in; what the brackets
            // let through is what the statement is written for
            if self.model.kind(elem).is_a(ElementKind::Import)
                && !self.is_what_brackets_import(elem)
            {
                Vis::Private
            } else {
                Vis::Public
            }
        });
        self.visibilities.insert(elem, vis);
        vis
    }
    /// Whether an import at the top of a file is one of the file a name is
    /// looked up for.
    fn is_of_the_file_asking(&self, import: ElementId) -> bool {
        self.origin == self.root || self.file_of(self.origin) == self.file_of(import)
    }
    /// Whether an import stands in the package a filtered import owns.
    fn is_what_brackets_import(&self, import: ElementId) -> bool {
        let package = self.model.owner(import);
        let around = package.and_then(|it| self.model.owner(it));
        around.is_some_and(|it| self.model.kind(it).is_a(ElementKind::Import))
    }
    pub(crate) fn visible(&mut self, elem: ElementId, access: Access) -> bool {
        match access {
            Access::Internal => true,
            Access::Inherited => self.visibility(elem) != Vis::Private,
            Access::External => self.visibility(elem) == Vis::Public,
        }
    }
    /// Is this an end of the connector or association that owns it?
    ///
    /// What an end relates is reached through the types of the other
    /// ends, so an end is where a name lookup carries on from.
    fn is_end_member(&self, elem: ElementId) -> bool {
        self.model.flag(elem, "isEnd")
    }
    pub(crate) fn member_name_matches(&self, elem: ElementId, name: &str) -> bool {
        self.member_names(elem).iter().any(|known| known == name)
    }
    /// Every name a member answers to: the one it was declared with or,
    /// where it declared none, the one it borrows from what it
    /// redefines (`attribute :>> mass = 10.0;` is found as `mass`), and
    /// its short name.
    fn member_names(&self, elem: ElementId) -> Vec<String> {
        let mut names = Vec::new();
        match self.model.name(elem) {
            Some(name) => names.push(name.to_string()),
            None => names.extend(self.effective_name(elem)),
        }
        names.extend(self.model.own_short_name(elem).map(String::from));
        names
    }
    /// Whether a feature that says no name, and nothing it redefines, is called
    /// `name` by what it redefines without saying so.
    fn is_called_by_its_position(&mut self, elem: ElementId, name: &str) -> bool {
        let mut seen = vec![elem];
        let mut elem = elem;
        while self.member_names(elem).is_empty() {
            let Some(&first) = self.redefined_by(elem).first() else {
                return false;
            };
            if seen.contains(&first) {
                return false;
            }
            seen.push(first);
            elem = first;
        }
        elem != seen[0] && self.member_name_matches(elem, name)
    }
    /// Whether a usage without a name is called as what it refers to
    /// (`namingFeature` of `PerformActionUsage`, of a `ConstraintUsage` in a
    /// `RequirementConstraintMembership`, and of a `Usage` that is a variant).
    fn is_called_by_what_it_refers_to(&self, elem: ElementId) -> bool {
        let kind = self.model.kind(elem);
        let role = self.model.member_role(elem).map(sysml_model::membership_of);
        kind.is_a(ElementKind::PerformActionUsage)
            || role == Some(ElementKind::VariantMembership)
            || kind.is_a(ElementKind::ConstraintUsage)
                && role.is_some_and(|it| it.is_a(ElementKind::RequirementConstraintMembership))
    }
    /// Effective name of an unnamed feature from its first redefinition (or
    /// reference-subsetting) target's last segment. An unnamed `return`
    /// parameter is implicitly named `result` (KerML function semantics).
    fn effective_name(&self, elem: ElementId) -> Option<String> {
        let Some(node) = self.source.get(&elem) else {
            // what a transition does on its way across is reached as its
            // `effect`, `t.effect`, whatever it performs
            // and what it waits for as its `accepter`, `t.accepter`
            match sysml_model::transition_role(&self.model, elem) {
                Some("effect") => return Some("effect".to_string()),
                Some("trigger") => return Some("accepter".to_string()),
                _ => {}
            }
            // A parameter the standard implies has no syntax to read.
            // `ReferenceUsage::namingFeature` -- "if this ReferenceUsage is the
            // payload parameter of a TransitionUsage, then its naming Feature is the
            // payloadParameter of the triggerAction" -- and what it subsets is that
            // parameter, which is how `bind payload = aState.aTransition.apayload;`
            // names it from the transition.
            return self
                .model
                .owned(elem)
                .iter()
                .find(|&&it| self.model.kind(it) == ElementKind::Subsetting)
                .and_then(|&it| self.model.subsetted_feature(it))
                .and_then(|named| self.model.name(named))
                .map(String::from);
        };
        // `do senseTemperature { out temp; }` is a statement rather than a
        // usage, and answers to what it performs all the same
        if node.kind() == SyntaxKind::CONTROL_STMT {
            return adapter_target_segments(node).and_then(|segments| segments.last().cloned());
        }
        if node.kind() != SyntaxKind::USAGE {
            return None;
        }
        // `Feature::namingFeature` is what a feature redefines first. What it
        // refers to names it where the standard says so, and nowhere else: a
        // `render asTabs;` has no name
        let by_reference = self.is_called_by_what_it_refers_to(elem);
        for (part, targets) in relationship_parts(node) {
            let names = match part {
                SyntaxKind::REDEFINITION => true,
                SyntaxKind::REFERENCES => by_reference,
                _ => false,
            };
            if let Some(target) = targets.first().filter(|_| names) {
                return target.segments.last().cloned();
            }
        }
        // `perform providePower.generateTorque;` refers to the action by the
        // name written behind the word
        if let Some(segments) = adapter_target_segments(node).filter(|_| by_reference) {
            return segments.last().cloned();
        }
        let leads_with_return = node
            .children_with_tokens()
            .filter_map(|e| e.into_token())
            .find(|t| !t.kind().is_trivia())
            .is_some_and(|t| t.kind() == SyntaxKind::RETURN_KW);
        if leads_with_return {
            return Some("result".to_string());
        }
        None
    }
}

/// `segments` joined the way the source joined them: `a.cc` is a feature
/// chain, and reported as `a::cc` it named a path nobody wrote, which an
/// editor's quick fix then replaced with one that meant something else.
/// `None` where what is written is not plainly the segments and their
/// separators -- quoted names, a multiplicity in front -- and the plain
/// spelling stands.
fn spelled_as_written(segments: &[String], written: &str) -> Option<String> {
    let compact: String = written.chars().filter(|it| !it.is_whitespace()).collect();
    let (first, rest) = segments.split_first()?;
    let mut rest_of = compact.strip_prefix(first.as_str())?;
    let mut out = first.clone();
    for segment in rest {
        let (separator, after) = if let Some(after) = rest_of.strip_prefix("::") {
            ("::", after)
        } else {
            (".", rest_of.strip_prefix('.')?)
        };
        rest_of = after.strip_prefix(segment.as_str())?;
        out.push_str(separator);
        out.push_str(segment);
    }
    rest_of.is_empty().then_some(out)
}
