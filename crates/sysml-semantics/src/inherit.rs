//! What a type reaches through what it specializes.
//!
//! A namespace's members are not only the ones it declares: it inherits
//! whatever its supertypes have, and a feature inherits through the types
//! it is declared with, which is what makes `engine.mass` resolve. Working
//! out the supertypes brings in the implicit ones too -- the
//! semantic-library type the standard maps each metaclass to, and the
//! `baseType` a user-defined keyword names through its metadata.
//!
//! The answers are cached: a lookup asks once per namespace per segment,
//! and the standard library specializes deeply.

use std::collections::HashSet;

use sysml_model::{ElementId, ElementKind, Role, Value};
use sysml_syntax::{is_name_chain, SyntaxKind, SyntaxNode};

use crate::lookup::Reach;

/// The relationship clauses a statement writes, as `relationship_parts`
/// reads them.
type Parts = Vec<(SyntaxKind, Vec<Target>)>;
use crate::syntax::*;
use crate::{push_supertype, reaches, Access, Asked, Workspace};

impl Workspace {
    /// Whether a feature specializes another, however far up.
    pub(crate) fn reaches(&mut self, feature: ElementId, other: ElementId) -> bool {
        let mut queue = vec![feature];
        let mut seen = Vec::new();
        let mut at = 0;
        while at < queue.len() {
            let up = queue[at];
            at += 1;
            if up == other {
                return true;
            }
            if seen.contains(&up) {
                continue;
            }
            seen.push(up);
            queue.extend(self.supertypes_of(up));
        }
        false
    }
    /// What a feature with no syntax of its own is declared with, where
    /// the statement that implies it writes that: an accept's payload,
    /// `accept s : Sig`, and a loop's variable, `for n : Integer in xs`.
    /// With the element whose names it is read among -- the accept node
    /// or the loop, or the transition whose trigger the accept is.
    fn typed_where_written(&self, elem: ElementId) -> Option<(ElementId, Parts)> {
        let owner = self.model.owner(elem)?;
        let kind = self.model.kind(owner);
        if kind == ElementKind::ForLoopActionUsage && self.model.owned(owner).first() == Some(&elem)
        {
            let node = self.source.get(&owner)?;
            return Some((owner, payload_parts(node)));
        }
        if !kind.is_a(ElementKind::AcceptActionUsage)
            || sysml_model::payload_parameter(&self.model, owner) != Some(elem)
        {
            return None;
        }
        [Some(owner), self.model.owner(owner)]
            .into_iter()
            .flatten()
            .find_map(|written| {
                let node = self.source.get(&written)?;
                Some((written, payload_parts(node)))
            })
    }
    /// What an element specializes, as the resolver worked it out.
    ///
    /// The text of a model does not say this: a definition's shape is
    /// what it inherits as much as what it declares, and only a resolved
    /// workspace knows which is which.
    pub fn supertypes(&mut self, elem: ElementId) -> Vec<ElementId> {
        self.supertypes_of(elem)
    }
    /// Supertypes of an element for inherited-member lookup: resolved
    /// targets of its typings, specializations, subsettings, redefinitions,
    /// plus the implicit base type from the semantic libraries.
    pub(crate) fn supertypes_of(&mut self, elem: ElementId) -> Vec<ElementId> {
        if let Some(cached) = self.supertypes.get(&elem) {
            return cached.clone();
        }
        if !self.in_progress.insert(elem) {
            // this element's supertypes are already being computed —
            // break the specialization cycle
            self.leans_on(Asked::Supertypes, elem);
            return Vec::new();
        }
        self.begun.push((Asked::Supertypes, elem));
        let cut = self.misses;
        let refused = self.blocked;
        let mut supers = Vec::new();
        if let Some(node) = self.source.get(&elem).cloned() {
            // an `@name` metadata usage inherits the definition's members
            if let Some(target) = metadata_target(&node) {
                if let Some(def) = self.resolve_from(elem, &target.segments) {
                    push_supertype(&mut supers, elem, def);
                }
            }
            for (part, targets) in relationship_parts(&node) {
                // `classifier U unions A, B;` says which things a `U`
                // is one of; it does not say a `U` is an `A`.
                // `unions`, `intersects` and `differences` narrow an
                // extent rather than specialize a type, and nothing is
                // inherited through them: read as specializations, a
                // connector typed by a union of two associations would have
                // the ends of both.
                //
                // `disjoint from` says the opposite of a specialization:
                // `class Occurrence specializes Anything disjoint from
                // DataValue` is no `DataValue`, and read as one every
                // part would have the `self` of a data value beside its own.
                //
                // Nor do `featured by` and `inverse of` specialize. The
                // first says whose feature this one is -- a
                // `TypeFeaturing`, which the standard counts among a
                // feature's featuring types and never among its
                // supertypes -- and the second that it runs the other way
                // along the same pairs, a `FeatureInverting`. Read as
                // specializations, `feature fb : A featured by B` would have the
                // features of a `B` as though it were one, and a name that
                // `B` alone declares would resolve inside it.
                if matches!(
                    part,
                    SyntaxKind::UNIONS_KW
                        | SyntaxKind::INTERSECTS_KW
                        | SyntaxKind::DIFFERENCES_KW
                        | SyntaxKind::DISJOINT_KW
                        | SyntaxKind::FEATURED_KW
                        | SyntaxKind::INVERSE_KW
                ) {
                    continue;
                }
                let owner = self.model.owner(elem);
                let owner = owner.filter(|_| part == SyntaxKind::REDEFINITION);
                let outer = std::mem::replace(&mut self.naming_redefined, owner);
                for t in targets {
                    if let Some(target) = self.resolve_from(elem, &t.segments) {
                        push_supertype(&mut supers, elem, target);
                    }
                }
                self.naming_redefined = outer;
            }
            // `perform vehicleMassTest.collectData { :>> param }` — the
            // performed/exhibited/included target contributes its members
            if let Some(segments) = adapter_target_segments(&node) {
                if let Some(target) = self.resolve_from(elem, &segments) {
                    push_supertype(&mut supers, elem, target);
                }
            }
            // `#cause 'battery old' { ... }` and `class C1 { @B; }` --
            // semantic metadata makes what it annotates specialize the
            // metaclass's `baseType`
            //
            // `part y : Lib { @Md; }` names its metadata from inside `y`,
            // and `Md` may be had only through what `y` is typed by. That
            // lookup asks for the very supertypes being worked out here,
            // and the guard against a cycle answered it with none, so `Md`
            // went unfound and `y` cached a list without its `baseType`.
            // What `y` declares it specializes is known by now, and is
            // what a name written in it can see: the bases its metadata
            // adds cannot be needed to find that metadata.
            self.supertypes.insert(elem, supers.clone());
            let semantic = self.semantic_bases_of(elem);
            self.supertypes.remove(&elem);
            for base in semantic {
                push_supertype(&mut supers, elem, base);
            }
            // `feature b = a#(1).b;` is one of the `b`s `a#(1)` has
            if let Some(target) = self.valued_by(elem, &node) {
                push_supertype(&mut supers, elem, target);
            }
        }
        // `port def P` defines its conjugate as well, and `~P` has
        // what `P` has: conjugating a type reverses the direction of
        // its features, not which features it has. The conjugate is
        // reified and has no syntax to read, so what it is the
        // conjugate of is read off the conjugation it owns -- and
        // without it `apsc.subscr` names nothing where `apsc` is a
        // port typed `~SubscriptionPort`.
        let conjugated: Vec<ElementId> = self
            .model
            .owned(elem)
            .iter()
            .copied()
            .filter(|&owned| self.model.kind(owned).is_a(ElementKind::Conjugation))
            .filter_map(|owned| match self.model.get(owned, "originalType") {
                Some(Value::Ref(target)) => Some(*target),
                _ => None,
            })
            .collect();
        for target in conjugated {
            push_supertype(&mut supers, elem, target);
        }
        // A chain, `a.f`, has what its last step has: `Feature::typingFeatures`
        // appends `chainingFeature->last()` to what it subsets. One an
        // operand is written as has no declaration of its own to read.
        if !self.source.contains_key(&elem) {
            if let Some(&last) = self.model.chaining_feature(elem).last() {
                push_supertype(&mut supers, elem, last);
            }
        }
        for of in self.portioned(elem) {
            push_supertype(&mut supers, elem, of);
        }
        // "If a Usage has an owningVariationDefinition, then it must directly
        // or indirectly specialize that Definition", and the same for the
        // usage it is a variant of (`checkUsageVariationDefinitionSpecialization`,
        // `checkUsageVariationUsageSpecialization`): the values of an
        // enumeration are of the enumeration.
        if self.model.member_role(elem) == Some(Role::Variant) {
            if let Some(of) = self.model.owner(elem) {
                push_supertype(&mut supers, elem, of);
            }
        }
        // What an accept waits for is typed where the statement writes
        // it, `accept s : Sig`, and the payload it types has no syntax of
        // its own. Read from that statement whenever it is asked for,
        // `T.s.x` names the `x` of a `Sig` wherever it is written, and not
        // only below the transition `T` that declares it -- which is where
        // the typing is attached once `T` has been resolved.
        if supers.is_empty() {
            if let Some((context, parts)) = self.typed_where_written(elem) {
                for (_, targets) in parts
                    .into_iter()
                    .filter(|(part, _)| *part == SyntaxKind::TYPING)
                {
                    for t in targets {
                        if let Some(target) = self.resolve_from(context, &t.segments) {
                            push_supertype(&mut supers, elem, target);
                        }
                    }
                }
            }
        }
        // An element the builder reified has no syntax of its own. An
        // accept node's payload is one: `accept cl : Cmd` declares it on
        // the statement, and the typing written there is attached to the
        // payload once it resolves. Read back from the model it is a
        // supertype like any other, and without it `cl.itms` names
        // nothing.
        if supers.is_empty() {
            let typed: Vec<ElementId> = self
                .model
                .owned(elem)
                .iter()
                .copied()
                .filter_map(|owned| {
                    // and a transition's `accepted` parameter subsets what
                    // its trigger accepts, which is how `accept s : Sig if
                    // s.ok` reaches the `ok` of a `Sig`
                    let named = match self.model.kind(owned) {
                        // a `ConjugatedPortTyping` among them
                        kind if kind.is_a(ElementKind::FeatureTyping) => "type",
                        ElementKind::Subsetting => "subsettedFeature",
                        _ => return None,
                    };
                    self.model.maybe(owned, named).and_then(Value::as_id)
                })
                .collect();
            for target in typed {
                push_supertype(&mut supers, elem, target);
            }
        }
        // After what is written, which is read above where nothing else is known:
        // an implied `Base::things` in front hid the type of what an accept
        // waits for.
        //
        // A relationship the standard implies is written into the model
        // and nowhere else, so the source cannot answer for it -- an
        // owned cross feature subsets the cross feature of the end its
        // owner redefines, and nothing in the notation says so. See
        // `imply_cross_subsettings`.
        let implied: Vec<ElementId> = self
            .model
            .owned(elem)
            .iter()
            .copied()
            .filter(|&owned| {
                // and what a cast comes to is typed by the type it names,
                // whose name stands in the expression and not here
                self.model.kind(owned).is_a(ElementKind::Specialization)
                    && (self.model.flag(owned, "isImplied") || self.types_named.contains_key(&elem))
            })
            .filter_map(|owned| {
                // a specialization of any kind: a cast is typed by what
                // it casts to, and a typing is a specialization like a
                // subsetting is
                [
                    "redefinedFeature",
                    "subsettedFeature",
                    "type",
                    "superclassifier",
                    "general",
                ]
                .iter()
                .find_map(|named| self.model.maybe(owned, named).and_then(Value::as_id))
            })
            .collect();
        for target in implied {
            push_supertype(&mut supers, elem, target);
        }
        // A parameter of a behaviour or a step redefines the parameter at
        // the same position in each of its owner's supertypes --
        // `checkFeatureParameterRedefinition` -- and a result parameter
        // the result -- `checkFeatureResultRedefinition`. Position and not
        // name: in `action a : A { in y; }`, where `A` declares `in x : T`,
        // `y` is `x` under a name of its own and has what a `T` has. Read
        // by name, `y.m` named nothing, and an `in x` written second
        // stood for the first parameter's `x`.
        //
        // An argument of an invocation is a parameter too, but one
        // written with a redefinition of its own -- `f(x = 1)` -- is left
        // alone by the standard, and an invocation's arguments are left
        // to the reading by name below, as they always were.
        let is_parameter = self.model.maybe(elem, "direction").is_some()
            || self.model.member_role(elem) == Some(Role::Return);
        let owner = self.model.owner(elem);
        let behavioural = owner.is_some_and(|owner| {
            let kind = self.model.kind(owner);
            (kind.is_a(ElementKind::Behavior) || kind.is_a(ElementKind::Step))
                && !kind.is_a(ElementKind::InvocationExpression)
        });
        if let (true, true, Some(owner)) = (is_parameter, behavioural, owner) {
            for target in self.redefined_by_position(elem, owner) {
                if !reaches(&self.model, target, elem) {
                    push_supertype(&mut supers, elem, target);
                }
            }
        } else if supers.is_empty() && is_parameter {
            // A directed feature of anything else -- a port's `in item
            // x`, an argument -- redefines nothing by position, and a
            // redeclaration of one is read by its name, as it always was:
            // `in p { ... }` stands for the `p` its supertype declares.
            // Only where nothing else was written about it, and only for
            // a directed feature: a `part m;` that happens to share an
            // inherited name redefines nothing.
            if let (Some(name), Some(owner)) = (self.model.name(elem).map(String::from), owner) {
                for sup in self.supertypes_of(owner) {
                    for sibling in self.model.owned(sup).to_vec() {
                        if self.model.name(sibling) == Some(name.as_str()) {
                            push_supertype(&mut supers, elem, sibling);
                        }
                    }
                }
            }
        }
        // A usage has at most one `subject` and one `objective`, so the
        // one it writes stands for the one its type declares -- which is
        // what `objective { verify x :>> massRequirement; }` redefines a
        // member of. Nothing says so in the text; the roles do.
        if let Some(role) = self.model.member_role(elem) {
            if matches!(role, Role::Subject | Role::Objective) {
                let owners: Vec<ElementId> = self.model.owner(elem).into_iter().collect();
                for owner in owners {
                    for sup in self.supertypes_of(owner) {
                        for sibling in self.model.owned(sup).to_vec() {
                            if self.model.member_role(sibling) == Some(role) {
                                push_supertype(&mut supers, elem, sibling);
                            }
                        }
                    }
                }
            }
        }
        for path in self.implied_bases_of(elem) {
            // In the library: these are the standard library's own
            // names, and a model is free to declare a package called
            // `Requirements` of its own -- `SimpleVehicleModel` does --
            // which would otherwise stand in front of the library's and
            // leave the usage specializing nothing.
            if let Some(target) = self.library_type(elem, path) {
                if target != elem
                    && !supers.contains(&target)
                    && !reaches(&self.model, target, elem)
                {
                    supers.push(target);
                }
            }
        }
        self.in_progress.remove(&elem);
        self.begun.pop();
        if self.misses != cut {
            self.incomplete.insert(elem);
        }
        // A name this walk asked for was refused by the guard that
        // stops an import from resolving itself, so a supertype may be
        // missing from the list for no reason but the order things
        // were asked in. Kept for the reference under way and worked
        // out again for the next one.
        if self.blocked != refused {
            self.provisional.insert(elem);
        }
        self.supertypes.insert(elem, supers.clone());
        supers
    }
    /// The types a time slice or a snapshot has for being one, where it states
    /// none: those of what it is a portion of.
    ///
    /// "If it is declared in the body of an occurrence definition, then it
    /// represents a portion of the instances of the containing occurrence
    /// definition. If it is declared in the body of another occurrence usage,
    /// then it represents a portion of the instances of the definition(s) of
    /// that containing usage" (SysML 7.9.3). No constraint says so --
    /// `checkOccurrenceUsageSnapshotSpecialization` makes it an `Occurrence`
    /// and no more -- and the standard's own Annex A.13 redefines the `time` of
    /// an individual in a snapshot of a time slice of it.
    fn portioned(&mut self, elem: ElementId) -> Vec<ElementId> {
        if self.model.maybe(elem, "portionKind").is_none() || self.states_a_type(elem) {
            return Vec::new();
        }
        let Some(whole) = self.model.owner(elem) else {
            return Vec::new();
        };
        let kind = self.model.kind(whole);
        if kind.is_a(ElementKind::OccurrenceDefinition) {
            return vec![whole];
        }
        match kind.is_a(ElementKind::OccurrenceUsage) {
            true => self.definitions_of(whole),
            false => Vec::new(),
        }
    }
    /// Whether a usage is written with a typing, `: T`.
    fn states_a_type(&self, elem: ElementId) -> bool {
        let written = self.source.get(&elem);
        written.is_some_and(|it| {
            let parts = relationship_parts(it);
            parts.iter().any(|(part, _)| *part == SyntaxKind::TYPING)
        })
    }
    /// The definitions of a usage: the nearest up each way, through what it
    /// subsets and redefines.
    fn definitions_of(&mut self, usage: ElementId) -> Vec<ElementId> {
        let mut found = Vec::new();
        let mut open = self.supertypes_of(usage);
        let mut seen = HashSet::from([usage]);
        while let Some(general) = open.pop() {
            if !seen.insert(general) {
                continue;
            }
            match self.model.kind(general).is_a(ElementKind::Feature) {
                true => open.extend(self.supertypes_of(general)),
                false => found.push(general),
            }
        }
        found
    }
    /// What a feature redefines: what its declaration says, and for a
    /// parameter of a behaviour or a step what stands at its place.
    pub(crate) fn redefined_by(&mut self, elem: ElementId) -> Vec<ElementId> {
        if let Some(known) = self.redefined.get(&elem) {
            return known.clone();
        }
        // asked for again while it is being worked out: types that specialize
        // each other, and nothing is redefined by itself
        if self.begun.contains(&(Asked::Redefined, elem)) {
            self.leans_on(Asked::Redefined, elem);
            return Vec::new();
        }
        let (found, settled) = self.settled(|ws| {
            ws.begun.push((Asked::Redefined, elem));
            let found = ws.names_as_redefined(elem);
            ws.begun.pop();
            found
        });
        if settled {
            self.redefined.insert(elem, found.clone());
        }
        found
    }
    /// What `work` comes to, and whether that is the answer for good: it is
    /// not where it leaned on something begun before it and not finished, or
    /// on an import that was turned away.
    ///
    /// Kept at every depth and not at the outermost alone: worked out again
    /// wherever it is met, what a feature redefines costs as much as there
    /// are ways to it.
    pub(crate) fn settled<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> (T, bool) {
        let (at, refused) = (self.begun.len(), self.blocked);
        let outer = std::mem::replace(&mut self.leans, usize::MAX);
        let made = work(self);
        let mine = std::mem::replace(&mut self.leans, outer);
        if mine < at {
            self.leans = outer.min(mine);
        }
        (made, mine >= at && self.blocked == refused)
    }
    /// Say that something begun was asked for again, and had no answer yet.
    fn leans_on(&mut self, asked: Asked, elem: ElementId) {
        let at = self.begun.iter().position(|it| *it == (asked, elem));
        self.leans = self.leans.min(at.unwrap_or(0));
    }
    /// Forget what redefines what: something new does.
    pub(crate) fn forget_redefinitions(&mut self) {
        self.redefined.clear();
        self.stands_in.clear();
    }
    fn names_as_redefined(&mut self, elem: ElementId) -> Vec<ElementId> {
        let mut found = Vec::new();
        if let Some(node) = self.source.get(&elem).cloned() {
            let owner = self.model.owner(elem);
            let outer = std::mem::replace(&mut self.naming_redefined, owner);
            for (part, targets) in relationship_parts(&node) {
                if part != SyntaxKind::REDEFINITION {
                    continue;
                }
                for target in targets {
                    found.extend(self.resolve_from(elem, &target.segments));
                }
            }
            self.naming_redefined = outer;
        }
        // what the standard implies is in the model and in no text: the
        // trigger of a transition redefines `accepter`
        let implied = self.model.owned(elem).iter().copied();
        let implied = implied.filter(|&it| {
            self.model.kind(it) == ElementKind::Redefinition && self.model.flag(it, "isImplied")
        });
        found.extend(implied.filter_map(|it| self.model.redefined_feature(it)));
        let owner = self.model.owner(elem).filter(|&it| {
            let kind = self.model.kind(it);
            (kind.is_a(ElementKind::Behavior) || kind.is_a(ElementKind::Step))
                && !kind.is_a(ElementKind::InvocationExpression)
        });
        if let Some(owner) = owner.filter(|_| self.model.maybe(elem, "direction").is_some()) {
            found.extend(self.redefined_by_position(elem, owner));
        }
        found
    }
    /// What a parameter of `owner` redefines by where it stands.
    ///
    /// KerML's `checkFeatureParameterRedefinition`: "for each direct
    /// supertype of its `owningType` that is also a `Behavior` or `Step`, it
    /// must redefine the `parameter` at the same position, if any" -- the
    /// position counted over the owner's own directed features, the result
    /// left out. A supertype's `parameter`s are all of its directed
    /// features, the inherited ones as well as its own, as the prose says
    /// and as the pilot implementation reads it: the OCL beside it counts
    /// only the supertype's own, which leaves `action b : B { in y; }`
    /// redefining nothing where `B :> A` declares no parameter of its own
    /// and `A` declares `in x`. A result parameter redefines the result
    /// instead -- `checkFeatureResultRedefinition` -- whatever its position.
    fn redefined_by_position(&mut self, elem: ElementId, owner: ElementId) -> Vec<ElementId> {
        if self.model.member_role(elem) == Some(Role::Return) {
            return self.inherited_result(owner, elem).into_iter().collect();
        }
        // `elem` is a directed feature `owner` owns, so it is among them
        let at = self
            .owned_parameters(owner)
            .into_iter()
            .take_while(|&it| it != elem)
            .count();
        let mut found = Vec::new();
        for sup in self.supertypes_of(owner) {
            let kind = self.model.kind(sup);
            if !(kind.is_a(ElementKind::Behavior) || kind.is_a(ElementKind::Step)) {
                continue;
            }
            let parameters = self.parameters_in_order(sup, &mut vec![owner]);
            if let Some(&there) = parameters.get(at) {
                if there != elem && !found.contains(&there) {
                    found.push(there);
                }
            }
        }
        found
    }
    /// The directed features a type declares itself, in the order it
    /// declares them, its result parameter left out.
    fn owned_parameters(&self, ty: ElementId) -> Vec<ElementId> {
        self.model
            .owned(ty)
            .iter()
            .copied()
            .filter(|&it| {
                self.model.maybe(it, "direction").is_some()
                    && self.model.member_role(it) != Some(Role::Return)
            })
            .collect()
    }
    /// Every directed feature a type has, in order: its own first, then
    /// those of each of its supertypes in turn, less the ones its own
    /// stand in the place of. The result parameter is left out, as
    /// `checkFeatureParameterRedefinition` leaves it out.
    fn parameters_in_order(&mut self, ty: ElementId, seen: &mut Vec<ElementId>) -> Vec<ElementId> {
        let mut parameters = self.owned_parameters(ty);
        if seen.contains(&ty) {
            return parameters;
        }
        seen.push(ty);
        let mut replaced = Vec::new();
        for own in parameters.clone() {
            replaced.extend(self.supertypes_of(own));
        }
        for sup in self.supertypes_of(ty) {
            for inherited in self.parameters_in_order(sup, seen) {
                if !parameters.contains(&inherited) && !replaced.contains(&inherited) {
                    parameters.push(inherited);
                }
            }
        }
        parameters
    }
    /// What the semantic metadata annotating an element makes it specialize.
    ///
    /// `checkMetadataFeatureSemanticSpecialization`: a metadata feature whose
    /// metaclass has a `baseType` annotates a type that must specialize it,
    /// written either as a keyword in front of the declaration or as a member
    /// of its body. The base is taken as the standard maps it: a classifier
    /// annotated with a feature base specializes the *types* of that feature,
    /// since a classifier subsets nothing; the other three pairings take the
    /// base as it is.
    pub(crate) fn semantic_bases_of(&mut self, elem: ElementId) -> Vec<ElementId> {
        let Some(node) = self.source.get(&elem).cloned() else {
            return Vec::new();
        };
        let mut annotations: Vec<(ElementId, Vec<String>)> = prefix_metadata_segments(&node)
            .into_iter()
            .map(|segments| (elem, segments))
            .collect();
        for child in self.model.owned(elem).to_vec() {
            if !self.model.kind(child).is_a(ElementKind::MetadataFeature) {
                continue;
            }
            if let Some(target) = self.source.get(&child).and_then(metadata_target) {
                annotations.push((child, target.segments));
            }
        }
        let a_classifier = self.model.kind(elem).is_a(ElementKind::Classifier);
        let mut bases = Vec::new();
        for (from, segments) in annotations {
            let Some(meta_def) = self.resolve_from(from, &segments) else {
                continue;
            };
            for base in self.semantic_bases(meta_def) {
                let a_feature = self.model.kind(base).is_a(ElementKind::Feature);
                if a_classifier && a_feature {
                    let types = self.supertypes_of(base);
                    bases.extend(
                        types
                            .into_iter()
                            .filter(|&it| self.model.kind(it).is_a(ElementKind::Classifier)),
                    );
                } else {
                    bases.push(base);
                }
            }
        }
        bases
    }
    /// What a feature's value makes it subset.
    ///
    /// `checkFeatureValuationSpecialization`: a feature with a value that is
    /// not a default, no direction and no specialization of its own subsets
    /// the result of the expression it is bound to. That result has nothing to
    /// say for itself until the expression tree has been walked, and a name
    /// written after the feature -- `feature c = b.c;` -- is looked up before
    /// then, so what the value comes to is read off its text here.
    fn valued_by(&mut self, elem: ElementId, node: &SyntaxNode) -> Option<ElementId> {
        if !self.model.kind(elem).is_a(ElementKind::Feature)
            || self.model.maybe(elem, "direction").is_some()
            || !relationship_parts(node).is_empty()
        {
            return None;
        }
        // What a value is the model says: `ValuePart : Feature =
        // ownedRelationship += FeatureValue` (KerML 8.2.5.10). An `=` also
        // stands before the second end of a binding, and a `:=` before what
        // an assignment hands over; neither is a value of the element that
        // writes it, and it has none.
        let valued = self
            .model
            .owned(elem)
            .iter()
            .copied()
            .find(|&it| self.model.kind(it) == ElementKind::FeatureValue)?;
        if self.model.flag(valued, "isDefault") {
            return None;
        }
        let value = node.children().find(|it| it.kind() == SyntaxKind::VALUE)?;
        let written = value.children().find(|it| it.kind() != SyntaxKind::BODY)?;
        self.comes_to(elem, &written)
    }
    /// The feature an expression comes to, where its text says which.
    ///
    /// A name comes to what it names; `a#(1).b` chains `b` from what `a#(1)`
    /// comes to; and `a#(1)` is one of the `a`s, unless `a` is a collection,
    /// whose `#` picks an element out of it. Anything else comes to nothing a
    /// name could be looked up in.
    fn comes_to(&mut self, elem: ElementId, written: &SyntaxNode) -> Option<ElementId> {
        let found = match written.kind() {
            SyntaxKind::NAME_REF => self.resolve_operand(elem, &operand_segments(written)),
            SyntaxKind::PATH_EXPR if is_name_chain(written) => {
                self.resolve_operand(elem, &operand_segments(written))
            }
            SyntaxKind::PATH_EXPR => {
                let head = written.children().next()?;
                let name = written
                    .children_with_tokens()
                    .filter_map(|it| it.into_token())
                    .filter(|it| {
                        matches!(it.kind(), SyntaxKind::IDENT | SyntaxKind::UNRESTRICTED_NAME)
                    })
                    .last()?;
                let from = self.comes_to(elem, &head)?;
                let name = sysml_syntax::unquote(name.text());
                self.lookup(from, &name, Reach::all(Access::External))
            }
            SyntaxKind::INDEX_EXPR => {
                let sequence = written.children().next()?;
                let from = self.comes_to(elem, &sequence)?;
                let collection = self.named_globally("Collections::Collection");
                match collection {
                    Some(collection) if self.reaches(from, collection) => None,
                    _ => Some(from),
                }
            }
            _ => None,
        }?;
        self.model
            .kind(found)
            .is_a(ElementKind::Feature)
            .then_some(found)
    }
    /// The base type referenced by a SemanticMetadata definition's
    /// `:>> baseType = <ref> meta ...` member, if any.
    fn semantic_bases(&mut self, meta_def: ElementId) -> Vec<ElementId> {
        if let Some(cached) = self.semantic_bases.get(&meta_def) {
            return cached.clone();
        }
        if !self.in_progress.insert(meta_def) {
            return Vec::new();
        }
        let cut = self.misses;
        let refused = self.blocked;
        let mut found = Vec::new();
        for child in self.model.owned(meta_def).to_vec() {
            if !self.member_name_matches(child, "baseType") {
                continue;
            }
            // `= if p ? A meta T else B meta T` names two bases, and
            // which one a given element gets is decided by an expression
            // this resolver does not evaluate. Both are taken: a name
            // that either of them declares is one the model can mean.
            let operands: Vec<SyntaxNode> = self
                .source
                .get(&child)
                .cloned()
                .into_iter()
                .flat_map(|node| node.children())
                .filter(|c| c.kind() == SyntaxKind::VALUE)
                .flat_map(|value| value.descendants())
                .filter(|c| matches!(c.kind(), SyntaxKind::NAME_REF | SyntaxKind::PATH_EXPR))
                .collect();
            for operand in operands {
                let segments = operand_segments(&operand);
                if segments.is_empty() {
                    continue;
                }
                found.extend(self.resolve_from(child, &segments));
            }
            break;
        }
        self.in_progress.remove(&meta_def);
        if self.misses != cut {
            self.incomplete.insert(meta_def);
        }
        if self.blocked != refused {
            self.provisional.insert(meta_def);
        }
        self.semantic_bases.insert(meta_def, found.clone());
        found
    }
}
