//! The names written inside an expression.
//!
//! The model keeps an expression as the text its author wrote rather than
//! as a tree of elements, so the names in a constraint body, in the result
//! of a `calc` and after an `=` are read off the syntax and looked up from
//! the element the expression belongs to -- the scope the language gives
//! them. Working it out is a pass of its own: what an invocation hands its
//! arguments to, what a chain steps through, what a cast casts to.

use std::collections::HashSet;

use sysml_model::{ElementId, ElementKind, Value};
use sysml_syntax::{SyntaxKind, SyntaxNode};

use crate::lookup::Reach;
use crate::syntax::*;
use crate::{Access, ResolveStats, Workspace};

impl Workspace {
    /// What each expression in the tree refers to, and what it invokes.
    ///
    /// A feature reference names a feature; an invocation names the function
    /// it hands its arguments to, which an operator names through the
    /// specification's operator table. Both are held on a `Membership` the
    /// builder stands there ahead of everything else, since
    /// `instantiatedType()` and `referent` each read the first one.
    pub(crate) fn resolve_expression_tree(
        &mut self,
        asked: &[ElementId],
        stats: &mut ResolveStats,
    ) {
        // Only what was asked for. Walking a name before the file it is
        // written in has been resolved settles what the walk found into
        // the caches this workspace keeps, and the answer a later pass
        // gets is then the one from before that file was there.
        let asked: HashSet<ElementId> = asked.iter().copied().collect();
        // What the expression builder made, and only that: a
        // `RequirementUsage` is a kind of `BooleanExpression` in SysML,
        // and reading one as an invocation hands its subject over as an
        // argument of something it never invoked.
        let expressions: Vec<(ElementId, SyntaxNode)> = self
            .expressions
            .clone()
            .into_iter()
            .filter(|elem| asked.contains(elem))
            .filter_map(|elem| {
                let written = self.source.get(&elem);
                let written = written.or_else(|| self.types_named.get(&elem))?;
                Some((elem, written.clone()))
            })
            .collect();
        for (elem, node) in expressions {
            if self.model.kind(elem) == ElementKind::Membership {
                self.chains_to(elem, &node, stats);
                continue;
            }
            // `x istype T` names the type it asks about by a feature
            // typed by it
            if self.model.kind(elem) == ElementKind::Feature {
                self.names_what_it_asks_about(elem, &node, stats);
                continue;
            }
            if self.model.kind(elem) == ElementKind::FeatureReferenceExpression {
                self.refers_where_it_is_written(elem);
                continue;
            }
            self.chains_by_name(elem);
            // `P meta T` names the element `P` is, whatever it is
            if self.model.kind(elem) == ElementKind::MetadataAccessExpression
                && node.kind() != SyntaxKind::METADATA_ACCESS_EXPR
            {
                self.names_the_element(elem, &node);
                continue;
            }
            // `a#(1)` comes to one of the `a`s, whatever function the
            // `#` invokes -- and the argument it indexes is read before
            // the function is, since the rule holds where no library
            // is loaded to name one.
            if self.model.kind(elem) == ElementKind::IndexExpression {
                self.comes_to_one_of_what_it_indexes(elem);
            }
            let triggered = match self.model.maybe(elem, "kind") {
                Some(Value::EnumLit(kind)) => triggered_function(kind),
                _ => None,
            };
            let found = match (
                self.model.maybe(elem, "operator").and_then(Value::as_str),
                triggered,
            ) {
                (Some(operator), _) => {
                    invoked_function(operator).and_then(|it| self.named_globally(it))
                }
                (None, Some(named)) => self.named_globally(named),
                // `F(x)`, `new W()` and `xs->f()` name what they invoke,
                // and a name is a reference whether or not it resolves:
                // `new Nope()` was a model that resolved
                (None, None) => {
                    // the name in front of the arguments, where it is not
                    // counted with the names of the expression
                    let (segments, range, uncounted) = match invoked_through_arrow(&node) {
                        // what `xs->f()` invokes is looked up with the
                        // names of the expression it is written in
                        Some(named) => (named, node.text_range(), None),
                        None => {
                            // `F(x)` writes `F` where the names of the
                            // expression are looked up already
                            let callee = invoked_by_name(&node);
                            let mut chains = Vec::new();
                            name_chains(&node, &mut chains);
                            let segments =
                                callee.as_ref().map(operand_segments).unwrap_or_default();
                            let range = callee
                                .as_ref()
                                .map_or(node.text_range(), |it| it.text_range());
                            let uncounted = callee.filter(|it| !chains.contains(it));
                            (segments, range, uncounted)
                        }
                    };
                    let said = invoked_by_name(&node)
                        .filter(|_| invoked_through_arrow(&node).is_none())
                        .and_then(|it| self.said_of(elem, &it)?.pop());
                    let arrow = node.kind() == SyntaxKind::ARROW_EXPR;
                    let found = match said {
                        Some(said) => Some(said),
                        None if arrow => self.behind_an_arrow(elem, &segments),
                        None => self.resolve_operand(elem, &segments),
                    };
                    if let Some(callee) = uncounted.filter(|_| !segments.is_empty()) {
                        let file = self.file_of(elem);
                        match found {
                            // recorded as well as counted: a rename that
                            // does not know `new A()` names `A` leaves it
                            // naming nothing
                            Some(target) => {
                                stats.resolved += 1;
                                // only a name written in front of the
                                // arguments is counted here
                                let at = operand_ranges(&callee);
                                let name_range = last_name_range(&callee);
                                self.record(elem, file, range, name_range, &at, target);
                            }
                            None => self.record_miss(file, range, &segments, stats),
                        }
                    }
                    found
                }
            };
            let Some(target) = found else {
                continue;
            };
            // `x hastype T` owns a membership too, and it names `T`: the
            // function the operator invokes is never what that one holds,
            // and written there when `T` did not resolve, a misspelt type
            // was a test against the library's `hastype` itself
            let asks_about_a_type = matches!(
                self.model.maybe(elem, "operator").and_then(Value::as_str),
                Some("istype" | "hastype" | "as" | "meta" | "@" | "@@")
            );
            // Nor is it what `a.b` owns one for: that is `b`, and the
            // function is the `'.'` of every chain
            let chains = self.model.kind(elem) == ElementKind::FeatureChainExpression;
            let standing = self
                .model
                .owned(elem)
                .iter()
                .copied()
                .filter(|_| !asks_about_a_type && !chains)
                .find(|&child| self.model.kind(child) == ElementKind::Membership);
            if let Some(membership) = standing {
                self.try_set(membership, "memberElement", Value::Ref(target));
            }
            // or the chain it owns, `a.f(x)`: each step looked up with what is
            // in front of it. Behind an arrow it stands after the first argument
            let chain = self.model.owned(elem).iter().copied().find(|&it| {
                self.model.kind(it) == ElementKind::Feature
                    && self.model.owning_member(it)
                    && standing.is_none()
                    && !asks_about_a_type
                    && !chains
            });
            // behind an arrow the path is written in the expression itself
            let callee = self.source.get(&elem).and_then(|it| match it.kind() {
                SyntaxKind::ARROW_EXPR => Some(it.clone()),
                _ => invoked_by_name(it),
            });
            if let Some((chain, callee)) = chain.zip(callee) {
                let (segments, steps) = (operand_segments(&callee), operand_chain_steps(&callee));
                let reached = self.chain_steps(elem, &segments, &steps);
                self.try_set(chain, "chainingFeature", Value::RefList(reached.clone()));
                self.chainings(chain, reached);
                // it has what the last step has: `Feature::supertypes`
                self.supertypes.remove(&chain);
                self.supertypes.remove(&elem);
            }
            // `private calc getElapsedUtcTime { ... }` names no type,
            // and `validateInvocationExpressionInstantiatedType` holds
            // what invokes it to invoking something typed by a
            // behaviour. The notation writes that type nowhere.
            self.materialize_implied_for(target);
            self.hands_over_what_it_takes(elem, target, stats);
            if self.model.kind(elem) == ElementKind::ConstructorExpression {
                self.sets_what_it_names(elem, target, stats);
            }
            self.comes_to_what_it_invokes(elem, target);
        }
    }
    /// What a feature reference refers to, looked up where it is
    /// written -- unless that is settled already.
    fn refers_where_it_is_written(&mut self, reference: ElementId) {
        if self.model.maybe(reference, "referent").is_some() {
            return;
        }
        let written = self.source.get(&reference).cloned();
        let segments = written.as_ref().map(operand_segments).unwrap_or_default();
        let said = written.and_then(|it| self.said_of(reference, &it)?.pop());
        let Some(target) = said.or_else(|| self.resolve_operand(reference, &segments)) else {
            return;
        };
        // `xs->reduce '+'` hands over an expression typed by the function
        // it names, which is the feature the reference refers to
        let handed = self
            .model
            .owned(reference)
            .iter()
            .copied()
            .find(|&child| self.model.kind(child) == ElementKind::Expression);
        if let Some(handed) = handed {
            self.reify(handed, false, SyntaxKind::TYPING, target);
            self.try_set(reference, "referent", Value::Ref(handed));
            return;
        }
        self.refers_to(reference, target);
    }
    /// What `a.b.c` chains to: the steps after the first, each looked up
    /// with the whole of what is in front of it. `a` is a reference of its
    /// own, and the names were recorded with those of the expression this
    /// is in. Does nothing for a chain from anything but a name.
    fn chains_by_name(&mut self, chain: ElementId) {
        let Some(node) = self
            .source
            .get(&chain)
            .filter(|_| self.model.kind(chain) == ElementKind::FeatureChainExpression)
            .filter(|it| sysml_syntax::is_name_chain(it))
            .cloned()
        else {
            return;
        };
        let (segments, steps) = (operand_segments(&node), operand_chain_steps(&node));
        let said = self.said_of(chain, &node);
        let target = said.as_ref().and_then(|it| it.last().copied());
        let Some(target) = target.or_else(|| self.resolve_operand(chain, &segments)) else {
            return;
        };
        let target = self.feature_meant(target, segments.last().map(String::as_str));
        let reached = match said.filter(|it| it.len() == segments.len()) {
            Some(said) => steps.iter().map(|&depth| said[depth - 1]).collect(),
            None => self.chain_steps(chain, &segments, &steps),
        };
        self.leads_through(chain, &reached[1.min(reached.len())..], target);
        if let Some(result) = self.hands_back(chain) {
            self.reified(
                result,
                ElementKind::Subsetting,
                &[
                    ("subsettingFeature", Value::Ref(result)),
                    ("subsettedFeature", Value::Ref(target)),
                    ("isImplied", Value::Bool(true)),
                ],
            );
            self.model
                .set(result, "isImpliedIncluded", Value::Bool(true));
            self.supertypes.remove(&result);
        }
    }
    /// Fill in what the builder stood under `holder` for a name to lead to:
    /// the one feature, or the chain of those it goes through.
    pub(crate) fn leads_through(
        &mut self,
        holder: ElementId,
        steps: &[ElementId],
        target: ElementId,
    ) {
        let owned = self.model.owned(holder).to_vec();
        for child in owned {
            if self.model.kind(child) == ElementKind::Membership {
                self.try_set(child, "memberElement", Value::Ref(target));
                return;
            }
            if self.model.kind(child) == ElementKind::Feature && self.model.owning_member(child) {
                self.try_set(child, "chainingFeature", Value::RefList(steps.to_vec()));
                self.chainings(child, steps.to_vec());
                return;
            }
        }
    }
    /// The element a name in front of `meta` or `@@` is the name of.
    fn names_the_element(&mut self, access: ElementId, node: &SyntaxNode) {
        let said = self.said_of(access, node).and_then(|mut it| it.pop());
        let Some(target) = said.or_else(|| self.resolve_operand(access, &operand_segments(node)))
        else {
            return;
        };
        let owned = self.model.owned(access).iter().copied();
        let named = owned
            .into_iter()
            .find(|&child| self.model.kind(child) == ElementKind::Membership);
        if let Some(named) = named {
            self.try_set(named, "memberElement", Value::Ref(target));
        }
    }
    /// What an index expression comes to.
    ///
    /// `checkIndexExpressionResultSpecialization`: the result of `a#(1)`
    /// subsets the result of `a`.
    fn comes_to_one_of_what_it_indexes(&mut self, index: ElementId) {
        let Some((mine, theirs)) = self.indexes(index) else {
            return;
        };
        self.reified(
            mine,
            ElementKind::Subsetting,
            &[
                ("subsettingFeature", Value::Ref(mine)),
                ("subsettedFeature", Value::Ref(theirs)),
                ("isImplied", Value::Bool(true)),
            ],
        );
        self.model.set(mine, "isImpliedIncluded", Value::Bool(true));
        // what it specializes was worked out before this was written
        self.supertypes.remove(&mine);
    }
    /// The result of an index expression and the result of what it
    /// indexes -- or nothing, where that is a collection: `#` on a
    /// `Collections::Array` picks an element out of it, which is not an
    /// array. Whether it is one is known once `a` has been looked up,
    /// and the builder stands the expression in front of its argument,
    /// so the argument is looked up here rather than waited for.
    fn indexes(&mut self, index: ElementId) -> Option<(ElementId, ElementId)> {
        let argument = self.takes(index).into_iter().next()?;
        let sequence = self
            .model
            .owned(argument)
            .iter()
            .copied()
            .find(|&it| self.model.kind(it) == ElementKind::FeatureValue)
            .and_then(|it| self.model.maybe(it, "value").and_then(Value::as_id))?;
        if self.model.kind(sequence) == ElementKind::FeatureReferenceExpression {
            self.refers_where_it_is_written(sequence);
        }
        self.chains_by_name(sequence);
        let theirs = self.hands_back(sequence)?;
        let collection = self.named_globally("Collections::Collection");
        if collection.is_some_and(|it| self.reaches(theirs, it)) {
            return None;
        }
        Some((self.hands_back(index)?, theirs))
    }
    /// The type a classification operator asks about.
    ///
    /// `x istype T` hands over `x` and names `T` by a feature typed by it,
    /// and `x as T` by what it comes to.
    fn names_what_it_asks_about(
        &mut self,
        reference: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let segments = operand_segments(node);
        // `all T` writes the type as an operand, which the names of the
        // expression already looked up; `xs istype T` writes it as a type
        // reference, which nothing else reads
        let counted = matches!(node.kind(), SyntaxKind::NAME_REF | SyntaxKind::PATH_EXPR);
        let found = self.resolve_operand(reference, &segments);
        if !counted {
            match found {
                Some(target) => {
                    stats.resolved += 1;
                    let file = self.file_of(reference);
                    let at = operand_ranges(node);
                    self.record(
                        reference,
                        file,
                        node.text_range(),
                        last_name_range(node),
                        &at,
                        target,
                    );
                }
                // `xs istype Nope` asks about nothing
                None => {
                    let file = self.file_of(reference);
                    self.record_miss(file, node.text_range(), &segments, stats);
                }
            }
        }
        let Some(target) = found else {
            return;
        };
        let typing = self.reify(reference, false, SyntaxKind::TYPING, target);
        self.stands_at.insert(typing, node.text_range().start());
        // what a cast comes to was worked out before this was written
        self.supertypes.remove(&reference);
    }
    /// The feature a chain expression chains to.
    ///
    /// "If the membershipOwningNamespace is a FeatureChainExpression, then the
    /// local Namespace is the result parameter of the argument Expression":
    /// `(that as SpatialItem).localClock` reads `localClock` from what `that
    /// as SpatialItem` comes to, which for a cast is the type it casts to.
    fn chains_to(
        &mut self,
        membership: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) -> Option<()> {
        let mut segments = operand_segments(node);
        let Some(owner) = self.model.owner(membership) else {
            // a membership nothing chains from: what it names is not found
            let file = self.file_of(membership);
            self.record_miss(file, node.text_range(), &segments, stats);
            return None;
        };
        let name = segments.pop()?;
        let held: Vec<ElementId> = self
            .takes(owner)
            .into_iter()
            .filter_map(|argument| {
                self.model
                    .owned(argument)
                    .iter()
                    .copied()
                    .find(|&it| self.model.kind(it) == ElementKind::FeatureValue)
                    .and_then(|it| self.model.maybe(it, "value").and_then(Value::as_id))
            })
            .collect();
        let mut scopes = Vec::new();
        for expression in held {
            // a cast names the type it casts to outright
            scopes.extend(
                self.model
                    .owned(expression)
                    .iter()
                    .copied()
                    .filter(|&it| self.model.kind(it) == ElementKind::Membership)
                    .filter_map(|it| self.model.get(it, "memberElement").and_then(Value::as_id))
                    .collect::<Vec<_>>(),
            );
            if let Some(result) = self.hands_back(expression) {
                scopes.extend(self.supertypes_of(result));
            }
        }
        // where what the chain starts from is known and none of it has
        // the name, the name is missing like any other: `A().nope`
        let known = !scopes.is_empty();
        for scope in scopes {
            // a chain chains to a feature: `targetFeature` is null where
            // what the name reaches is not one, which is what the
            // derivation's own `oclIsKindOf(Feature)` guard says
            let found = self
                .lookup(scope, &name, Reach::all(Access::External))
                .filter(|&it| self.model.kind(it).is_a(ElementKind::Feature));
            if let Some(target) = found {
                // a name like any other, which a rename has to follow:
                // `A().y`, `c#(1).count`, `(as T).level`
                stats.resolved += 1;
                let file = self.file_of(membership);
                let name_range = last_name_range(node);
                self.record(
                    membership,
                    file,
                    name_range,
                    name_range,
                    &[name_range],
                    target,
                );
                self.try_set(membership, "memberElement", Value::Ref(target));
                // `checkFeatureChainExpressionResultSpecialization` --
                // what a chain comes to is what it chains to
                if let Some(result) = self.hands_back(owner) {
                    self.reified(
                        result,
                        ElementKind::Subsetting,
                        &[
                            ("subsettingFeature", Value::Ref(result)),
                            ("subsettedFeature", Value::Ref(target)),
                            ("isImplied", Value::Bool(true)),
                        ],
                    );
                    self.model
                        .set(result, "isImpliedIncluded", Value::Bool(true));
                    self.supertypes.remove(&result);
                }
                return Some(());
            }
        }
        if known {
            let file = self.file_of(membership);
            let name_range = last_name_range(node);
            self.record_miss(file, name_range, &[name], stats);
        }
        Some(())
    }
    /// Each argument redefines the parameter it is handed to.
    ///
    /// `deriveInvocationExpressionArgument` reads an argument back as "the
    /// owned feature that redefines this input, and the value it holds", and
    /// `validateInvocationExpressionParameterRedefinition` holds every
    /// argument to redefining exactly one. The notation names none of them, so
    /// the order is what says which is which.
    fn hands_over_what_it_takes(
        &mut self,
        invocation: ElementId,
        function: ElementId,
        stats: &mut ResolveStats,
    ) {
        let taken = self.taken_by(function, &mut Vec::new());
        let handed = self.takes(invocation);
        // An argument that names the parameter it is for says which one
        // it redefines; where none of them do, the order says it.
        let named: Vec<Option<ElementId>> = handed
            .iter()
            .map(|&argument| self.names_a_parameter(argument, function, stats))
            .collect();
        let says_which = named.iter().all(Option::is_some);
        let pairs: Vec<(ElementId, ElementId)> = match says_which {
            true => handed
                .iter()
                .copied()
                .zip(named.into_iter().flatten())
                .collect(),
            // `filter @Safety;` writes the type alone, which is still what
            // the second parameter takes
            false => match handed[..] {
                [asked] if self.types_named.contains_key(&asked) => {
                    taken.last().map(|&it| (asked, it)).into_iter().collect()
                }
                _ => handed.into_iter().zip(taken).collect(),
            },
        };
        for (argument, input) in pairs {
            let redefinition = self.reified(
                argument,
                ElementKind::Redefinition,
                &[
                    ("redefiningFeature", Value::Ref(argument)),
                    ("redefinedFeature", Value::Ref(input)),
                ],
            );
            // `NamedArgument : Feature = ownedRelationship +=
            // ParameterRedefinition '=' ...`: a name is the author's, and
            // only the order of what is handed is left to be inferred
            match says_which {
                true => self.model.order_owned(argument, |it| it != redefinition),
                false => {
                    self.model.set(redefinition, "isImplied", Value::Bool(true));
                    self.model
                        .set(argument, "isImpliedIncluded", Value::Bool(true));
                }
            }
            // what it specializes was worked out before this was written
            self.supertypes.remove(&argument);
        }
    }
    /// What `new A(y = 1)` gives the `A` it constructs a value for.
    ///
    /// A constructor hands its arguments to the result it constructs, and
    /// an argument that names a feature of the type is a value for that
    /// one: it redefines it, as a named argument to a function redefines
    /// the parameter it names.
    fn sets_what_it_names(
        &mut self,
        constructor: ElementId,
        constructed: ElementId,
        stats: &mut ResolveStats,
    ) -> Option<()> {
        let result = self.hands_back(constructor)?;
        for argument in self.model.owned(result).to_vec() {
            let Some(feature) = self.names_a_parameter(argument, constructed, stats) else {
                continue;
            };
            let redefinition = self.reified(
                argument,
                ElementKind::Redefinition,
                &[
                    ("redefiningFeature", Value::Ref(argument)),
                    ("redefinedFeature", Value::Ref(feature)),
                ],
            );
            self.model.order_owned(argument, |it| it != redefinition);
            self.supertypes.remove(&argument);
        }
        Some(())
    }
    /// An invocation comes to what the function it invokes hands back.
    ///
    /// The result an invocation owns redefines the function's own: `@Safety`
    /// is a boolean because `BaseFunctions::'@'` returns one, and nothing else
    /// in the model says so.
    ///
    /// `checkInvocationExpressionSpecialization` has the invocation specialize
    /// the function outright. Read that way it inherits the function's
    /// parameters too, and every constraint counting what an invocation is
    /// handed counts those beside them -- which the standard removes as
    /// redefined and this model does not.
    fn comes_to_what_it_invokes(&mut self, invocation: ElementId, function: ElementId) {
        // The builder gives every invocation this parameter. One without it
        // is refused by `validateExpressionResultParameterMembership`, the
        // standard's own word for it, and comes to nothing here.
        let Some(mine) = self.hands_back(invocation) else {
            return;
        };
        // `checkInvocationExpressionBehaviorResultSpecialization` --
        // where what is invoked is no function, what the invocation
        // comes to is the thing itself: `new A(...)` comes to an `A`,
        // and a classifier hands nothing back for the result to
        // redefine.
        //
        // A feature may be invoked as well, and what types it says whether it
        // is a function: `constraint c` is by its metaclass, and `:>> c` by
        // what it redefines.
        let a_function = self.is_a_function(function, &mut Vec::new());
        if !a_function {
            self.reified(
                mine,
                ElementKind::FeatureTyping,
                &[
                    ("typedFeature", Value::Ref(mine)),
                    ("type", Value::Ref(function)),
                    ("isImplied", Value::Bool(true)),
                ],
            );
            self.model.set(mine, "isImpliedIncluded", Value::Bool(true));
            self.supertypes.remove(&mine);
            return;
        }
        let Some(theirs) = self.handed_back_by(function, &mut Vec::new()) else {
            return;
        };
        self.reified(
            mine,
            ElementKind::Redefinition,
            &[
                ("redefiningFeature", Value::Ref(mine)),
                ("redefinedFeature", Value::Ref(theirs)),
                ("isImplied", Value::Bool(true)),
            ],
        );
        self.model.set(mine, "isImpliedIncluded", Value::Bool(true));
        // what it specializes was worked out before this was written
        self.supertypes.remove(&mine);
    }
    /// Whether what is invoked is a function, or a feature that is typed by one
    /// or specializes one that is.
    fn is_a_function(&mut self, of: ElementId, seen: &mut Vec<ElementId>) -> bool {
        let kind = self.model.kind(of);
        if kind.is_a(ElementKind::Function) || kind.is_a(ElementKind::Expression) {
            return true;
        }
        if seen.contains(&of) {
            return false;
        }
        seen.push(of);
        let above = self.supertypes_of(of);
        above.into_iter().any(|up| self.is_a_function(up, seen))
    }
    /// The parameter something hands its value back through.
    fn hands_back(&self, of: ElementId) -> Option<ElementId> {
        self.model
            .owned(of)
            .iter()
            .copied()
            .find(|&it| self.model.maybe(it, "direction") == Some(&Value::EnumLit("out")))
    }
    /// The one a function hands back, its own or the one it inherits.
    fn handed_back_by(
        &mut self,
        function: ElementId,
        seen: &mut Vec<ElementId>,
    ) -> Option<ElementId> {
        if seen.contains(&function) {
            return None;
        }
        seen.push(function);
        if let Some(own) = self.hands_back(function) {
            return Some(own);
        }
        for up in self.supertypes_of(function) {
            if let Some(found) = self.handed_back_by(up, seen) {
                return Some(found);
            }
        }
        None
    }
    /// The parameter an argument names itself for, where it names one.
    ///
    /// The name is a reference like any other: `F(q = 1)` names the `q`
    /// of `F`, a rename of it has to reach the argument, and `F(nope =
    /// 1)` names nothing `F` takes.
    fn names_a_parameter(
        &mut self,
        argument: ElementId,
        function: ElementId,
        stats: &mut ResolveStats,
    ) -> Option<ElementId> {
        let node = self.source.get(&argument)?.clone();
        let name = operand_segments(&node).pop()?;
        let file = self.file_of(argument);
        let range = node.text_range();
        let found = self.lookup(function, &name, Reach::all(Access::Internal));
        match found {
            Some(parameter) => {
                stats.resolved += 1;
                self.record(argument, file, range, range, &[range], parameter);
            }
            None => self.record_miss(file, range, &[name], stats),
        }
        found
    }
    /// What something is handed, in the order it is handed them.
    fn takes(&self, of: ElementId) -> Vec<ElementId> {
        self.model
            .owned(of)
            .iter()
            .copied()
            .filter(|&it| {
                matches!(
                    self.model.maybe(it, "direction"),
                    Some(Value::EnumLit("in") | Value::EnumLit("inout"))
                )
            })
            .collect()
    }
    /// What a function takes, its own or the ones it inherits.
    ///
    /// `calc getOutput` is a usage, and the parameters it is invoked
    /// with are declared on the calculation that defines it. Read off
    /// the usage alone there are none, and every argument then redefines
    /// nothing.
    fn taken_by(&mut self, function: ElementId, seen: &mut Vec<ElementId>) -> Vec<ElementId> {
        if seen.contains(&function) {
            return Vec::new();
        }
        seen.push(function);
        let own = self.takes(function);
        if !own.is_empty() {
            return own;
        }
        for up in self.supertypes_of(function) {
            let taken = self.taken_by(up, seen);
            if !taken.is_empty() {
                return taken;
            }
        }
        Vec::new()
    }
    /// Resolve every name written in an expression, from `owner`.
    ///
    /// The model keeps an expression as the text the author wrote, so the
    /// names in it are read off the syntax and looked up from the element it
    /// belongs to. That is the scope the language gives them: the constraint
    /// of a requirement sees the requirement's subject, the result of a `calc`
    /// its parameters.
    pub(crate) fn resolve_expression(
        &mut self,
        owner: ElementId,
        expr: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let file = self.file_of(owner);
        let mut chains = Vec::new();
        name_chains(expr, &mut chains);
        for chain in chains {
            // `{in i; private attribute a = v#(i); a > 0}` declares `a` as
            // an element of its own, whose value is read with it
            if self.declared_in_a_body(file, &chain, expr) {
                continue;
            }
            let segments = operand_segments(&chain);
            // a parameter of a body expression the name is written in:
            // `{ in x; x > 0 }` names its own `x`
            let from = segments
                .first()
                .and_then(|first| self.body_parameter(file, &chain, expr, first))
                .unwrap_or(owner);
            let at = operand_ranges(&chain);
            let range = chain.text_range();
            let Some(&name_range) = at.last() else {
                // a chain without a name in it: the name is missing
                self.record_miss(file, range, &segments, stats);
                continue;
            };
            // `member meta M` names an element, and by a `Membership` of the
            // expression itself: its local namespace is that expression, so
            // the feature that has the value comes first on the way out, with
            // all it has from its type (KerML 8.2.3.5.2)
            let found = match before_a_meta_cast(&chain) {
                true => self.resolve_outward(from, &segments),
                false => {
                    self.in_value = true;
                    self.resolve_operand(from, &segments)
                }
            };
            match found {
                Some(target) => {
                    stats.resolved += 1;
                    self.record(owner, file, range, name_range, &at, target);
                    // where the whole expression is that one name, the
                    // model reified it as a reference to a feature and
                    // this is the feature
                    if chain == *expr {
                        if let Some(reference) = self.reference_expression(owner) {
                            self.refers_to(reference, target);
                        }
                    }
                }
                None => {
                    self.record_miss(file, range, &segments, stats);
                }
            }
        }
        self.resolve_arrows(owner, expr, stats);
    }
    /// The usage a `perform`/`exhibit`/`include`/... or an `entry`/`do`/
    /// `exit` adapts, when it names one rather than declaring it: the
    /// reference is what the usage is *about*, and without it the model
    /// says only that something is performed.
    ///
    /// `satisfy r by p;` and `verify r;` have resolvers of their own that
    /// record the same operand; recording it here too would give a rename
    /// two edits over one name. They are also why a miss was once left
    /// unreported here -- `satisfy requirement x by that` declares `x` --
    /// and with them handled elsewhere, a name that resolves to nothing is
    /// reported like any other: `perform nope;` passed as a model that
    /// performs something.
    pub(crate) fn resolve_adapted(
        &mut self,
        id: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let Some(operand) = crate::syntax::adapter_target(node) else {
            return;
        };
        let file = self.file_of(id);
        let segments = operand_segments(&operand);
        let range = operand.text_range();
        match self.resolve_from(id, &segments) {
            Some(target) => {
                stats.resolved += 1;
                let name_range = crate::syntax::last_name_range(&operand);
                self.record(
                    id,
                    file,
                    range,
                    name_range,
                    &operand_ranges(&operand),
                    target,
                );
                // `event setSpeedMessage.sourceEvent;` is the event of that
                // message, not the library's `sourceEvent` of any message:
                // kept as the last feature alone, which message it belonged
                // to was nowhere in the model
                let steps = crate::syntax::operand_chain_steps(&operand);
                let made = self.reify_through(
                    id,
                    false,
                    SyntaxKind::REFERENCES,
                    (&segments, &steps),
                    target,
                );
                self.stands_at.insert(made, range.start());
            }
            None => self.record_miss(file, range, &segments, stats),
        }
    }
    /// The file an element is written in: its own, or that of the
    /// nearest owner the builder put on the text.
    pub(crate) fn file_of(&self, elem: ElementId) -> usize {
        std::iter::successors(Some(elem), |&at| self.model.owner(at))
            .find_map(|at| self.elem_file.get(&at).copied())
            .unwrap_or_default()
    }
    /// Look up the names a bracketed import filter is written with. The
    /// type an `@` or an `as` in it names, and what a chain from one
    /// reaches, are looked up with the expression it is built into.
    pub(crate) fn resolve_filter_names(
        &mut self,
        import: ElementId,
        filter: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        for condition in filter.children() {
            self.resolve_expression(import, &condition, stats);
        }
    }
    /// What `xs->f(...)` invokes, looked up where the expression is
    /// written ([`Self::behind_an_arrow`]). Counted here rather than with
    /// the expression the builder made, since some expressions -- what
    /// a function returns -- are kept as text.
    fn resolve_arrows(&mut self, owner: ElementId, expr: &SyntaxNode, stats: &mut ResolveStats) {
        let file = self.file_of(owner);
        let arrows: Vec<SyntaxNode> = expr
            .descendants()
            .filter(|it| it.kind() == SyntaxKind::ARROW_EXPR)
            .filter(|arrow| !self.declared_in_a_body(file, arrow, expr))
            .collect();
        for arrow in arrows {
            let steps = arrow_steps(&arrow);
            let (Some(first), Some(last)) = (steps.first(), steps.last()) else {
                continue;
            };
            let at: Vec<_> = steps.iter().map(|it| it.text_range()).collect();
            let named = last.text_range();
            let range = first.text_range().cover(named);
            let spelled: Vec<String> = steps
                .iter()
                .map(|it| sysml_syntax::unquote(it.text()))
                .collect();
            match self.behind_an_arrow(owner, &spelled) {
                Some(target) => {
                    stats.resolved += 1;
                    self.record(owner, file, range, named, &at, target);
                }
                None => self.record_miss(file, range, &spelled, stats),
            }
        }
    }
    /// The function `xs->f(...)` names, looked up as any other name is
    /// (`InstantiatedTypeMember`). `select` and `collect` are the library's
    /// where nothing of that name is in sight: they are found without an
    /// import, as the dot that stands for them is.
    fn behind_an_arrow(&mut self, from: ElementId, spelled: &[String]) -> Option<ElementId> {
        let found = self.resolve_operand(from, spelled);
        match spelled {
            [only] if found.is_none() && (only == "select" || only == "collect") => {
                self.named_globally(&format!("ControlFunctions::{only}"))
            }
            _ => found,
        }
    }
    /// Whether `chain` is written in a member of a body expression, within
    /// `expr`, that was built into an element: its names are read with
    /// that element, and reading them here as well recorded each twice.
    fn declared_in_a_body(&self, file: usize, chain: &SyntaxNode, expr: &SyntaxNode) -> bool {
        chain
            .ancestors()
            .take_while(|it| it != expr)
            .filter(|it| {
                it.parent()
                    .is_some_and(|parent| parent.kind() == SyntaxKind::BODY_EXPR)
            })
            .any(|member| {
                self.files[file].elements.iter().any(|it| {
                    self.source.get(it) == Some(&member) || self.statements.get(it) == Some(&member)
                })
            })
    }
    /// The element a body expression around `chain`, within `expr`,
    /// declares under `first`, the first name of the chain: a parameter
    /// `{in x; ...}` or a member `{private attribute a = ...; ...}`.
    fn body_parameter(
        &self,
        file: usize,
        chain: &SyntaxNode,
        expr: &SyntaxNode,
        first: &str,
    ) -> Option<ElementId> {
        let declared = chain
            .ancestors()
            .take_while(|it| it != expr)
            .chain(std::iter::once(expr.clone()))
            .filter(|it| it.kind() == SyntaxKind::BODY_EXPR)
            .find_map(|body| {
                body.children().find(|it| {
                    it.kind() == SyntaxKind::USAGE
                        && it
                            .children()
                            .find(|part| part.kind() == SyntaxKind::NAME)
                            .and_then(|part| part.first_token())
                            .is_some_and(|name| sysml_syntax::unquote(name.text()) == first)
                })
            })?;
        self.files[file]
            .elements
            .iter()
            .copied()
            .find(|it| self.source.get(it) == Some(&declared))
    }
    /// Look up the names in what a control node asks and hands over,
    /// from where the node stands.
    pub(crate) fn resolve_asked(
        &mut self,
        owner: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        let inside = self.inside(owner);
        for written in crate::syntax::asked_expressions(node) {
            self.resolve_expression(inside, &written, stats);
        }
    }
    /// Look up what ends a loop. `loop { ... } until done;` parses as two
    /// statements, and the builder folds the second into the loop it closes.
    pub(crate) fn resolve_until(
        &mut self,
        id: ElementId,
        node: &SyntaxNode,
        stats: &mut ResolveStats,
    ) {
        if let Some(until) = node.next_sibling().filter(|next| {
            next.kind() == SyntaxKind::CONTROL_STMT
                && next
                    .first_token()
                    .is_some_and(|it| it.kind() == SyntaxKind::UNTIL_KW)
        }) {
            self.resolve_asked(id, &until, stats);
        }
    }
    /// Where what a node is handed is looked up from: inside the node.
    ///
    /// A name is looked up from the namespace that owns the element it is
    /// written on, and what a control node asks or sends is not written on
    /// the node but on a parameter of it. So `action t send cmd via p { in
    /// cmd; }` sends the `cmd` it declares, and a transition's guard and
    /// effect see the `accepted` parameter, which answers to the name of
    /// what its trigger accepts: `accept s : Sig if s.ok do send s`.
    pub(crate) fn inside(&self, owner: ElementId) -> ElementId {
        self.model
            .owned(owner)
            .iter()
            .copied()
            .find(|&it| self.model.kind(it).is_a(ElementKind::Feature))
            .unwrap_or(owner)
    }
    /// The `FeatureReferenceExpression` an element's value was built
    /// into, where the model made one -- which it does exactly when the
    /// whole value is a name.
    /// The bounds of an element's multiplicity that were built from an
    /// expression, each with the text it was built from. A literal bound
    /// was built from no node of its own and names nothing.
    pub(crate) fn bounds_written_as_expressions(
        &self,
        elem: ElementId,
    ) -> Vec<(ElementId, SyntaxNode)> {
        let Some(range) = self
            .model
            .maybe(elem, "multiplicity")
            .and_then(Value::as_id)
        else {
            return Vec::new();
        };
        self.model
            .owned(range)
            .iter()
            .filter_map(|&bound| Some((bound, self.source.get(&bound)?.clone())))
            .collect()
    }
    pub(crate) fn reference_expression(&self, owner: ElementId) -> Option<ElementId> {
        let membership = self
            .model
            .owned(owner)
            .iter()
            .copied()
            .find(|&child| self.model.kind(child) == ElementKind::FeatureValue)?;
        let expression = self.model.maybe(membership, "value")?.as_id()?;
        (self.model.kind(expression) == ElementKind::FeatureReferenceExpression)
            .then_some(expression)
    }
    pub(crate) fn resolve_operand(
        &mut self,
        elem: ElementId,
        segments: &[String],
    ) -> Option<ElementId> {
        if !matches!(segments, [only] if only == "self" || only == "that") {
            return self.resolve_from(elem, segments);
        }
        self.in_value = false;
        // `self` and `that` are not looked up, so no qualified name was
        // walked to reach what they name.
        self.chain.clear();
        // ... unless the model declares one of its own where it is
        // written: `part def A { attribute that = 1; attribute b = that; }`
        // means the attribute, and was read as `A`, while at a package's
        // top level the same name resolved to nothing at all. The
        // library's own -- `Occurrence` redeclares `self` -- are what
        // `self` and `that` stand for already, and stay read that way.
        // Only as far out as the type the expression is in: that type
        // has a `self` of its own, inherited, which a declaration further
        // out does not shadow.
        let mut scopes: Vec<ElementId> = Vec::new();
        for scope in std::iter::successors(self.model.owner(elem), |&it| self.model.owner(it))
            .take_while(|&it| it != self.root)
        {
            scopes.push(scope);
            if self.model.kind(scope).is_a(ElementKind::Type) {
                break;
            }
        }
        let in_library = scopes
            .iter()
            .any(|&it| self.model.kind(it) == ElementKind::LibraryPackage);
        let declared =
            scopes
                .iter()
                .copied()
                .filter(|_| !in_library)
                .find_map(|scope| {
                    self.model.owned(scope).iter().copied().find(|&member| {
                        member != elem && self.model.name(member) == Some(&segments[0])
                    })
                });
        if declared.is_some() {
            return declared;
        }
        let mut scope = self.model.owner(elem);
        while let Some(current) = scope {
            if self.model.kind(current).is_a(ElementKind::Type) {
                return Some(current);
            }
            scope = self.model.owner(current);
        }
        None
    }
}
