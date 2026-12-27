//! What a model states, element by element: the values of the features
//! that nothing else says.
//!
//! The JSON of the standard gives every element its whole property set,
//! what follows from the rest included. This is the same model without
//! what follows: of each element, its memberships among them, the
//! features [`ElementKind::stored_features`] names, and of those only the
//! ones whose value is not the metamodel's default.
//!
//! It is read off the model and not off the JSON, which names every
//! element by an identity worked out from its path, of the whole model
//! however little of it is asked for. The tests hold the two together,
//! value for value, over the standard's own libraries.

use std::collections::HashMap;

use sysml_model::{
    membership_kind, ElementId, ElementKind, FeatureMeta, FeatureType, Initial, Model,
    PrimitiveType, PropertyRef, Value, Vis,
};

use crate::{bridged, import_target, membership_word, related_to, relationships_of, Extras, ENDS};

/// An element as the standard counts them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Subject {
    /// An element the model holds.
    Element(ElementId),
    /// The membership through which that element is owned, which the model
    /// does not hold as an element of its own.
    MembershipOf(ElementId),
}

/// Which of the two features that say ownership holds an element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owned {
    /// `Element::ownedRelationship`.
    Relationship,
    /// `Relationship::ownedRelatedElement`.
    RelatedElement,
}

/// Where an element stands: what owns it, through which feature, and its
/// place among the values of that, counted from zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// What owns it.
    pub owner: Subject,
    /// The feature of the owner it is a value of.
    pub owned: Owned,
    /// Its place there.
    pub position: usize,
}

/// Where an element stands, or nothing for one that nothing owns.
///
/// It is what `Element::path()` is made of (KerML 8.3.2.1.2, with
/// `Relationship::path()` of 8.3.2.1.3) for an element without a name.
pub fn place(model: &Model, subject: Subject) -> Option<Place> {
    let (id, membership) = match subject {
        Subject::Element(id) => (id, false),
        Subject::MembershipOf(id) => (id, true),
    };
    let owner = model.owner(id)?;
    if bridged(model, id) && !membership {
        return Some(Place {
            owner: Subject::MembershipOf(id),
            owned: Owned::RelatedElement,
            position: 0,
        });
    }
    let among = |list: Vec<Subject>, owned| {
        list.iter()
            .filter(|it| {
                let (Subject::Element(id) | Subject::MembershipOf(id)) = **it;
                !model.is_kept_text(id)
            })
            .position(|it| *it == subject)
            .map(|position| Place {
                owner: Subject::Element(owner),
                owned,
                position,
            })
    };
    among(relationships_of(model, owner), Owned::Relationship).or_else(|| {
        let related = related_to(model, owner);
        among(
            related.into_iter().map(Subject::Element).collect(),
            Owned::RelatedElement,
        )
    })
}

/// One value of a feature.
#[derive(Clone, Debug, PartialEq)]
pub enum Stated {
    /// Of a `Boolean`.
    Boolean(bool),
    /// Of an `Integer` or an `UnlimitedNatural`, in decimal digits.
    Integer(String),
    /// Of a `Real`: the number, as [`sysml_model::decimal`] spells it.
    Real(String),
    /// Of a `String`.
    String(String),
    /// A literal of an enumeration, by name.
    Literal(String),
    /// Another element.
    Element(Subject),
}

/// An element with everything the model states of it.
#[derive(Clone, Debug, PartialEq)]
pub struct StatedElement {
    /// Which element.
    pub subject: Subject,
    /// Its metaclass.
    pub kind: ElementKind,
    /// The features the model states a value for, in the order of
    /// [`ElementKind::stored_features`], each with its values in theirs.
    pub features: Vec<(PropertyRef, Vec<Stated>)>,
}

/// Everything `model` states, in the order the JSON has: every element in
/// arena order, then the memberships.
///
/// A feature that is not here has the metamodel's default, or no value
/// where the metamodel gives none. The text an expression was written as,
/// which the model keeps of it, is no element and not here
/// ([`Model::is_kept_text`]).
pub fn stated(model: &Model, extras: &Extras) -> Vec<StatedElement> {
    let written = |id: &ElementId| !model.is_kept_text(*id) && !extras.omitted.contains(id);
    let elements = model.ids().filter(written).map(Subject::Element);
    let memberships = model
        .ids()
        .filter(written)
        .filter(|&id| model.owner(id).is_some() && bridged(model, id))
        .map(Subject::MembershipOf);
    let mut stored: HashMap<ElementKind, Vec<Feature>> = HashMap::new();
    elements
        .chain(memberships)
        .map(|subject| {
            let kind = match subject {
                Subject::Element(id) => model.kind(id),
                Subject::MembershipOf(id) => membership_kind(model, id),
            };
            let features = stored.entry(kind).or_insert_with(|| metas(kind).collect());
            let mut values: Vec<Vec<Stated>> = features
                .iter()
                .map(|(_, meta)| match subject {
                    Subject::Element(id) => of_element(model, extras, id, meta),
                    Subject::MembershipOf(id) => of_membership(model, id, kind, meta),
                })
                .collect();
            if let Subject::Element(id) = subject {
                fill_ends(model, id, features, &mut values);
            }
            let is_kept = |it: &Stated| match it {
                Stated::Element(Subject::Element(id) | Subject::MembershipOf(id)) => {
                    model.is_kept_text(*id)
                }
                _ => false,
            };
            let features = features
                .iter()
                .zip(values)
                .filter_map(|(&(property, meta), mut values)| {
                    values.retain(|it| !is_kept(it));
                    (!values.is_empty() && !is_the_default(meta, &values))
                        .then_some((property, values))
                })
                .collect();
            StatedElement {
                subject,
                kind,
                features,
            }
        })
        .collect()
}

/// A feature an element states, and what the metamodel says of it.
type Feature = (PropertyRef, &'static FeatureMeta);

fn metas(kind: ElementKind) -> impl Iterator<Item = Feature> {
    kind.stored_features()
        .iter()
        .filter_map(|&property| Some((property, property.meta()?)))
}

/// The values of one feature of an element the model holds, less the ends
/// it leaves to its owner ([`fill_ends`]).
fn of_element(
    model: &Model,
    extras: &Extras,
    id: ElementId,
    meta: &'static FeatureMeta,
) -> Vec<Stated> {
    let kind = model.kind(id);
    let one = |it: Option<Subject>| it.map(Stated::Element).into_iter().collect();
    // what an import imports is a membership, which the model may keep as
    // the element it holds
    match meta.name {
        "importedMembership" => {
            return one(import_target(model, extras, id).and_then(|target| {
                if model.kind(target) == ElementKind::Membership {
                    Some(Subject::Element(target))
                } else {
                    bridged(model, target).then_some(Subject::MembershipOf(target))
                }
            }));
        }
        "importedNamespace" => {
            return one(import_target(model, extras, id).map(Subject::Element));
        }
        _ => {}
    }
    if let Some(value) = model.maybe(id, meta.name) {
        return values_of(meta, value);
    }
    let text = |it: Option<&str>| {
        it.map(|it| Stated::String(it.to_string()))
            .into_iter()
            .collect()
    };
    let short_name = || model.maybe(id, "declaredShortName").and_then(Value::as_str);
    match meta.name {
        "ownedRelationship" => relationships_of(model, id)
            .into_iter()
            .map(Stated::Element)
            .collect(),
        "ownedRelatedElement" => related_to(model, id)
            .into_iter()
            .map(|it| Stated::Element(Subject::Element(it)))
            .collect(),
        // `VisibilityKind` of a membership is `public` where nothing is said
        // and of an import `private`. An alias, a filter and the like are
        // memberships the model holds, and say it themselves
        "visibility" => {
            let unsaid = match kind.is_a(ElementKind::Import) {
                true => Vis::Private,
                false => Vis::Public,
            };
            let visibility = model.member_visibility(id).unwrap_or(unsaid);
            vec![Stated::Literal(visibility.keyword().to_string())]
        }
        // a requirement's `reqId` redefines `declaredShortName`, and the
        // notation has one place for the two
        "reqId" => text(short_name()),
        _ => unsaid(meta),
    }
}

/// The values of one feature of the membership `id` is owned through.
fn of_membership(
    model: &Model,
    id: ElementId,
    kind: ElementKind,
    meta: &'static FeatureMeta,
) -> Vec<Stated> {
    match meta.name {
        "ownedRelatedElement" => vec![Stated::Element(Subject::Element(id))],
        "visibility" => {
            let visibility = model.member_visibility(id).unwrap_or(Vis::Public);
            vec![Stated::Literal(visibility.keyword().to_string())]
        }
        "kind" => membership_word(model, id, kind)
            .map(|it| Stated::Literal(it.to_string()))
            .into_iter()
            .collect(),
        _ => unsaid(meta),
    }
}

/// The ends a relationship states: where it says one under none of the
/// names its metaclass has for it, what owns it is its source, and what it
/// owns its target.
fn fill_ends(model: &Model, id: ElementId, features: &[Feature], values: &mut [Vec<Stated>]) {
    let kind = model.kind(id);
    if !kind.is_a(ElementKind::Relationship) {
        return;
    }
    let Some((_, sources, targets)) = ENDS.iter().find(|(of, _, _)| kind.is_a(*of)) else {
        return;
    };
    // `annotatingElement` and `annotatedElement` are derived, and so are
    // the ends of a connector: neither has one among what it states
    for (names, is_source) in [(sources, true), (targets, false)] {
        let at: Vec<usize> = names
            .iter()
            .filter_map(|name| features.iter().position(|(it, _)| it.name == *name))
            .collect();
        if at.is_empty() {
            continue;
        }
        let said = at.iter().map(|&it| &values[it]).find(|it| !it.is_empty());
        let end = said.cloned().unwrap_or_else(|| {
            let of: Vec<ElementId> = if is_source {
                model
                    .owner(id)
                    .filter(|_| !bridged(model, id))
                    .into_iter()
                    .collect()
            } else {
                // of what an import owns, it imports the filter package
                // `import A::*[@Safety]` is written as
                let import = kind.is_a(ElementKind::Import);
                let mut related = related_to(model, id);
                related.retain(|&it| !import || model.kind(it).is_a(ElementKind::Namespace));
                related
            };
            of.into_iter()
                .map(|it| Stated::Element(Subject::Element(it)))
                .collect()
        });
        for it in at {
            let many = features[it].1.many;
            values[it] = end[..if many { end.len() } else { end.len().min(1) }].to_vec();
        }
    }
}

/// What a feature nothing is said of has: a flag its default, and any other
/// nothing.
fn unsaid(meta: &FeatureMeta) -> Vec<Stated> {
    match meta.ty {
        FeatureType::Data(PrimitiveType::Boolean) if !meta.many => {
            vec![Stated::Boolean(meta.default.unwrap_or(false))]
        }
        _ => Vec::new(),
    }
}

/// What the model holds of a feature, in the type the metamodel gives it.
fn values_of(meta: &FeatureMeta, value: &Value) -> Vec<Stated> {
    let text = match value {
        Value::Ref(id) => return vec![Stated::Element(Subject::Element(*id))],
        Value::RefList(ids) => {
            let ids = ids.iter().copied();
            return ids
                .map(|id| Stated::Element(Subject::Element(id)))
                .collect();
        }
        Value::Bool(it) => it.to_string(),
        Value::Int(it) => it.to_string(),
        Value::Real(it) => it.to_string(),
        Value::Digits(it) | Value::String(it) => it.clone(),
        Value::EnumLit(it) => (*it).to_string(),
    };
    vec![match meta.ty {
        FeatureType::Class(_) => return Vec::new(),
        FeatureType::Enumeration(_) => Stated::Literal(text),
        FeatureType::Data(PrimitiveType::Boolean) => Stated::Boolean(value == &Value::Bool(true)),
        FeatureType::Data(PrimitiveType::Integer | PrimitiveType::UnlimitedNatural) => {
            Stated::Integer(text)
        }
        FeatureType::Data(PrimitiveType::Real) => {
            Stated::Real(sysml_model::decimal(&text).unwrap_or(text))
        }
        FeatureType::Data(PrimitiveType::String) => Stated::String(text),
    }]
}

/// Whether the values are what the metamodel says of a model that says
/// nothing. A feature whose default the metamodel does not write has
/// none, and is stated even where it is `false`.
fn is_the_default(meta: &FeatureMeta, values: &[Stated]) -> bool {
    match (meta.initial, values) {
        (Some(Initial::Boolean(it)), [Stated::Boolean(value)]) => it == *value,
        (Some(Initial::String(it)), [Stated::String(value)])
        | (Some(Initial::Literal(it)), [Stated::Literal(value)]) => it == value,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use serde_json::Value as Json;

    use super::*;
    use crate::writing;

    fn read(source: &str) -> (Model, Extras) {
        let mut ws = sysml_semantics::Workspace::new();
        ws.add_file("m.sysml", source);
        resolved(ws)
    }

    fn resolved(mut ws: sysml_semantics::Workspace) -> (Model, Extras) {
        ws.resolve_all();
        let mut extras = Extras::default();
        let ids: Vec<ElementId> = ws.model().ids().collect();
        for id in ids {
            if let Some(target) = ws.import_of(id) {
                extras.import_targets.insert(id, target);
            }
        }
        (ws.model().clone(), extras)
    }

    fn feature<'a>(of: &'a StatedElement, name: &str) -> &'a [Stated] {
        of.features
            .iter()
            .find(|(it, _)| it.name == name)
            .map_or(&[], |(_, values)| values)
    }

    /// [`stated`] as the writer of the JSON has it: asked for the features
    /// that are stored, and read back.
    fn through_the_json(model: &Model, extras: &Extras) -> Vec<StatedElement> {
        let mut writing = writing(model, extras);
        for (kind, features) in &mut writing.features {
            *features = metas(*kind).map(|(_, meta)| meta).collect();
        }
        let mut subjects: HashMap<String, Subject> = HashMap::new();
        for (&id, uuid) in &writing.uuids {
            subjects.insert(uuid.to_string(), Subject::Element(id));
        }
        for (&id, uuid) in &writing.bridge_uuids {
            subjects.insert(uuid.to_string(), Subject::MembershipOf(id));
        }
        let is_kept = |it: &Subject| {
            let (Subject::Element(id) | Subject::MembershipOf(id)) = *it;
            model.is_kept_text(id)
        };
        let written = writing.elements().chain(writing.bridges());
        let all = written.map(|object| element(&object, &subjects));
        all.filter(|one| !is_kept(&one.subject))
            .map(|mut one| {
                for (_, values) in &mut one.features {
                    values.retain(|value| !matches!(value, Stated::Element(it) if is_kept(it)));
                }
                one.features.retain(|(_, values)| !values.is_empty());
                one
            })
            .collect()
    }

    fn element(object: &Json, subjects: &HashMap<String, Subject>) -> StatedElement {
        let subject = |reference: &Json| {
            let id = reference["@id"].as_str().expect("a reference has an @id");
            *subjects.get(id).expect("every @id written is an element's")
        };
        let kind = object["@type"]
            .as_str()
            .and_then(ElementKind::from_name)
            .expect("every object has the name of a metaclass");
        let features = metas(kind)
            .filter_map(|(property, meta)| {
                let values: Vec<Stated> = match &object[meta.name] {
                    Json::Null => Vec::new(),
                    Json::Array(values) => {
                        values.iter().map(|it| value(meta, it, &subject)).collect()
                    }
                    one => vec![value(meta, one, &subject)],
                };
                (!values.is_empty() && !is_the_default(meta, &values)).then_some((property, values))
            })
            .collect();
        StatedElement {
            subject: subject(object),
            kind,
            features,
        }
    }

    fn value(meta: &FeatureMeta, written: &Json, subject: &dyn Fn(&Json) -> Subject) -> Stated {
        let text = || match written {
            Json::String(text) => text.clone(),
            other => other.to_string(),
        };
        match meta.ty {
            FeatureType::Class(_) => Stated::Element(subject(written)),
            FeatureType::Enumeration(_) => Stated::Literal(text()),
            FeatureType::Data(PrimitiveType::Boolean) => {
                Stated::Boolean(written == &Json::Bool(true))
            }
            FeatureType::Data(PrimitiveType::Integer | PrimitiveType::UnlimitedNatural) => {
                Stated::Integer(text())
            }
            FeatureType::Data(PrimitiveType::Real) => {
                let text = text();
                Stated::Real(sysml_model::decimal(&text).unwrap_or(text))
            }
            FeatureType::Data(PrimitiveType::String) => Stated::String(text()),
        }
    }

    /// The same, of everything: each element, each feature, each value, in
    /// the same order.
    fn assert_both_ways(model: &Model, extras: &Extras) -> usize {
        let (direct, json) = (stated(model, extras), through_the_json(model, extras));
        for (one, other) in direct.iter().zip(&json) {
            assert_eq!(one, other);
        }
        assert_eq!(direct.len(), json.len());
        direct.len()
    }

    /// The two ways over the standard's own libraries with a model beside
    /// them, as it is written, with what is implied, with the libraries left
    /// out, and read back from a document.
    #[test]
    fn what_is_stated_of_the_libraries_is_what_the_json_says() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../sysml-stdlib/library");
        let files = sysml_semantics::model_files(&root);
        assert!(
            files.len() > 50,
            "the libraries are part of this repository"
        );
        let mut ws = sysml_semantics::Workspace::new();
        for path in &files {
            let text = std::fs::read_to_string(path).unwrap();
            ws.add_file(path.to_string_lossy(), &text);
        }
        let own = ws.add_file("m.sysml", EVERY_FORM);
        ws.resolve_all();
        ws.materialize_implied();
        let mut extras = Extras::default();
        let ids: Vec<ElementId> = ws.model().ids().collect();
        for id in ids {
            if let Some(target) = ws.import_of(id) {
                extras.import_targets.insert(id, target);
            }
        }
        let model = ws.model();
        let whole = assert_both_ways(model, &extras);
        assert!(whole > 100_000, "{whole}");
        let mut below = model.owned(ws.root()).to_vec();
        below.retain(|it| !ws.file_roots(own).contains(it));
        while let Some(id) = below.pop() {
            extras.omitted.insert(id);
            below.extend(model.owned(id));
        }
        let alone = assert_both_ways(model, &extras);
        assert!((200..2_000).contains(&alone), "{alone}");
    }

    /// The same of a model that was read from a document, which holds what
    /// the notation leaves out.
    #[test]
    fn what_a_document_states_is_what_the_json_says() {
        let mut ws = sysml_semantics::Workspace::new();
        ws.add_file("m.sysml", EVERY_FORM);
        ws.add_file("k.kerml", ON_THEIR_OWN);
        let (model, extras) = resolved(ws);
        assert_both_ways(&model, &extras);
        let (back, _) = crate::from_json(&crate::to_json_with(&model, &extras)).unwrap();
        assert_both_ways(&back, &Extras::default());
    }

    /// Relationships that stand on their own, with ends that are nowhere
    /// among them: what owns those is no end of them.
    const ON_THEIR_OWN: &str = "package K { class A; class B; feature f : A; feature g : A;
        specialization s subclassifier A specializes B; specialization subclassifier Gone specializes B;
        subset f subsets g; redefinition f redefines Lost; specialization typing f typed by B;
        conjugation c conjugate A ~ B; disjoining d disjoint A from B; disjoint Gone from B;
        inverting inverse f of g; featuring t of f by A; featuring of Lost by A; import Gone::*[@A]; }";

    /// A model with each relationship that has ends, each membership that
    /// has a kind and each literal.
    const EVERY_FORM: &str = "package P { doc /* d */ comment about W /* c */
        private part def W; public import P::A::*; private import P::C; import P::*[@M];
        metadata def M; #M part marked; dependency from C to W, A; alias D for C; alias <'e'> E for P::C::w;
        abstract part def C { part w : W[4] ordered nonunique; in ref x : C; protected attribute n = 1 + 2; }
        part def B :> C { part :>> w; part y :> w; } package A { part def Q; }
        enum def K { a; b; } calc def F { in x : K; return : K; x } constraint def G { 1 < 2.5 }
        port def I { out item i; } port def J { in item i; } part p { port q : ~I; } part r { port q : I; }
        connect p.q to r.q; interface def N { end a : I; end b : ~I; } connection def Z { end part a : W; end part b : W; }
        requirement def <'R-1'> R { subject s; actor u; stakeholder h; assume constraint { true } require constraint { 1 < 2 } frame concern k; }
        concern k; requirement <'r-1'> rq : R; satisfy rq by p; assert not constraint { false }
        verification def V { objective { verify rq; } } use case def U { subject s; objective { doc /* o */ } include use case v; }
        state def S { entry action a; do action b; exit action c; state d; state e parallel { }
            transition t first d accept W via p if 1 < 2 do action z then e; }
        action def T { in a; out b = a; accept after 5; then send 1 to p; if 1 < 2 { } while false { } for i in 1..3 { } assign b := 2; }
        individual part def Y; snapshot part sn; timeslice part ts; allocation def L; allocate p to r;
        view def VD { render rendering as; } view vw : VD { expose P::**; expose C; } viewpoint vp; variation part vr { variant part v1; }
        attribute five = \"five\"; attribute big = 123456789012345678901; attribute far = 1.5e400; attribute minus = -2.50;
        attribute default later default = 3; attribute at := 4; attribute xs; attribute ys = xs.?{ in y; y > 0 }; attribute zs = xs#(1);
        rep inOCL language \"ocl\" /* true */ part nowhere : Gone; import Lost::*; import Lost::Too; }";

    /// Nothing is stated twice, and what is stated is what the JSON says:
    /// each value of a stored feature is the JSON's, and one that is not
    /// here is the default there.
    #[test]
    fn what_is_stated_is_what_the_json_says() {
        let (model, extras) = read(
            "package P { private part def W; abstract part def C { part w : W[4]; in ref x : C;\
             \tstate s { entry action a; state b; transition first b then b; }\
             \tattribute n = 1 + 2; } alias D for C; dependency from C to W; }",
        );
        let json = crate::to_json(&model);
        assert_both_ways(&model, &extras);
        let all = stated(&model, &extras);
        // the JSON has the texts kept of the expressions, each with the
        // membership that owns it
        let texts: Vec<ElementId> = model.ids().filter(|&it| model.is_kept_text(it)).collect();
        assert!(!texts.is_empty());
        let mut kept: std::collections::HashSet<String> = std::collections::HashSet::new();
        let writing = writing(&model, &extras);
        for id in &texts {
            kept.insert(writing.uuids[id].to_string());
            kept.insert(writing.bridge_uuids[id].to_string());
        }
        let is_kept = |it: &Json| kept.contains(it["@id"].as_str().unwrap_or_default());
        let json = json.as_array().unwrap().iter().filter(|it| !is_kept(it));
        let json: Vec<&Json> = json.collect();
        assert_eq!(all.len(), json.len());
        assert!(all.len() > model.len(), "the memberships are elements");
        for (one, object) in all.iter().zip(json) {
            for (property, meta) in metas(one.kind) {
                let written = match &object[meta.name] {
                    Json::Null => 0,
                    Json::Array(values) => values.iter().filter(|it| !is_kept(it)).count(),
                    _ => 1,
                };
                let here = one.features.iter().find(|(it, _)| *it == property);
                match here {
                    Some((_, values)) => assert_eq!(values.len(), written, "{property:?}"),
                    None => assert!(
                        written == 0
                            || matches!(
                                (meta.initial, &object[meta.name]),
                                (Some(Initial::Boolean(it)), Json::Bool(there)) if it == *there
                            )
                            || matches!(
                                (meta.initial, &object[meta.name]),
                                (Some(Initial::Literal(it) | Initial::String(it)), Json::String(there))
                                    if it == there
                            ),
                        "{:?} {property:?} is {}",
                        one.kind,
                        object[meta.name]
                    ),
                }
            }
        }
    }

    /// The short name of a requirement is stated, under the name a
    /// requirement has for it.
    #[test]
    fn a_requirement_states_its_short_name() {
        let (model, extras) =
            read("package P { requirement def <'D-1'> D; requirement <'R-1'> r; part <'P-1'> p; }");
        let all = stated(&model, &extras);
        let said = |name: &str| -> Vec<&Stated> {
            all.iter().flat_map(|one| feature(one, name)).collect()
        };
        let text = |it: &str| Stated::String(it.to_string());
        assert_eq!(said("reqId"), [&text("D-1"), &text("R-1")]);
        assert_eq!(said("declaredShortName"), [&text("P-1")]);
    }

    /// Ownership is a tree of the two features that say it, over the
    /// memberships too: every element but the roots is owned once.
    #[test]
    fn every_element_is_owned_once() {
        let (model, extras) = read(
            "package P { part def C { part w : C[2]; attribute n = -(1 + 2); } import P::*; }",
        );
        let all = stated(&model, &extras);
        let mut owned = std::collections::BTreeMap::new();
        for one in &all {
            for name in ["ownedRelationship", "ownedRelatedElement"] {
                for value in feature(one, name) {
                    let Stated::Element(it) = value else {
                        panic!("{value:?} is owned");
                    };
                    *owned.entry(*it).or_insert(0) += 1;
                }
            }
        }
        for one in &all {
            let root = matches!(one.subject, Subject::Element(id) if model.owner(id).is_none());
            assert_eq!(
                owned.get(&one.subject).copied().unwrap_or(0),
                usize::from(!root),
                "{one:?}"
            );
        }
    }

    /// Where an element is said to stand is where the two features that
    /// say ownership hold it, for every element.
    #[test]
    fn an_element_stands_where_its_owner_holds_it() {
        let (model, extras) = read(
            "package P { part def C { part w : C[2]; attribute n = -(1 + 2);\
             \tstate s { state a; transition first a if n > 1 then a; } } alias D for C;\
             \timport P::*; #C part q; connect P::C::w to P::C::w; }",
        );
        let all = stated(&model, &extras);
        let mut held = HashMap::new();
        for one in &all {
            for (name, owned) in [
                ("ownedRelationship", Owned::Relationship),
                ("ownedRelatedElement", Owned::RelatedElement),
            ] {
                for (position, value) in feature(one, name).iter().enumerate() {
                    let Stated::Element(it) = value else {
                        panic!("{value:?} is owned");
                    };
                    let owner = one.subject;
                    held.insert(
                        *it,
                        Place {
                            owner,
                            owned,
                            position,
                        },
                    );
                }
            }
        }
        for one in &all {
            assert_eq!(place(&model, one.subject), held.get(&one.subject).copied());
        }
        assert!(held.len() > 40);
    }

    /// What an element states, with each element it names said by its
    /// identity and not by where a model holds it.
    fn by_identity(model: &Model, extras: &Extras) -> Vec<(String, String)> {
        let writing = writing(model, extras);
        let name = |it: &Subject| match it {
            Subject::Element(id) => writing.uuids[id].to_string(),
            Subject::MembershipOf(id) => writing.bridge_uuids[id].to_string(),
        };
        let mut all: Vec<(String, String)> = stated(model, extras)
            .iter()
            .map(|one| {
                let features: Vec<String> = one
                    .features
                    .iter()
                    .map(|(property, values)| {
                        let values: Vec<String> = values
                            .iter()
                            .map(|value| match value {
                                Stated::Element(it) => name(it),
                                other => format!("{other:?}"),
                            })
                            .collect();
                        format!("{property:?} {values:?}")
                    })
                    .collect();
                (
                    name(&one.subject),
                    format!("{:?} {}", one.kind, features.join("\n")),
                )
            })
            .collect();
        all.sort();
        all
    }

    /// The way between: a model written as the standard's JSON and read
    /// back states the same, of every element, and so does one read back
    /// from that.
    #[test]
    fn a_model_read_back_from_json_states_the_same() {
        for source in [
            "package P { private part def W; abstract part def C { part w : W[4]; in ref x : C;\
             \tstate s { entry action a; state b; transition first b then b; }\
             \tattribute n = 1 + 2; } alias D for C; dependency from C to W; }",
            "package Q { private import P::*; package P { enum def E { a; b; } calc def F { in x : E; x == E::a } }\
             \trequirement def R { subject s; assume constraint { true } require constraint { 1 < 2.5 } }\
             \tport def I { out item i; } part p { port q : ~I; } part r { port q : I; } connect p.q to r.q;\
             \taction t { accept after 5; then send 1 to p; if n > 1 { } } attribute n = \"five\";\
             \tattribute big = 123456789012345678901; attribute far = 1.5e400; attribute minus = -2.50; }",
        ] {
            let mut ws = sysml_semantics::Workspace::new();
            ws.add_file("m.sysml", source);
            ws.resolve_all();
            let mut extras = Extras::default();
            let ids: Vec<ElementId> = ws.model().ids().collect();
            for id in ids {
                if let Some(target) = ws.import_of(id) {
                    extras.import_targets.insert(id, target);
                }
            }
            let model = ws.model().clone();
            let first = by_identity(&model, &extras);
            let (back, _) = crate::from_json(&crate::to_json_with(&model, &extras)).unwrap();
            let again = by_identity(&back, &Extras::default());
            for (one, other) in first.iter().zip(&again) {
                assert_eq!(one, other);
            }
            assert_eq!(first.len(), again.len());
        }
    }

    /// The metaclasses of what the element of that name owns as
    /// relationships, in order, less what nobody wrote.
    fn owned_by(source: &str, name: &str) -> Vec<&'static str> {
        let (model, extras) = read(source);
        let all = stated(&model, &extras);
        let named =
            |it: &&StatedElement| feature(it, "declaredName") == [Stated::String(name.to_string())];
        let owner = all.iter().find(named).unwrap();
        let kind = |it: &Stated| {
            let one = all.iter().find(|one| Stated::Element(one.subject) == *it);
            let one = one.unwrap();
            (feature(one, "isImplied") != [Stated::Boolean(true)]).then(|| one.kind.name())
        };
        let owned = feature(owner, "ownedRelationship").iter();
        owned.filter_map(kind).collect()
    }

    /// `ownedRelationship` is ordered, and what a declaration writes
    /// stands in it as it is written, whatever is made of it when: its
    /// types, its multiplicity, its value and its ends before its body.
    #[test]
    fn what_is_owned_stands_in_the_order_it_is_written() {
        assert_eq!(
            owned_by("part def T; part x[3] : T { part y; part z :> y; }", "x"),
            [
                "OwningMembership",
                "FeatureTyping",
                "FeatureMembership",
                "FeatureMembership"
            ]
        );
        assert_eq!(
            owned_by(
                "part def T; part o; part x : T [3] :> o = o { part y; }",
                "x"
            ),
            [
                "FeatureTyping",
                "OwningMembership",
                "Subsetting",
                "FeatureValue",
                "FeatureMembership"
            ]
        );
        assert_eq!(
            owned_by("part def A; part def B :> A { doc /* d */ part p; }", "B"),
            ["Subclassification", "OwningMembership", "FeatureMembership"]
        );
        assert_eq!(
            owned_by(
                "part a; part b; connection c connect a to b { doc /* d */ }",
                "c"
            ),
            [
                "EndFeatureMembership",
                "EndFeatureMembership",
                "OwningMembership"
            ]
        );
    }

    /// A name written where the standard has an element of any kind, a
    /// function or the library's `self` says which element it names, in the
    /// form the grammar gives each (KerML 8.2.5.8.1 and 8.2.5.8.3).
    #[test]
    fn a_name_that_leads_to_no_feature_says_what_it_leads_to() {
        let mut ws = sysml_semantics::Workspace::new();
        for (name, text) in [
            ("Base.kerml", "standard library package Base { abstract classifier Anything { feature self : Anything; } }"),
            ("ScalarFunctions.kerml", "library package Sums { function add { in x; in y; return z; } }"),
            ("m.sysml", "package P { metadata def M { ref which; } part def D { attribute s = self; }\
              \tmetadata M { which = D meta D; } attribute xs; attribute t = xs->reduce Sums::add; }"),
        ] {
            ws.add_file(name, text);
        }
        ws.resolve_all();
        let model = ws.model().clone();
        let all = stated(&model, &Extras::default());
        let by = |it: Subject| all.iter().find(|one| one.subject == it).unwrap();
        let name = |it: &Stated| match it {
            Stated::Element(it) => feature(by(*it), "declaredName").to_vec(),
            other => panic!("{other:?}"),
        };
        let owned = |it: &StatedElement, kind: ElementKind| {
            let memberships = feature(it, "ownedRelationship").iter();
            let mut all = memberships.filter_map(|it| match it {
                Stated::Element(it) => Some(by(*it)),
                _ => None,
            });
            all.find(|it| it.kind.is_a(kind)).cloned()
        };
        let text = |it: &str| vec![Stated::String(it.to_string())];
        let of = |kind| all.iter().filter(move |it| it.kind == kind);
        let access: Vec<_> = of(ElementKind::MetadataAccessExpression).collect();
        assert_eq!(access.len(), 1);
        let named = owned(access[0], ElementKind::Membership).unwrap();
        assert_eq!(name(&feature(&named, "memberElement")[0]), text("D"));
        let mut to_self = 0;
        let mut functions = 0;
        for reference in of(ElementKind::FeatureReferenceExpression) {
            let first = owned(reference, ElementKind::Membership).unwrap();
            if let [member] = feature(&first, "memberElement") {
                to_self += usize::from(name(member) == text("self"));
                continue;
            }
            let [Stated::Element(function)] = feature(&first, "ownedRelatedElement") else {
                panic!("{first:?}");
            };
            let typing = owned(by(*function), ElementKind::FeatureTyping).unwrap();
            assert_eq!(name(&feature(&typing, "type")[0]), text("add"));
            functions += 1;
        }
        assert_eq!((to_self, functions), (1, 1));
    }

    /// A number is stated as it is, whatever its size, under one spelling.
    #[test]
    fn a_number_is_stated_exactly() {
        let numbers = |source: &str| {
            let (model, extras) = read(source);
            let all = stated(&model, &extras);
            let values = all.iter().flat_map(|it| feature(it, "value").to_vec());
            values.collect::<Vec<_>>()
        };
        let real = |it: &str| Stated::Real(it.to_string());
        let integer = |it: &str| Stated::Integer(it.to_string());
        assert_eq!(
            numbers("attribute a = 1.500; attribute b = 6.02214076E+23; attribute c = 1e400; attribute d = 0.10000000000000000000001;"),
            [real("15e-1"), real("602214076e15"), real("1e400"), real("10000000000000000000001e-23")]
        );
        assert_eq!(
            numbers("attribute a = 007; attribute b = 9223372036854775808; attribute c = -1;"),
            [integer("7"), integer("9223372036854775808"), integer("1")]
        );
    }

    /// An expression stands where the grammar has one, itself: a guard, a
    /// condition, the result of a calculation and a filter are owned
    /// through the membership of each, with nothing around them, and a body
    /// in braces is a reference to the expression it holds.
    #[test]
    fn an_expression_is_owned_as_the_grammar_has_it() {
        let (model, extras) = read(
            "package P { attribute def T; calc def F { in x; x + 1 } constraint def G { true }\
             \tstate def S { state a; state b; transition first a if 1 < 2 then b; }\
             \taction def A { if 1 == 2 { } while false { } }\
             \tattribute xs; attribute ys = xs.?{ in y; y > 0 }; filter 1 > 2; }",
        );
        let all = stated(&model, &extras);
        let by = |it: &Stated| {
            let found = all.iter().find(|one| Stated::Element(one.subject) == *it);
            found.unwrap()
        };
        // whatever is an expression and nothing narrower is one of a body
        let plain = all.iter().filter(|it| it.kind == ElementKind::Expression);
        assert_eq!(plain.count(), 1);
        let held = |membership: ElementKind| -> Vec<&str> {
            let of = all.iter().filter(|it| it.kind == membership);
            let related = of.flat_map(|it| feature(it, "ownedRelatedElement"));
            related.map(|it| by(it).kind.name()).collect()
        };
        assert_eq!(
            held(ElementKind::ResultExpressionMembership),
            ["OperatorExpression", "LiteralBoolean", "OperatorExpression"]
        );
        assert_eq!(
            held(ElementKind::TransitionFeatureMembership),
            ["OperatorExpression"]
        );
        assert_eq!(
            held(ElementKind::ElementFilterMembership),
            ["OperatorExpression"]
        );
        let reference = all.iter().find(|it| {
            it.kind == ElementKind::FeatureReferenceExpression
                && feature(it, "ownedRelationship")
                    .iter()
                    .any(|it| by(it).kind == ElementKind::FeatureMembership)
        });
        assert!(reference.is_some());
    }
}
