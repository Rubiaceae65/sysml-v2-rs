//! The table of features holds everything the metamodel's files say of a
//! property, and says of the rest why it is left out.
//!
//! The files are read here a second time, by their own words and not by
//! the generator's structures: a child or an attribute the files use and
//! this page does not name fails, so a later metamodel that says more of
//! a property cannot say it unheard.
#![cfg(feature = "codegen")]

use std::collections::BTreeMap;
use std::path::Path;

use roxmltree::{Document, Node};
use sysml_model::generated::ELEMENT_KINDS;
use sysml_model::{ElementKind, FeatureMeta, FeatureType, Initial};

const XMI: &str = "http://www.omg.org/spec/XMI/20161101";

fn files() -> [String; 2] {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../vendor/metamodel");
    ["KerML.xmi", "SysML.xmi"].map(|name| std::fs::read_to_string(root.join(name)).unwrap())
}

/// What a reference names, whichever of the two ways it is written.
fn target<'a>(node: Node<'a, '_>) -> &'a str {
    node.attribute((XMI, "idref"))
        .or_else(|| node.attribute("href")?.rsplit('#').next())
        .unwrap()
}

fn of_tag<'a, 'i>(node: Node<'a, 'i>, tag: &'static str) -> Vec<Node<'a, 'i>> {
    node.children().filter(|it| it.has_tag_name(tag)).collect()
}

/// The table's rows by the id the files give the property. An attribute's
/// id ends in its class and its name; an association's end is found from
/// the attribute across.
fn rows(documents: &[Document]) -> BTreeMap<String, (ElementKind, &'static FeatureMeta)> {
    let kind_of = |node: Node| {
        ELEMENT_KINDS
            .iter()
            .copied()
            .find(|kind| Some(kind.name()) == node.attribute("name"))
            .unwrap()
    };
    let mut rows = BTreeMap::new();
    let mut leads_to = BTreeMap::new();
    let classes: BTreeMap<&str, ElementKind> = documents
        .iter()
        .flat_map(|it| it.descendants())
        .filter(|it| it.attribute((XMI, "type")) == Some("uml:Class"))
        .map(|it| (it.attribute((XMI, "id")).unwrap(), kind_of(it)))
        .collect();
    for node in documents.iter().flat_map(|it| it.descendants()) {
        if !node.has_tag_name("ownedAttribute") && !node.has_tag_name("ownedEnd") {
            continue;
        }
        let id = node.attribute((XMI, "id")).unwrap();
        if let Some(class) = classes.get(target(of_tag(node, "type")[0])) {
            leads_to.insert(id, *class);
        }
        if node.has_tag_name("ownedAttribute") {
            let kind = kind_of(node.parent().unwrap());
            let place = of_tag(node.parent().unwrap(), "ownedAttribute")
                .iter()
                .position(|it| *it == node)
                .unwrap();
            rows.insert(id.to_string(), (kind, &kind.own_features()[place]));
        }
    }
    // the ends of one metaclass stand in the order of the files
    let mut seen: BTreeMap<ElementKind, usize> = BTreeMap::new();
    for end in documents.iter().flat_map(|it| it.descendants()) {
        if !end.has_tag_name("ownedEnd") {
            continue;
        }
        let id = end.attribute((XMI, "id")).unwrap();
        let across = of_tag(end.parent().unwrap(), "memberEnd")
            .into_iter()
            .map(target)
            .find(|it| *it != id)
            .unwrap();
        let kind = leads_to[across];
        let place = seen.entry(kind).or_default();
        rows.insert(id.to_string(), (kind, &kind.own_ends()[*place]));
        *place += 1;
    }
    rows
}

/// THE law: for every attribute of every metaclass and every end an
/// association owns, everything the files write of it is what the table
/// says of it.
#[test]
fn all_the_files_say_of_a_property_is_in_the_table() {
    let files = files();
    let documents = files.each_ref().map(|it| Document::parse(it).unwrap());
    let rows = rows(&documents);
    let named = |meta: &[sysml_model::PropertyRef]| -> Vec<(String, String)> {
        meta.iter()
            .map(|it| (it.metaclass.name().to_string(), it.name.to_string()))
            .collect()
    };
    let row_of = |id: &str| {
        let (kind, meta) = rows[id];
        (kind.name().to_string(), meta.name.to_string())
    };
    let mut held = 0;
    for node in documents.iter().flat_map(|it| it.descendants()) {
        if !node.has_tag_name("ownedAttribute") && !node.has_tag_name("ownedEnd") {
            continue;
        }
        let id = node.attribute((XMI, "id")).unwrap();
        let (_, meta) = rows[id];
        let flag = |name: &str| node.attribute(name);
        assert_eq!(meta.name, flag("name").unwrap_or(""), "{id}");
        assert_eq!(meta.derived, flag("isDerived") == Some("true"), "{id}");
        assert_eq!(meta.ordered, flag("isOrdered") == Some("true"), "{id}");
        assert_eq!(meta.unique, flag("isUnique") != Some("false"), "{id}");
        assert_eq!(meta.id, flag("isID") == Some("true"), "{id}");
        assert_eq!(meta.union, flag("isDerivedUnion") == Some("true"), "{id}");
        for attribute in node.attributes() {
            assert!(
                [
                    "id",
                    "type",
                    "name",
                    "isDerived",
                    "isOrdered",
                    "isUnique",
                    "isDerivedUnion",
                    "isID",
                ]
                .contains(&attribute.name()),
                "{id} says `{}`, which the table does not hold",
                attribute.name()
            );
        }
        for part in node.children().filter(Node::is_element) {
            match part.tag_name().name() {
                // what it says in prose is a person's to read
                "ownedComment" => {}
                "type" => {
                    let named = target(part).rsplit('-').next().unwrap();
                    let held = match meta.ty {
                        FeatureType::Data(it) => format!("{it:?}"),
                        FeatureType::Enumeration(it) => format!("{it:?}"),
                        FeatureType::Class(it) => it.name().to_string(),
                    };
                    assert_eq!(held, named, "{id}");
                }
                "lowerValue" => {
                    let written = part.attribute("value").unwrap_or("0");
                    assert_eq!(meta.lower.to_string(), written, "{id}");
                }
                "upperValue" => {
                    let written = part.attribute("value").unwrap();
                    let held = meta.upper.map_or("-1".to_string(), |it| it.to_string());
                    assert_eq!(held, written, "{id}");
                }
                "defaultValue" => match meta.initial.expect(id) {
                    Initial::Boolean(it) => {
                        assert_eq!(it, part.attribute("value") == Some("true"), "{id}");
                    }
                    Initial::String(it) => assert_eq!(Some(it), part.attribute("value"), "{id}"),
                    Initial::Literal(it) => {
                        let instance = target(of_tag(part, "instance")[0]);
                        assert!(instance.ends_with(&format!("-{it}")), "{id}");
                    }
                },
                // compared whole, below
                "redefinedProperty" | "subsettedProperty" | "association" => {}
                other => panic!("{id} says `{other}`, which the table does not hold"),
            }
        }
        let has = |tag| !of_tag(node, tag).is_empty();
        // UML's multiplicity where none is written
        assert!(has("lowerValue") || meta.lower == 1, "{id}");
        assert!(has("upperValue") || meta.upper == Some(1), "{id}");
        assert_eq!(meta.initial.is_some(), has("defaultValue"), "{id}");
        assert_eq!(meta.many, meta.upper != Some(1), "{id}");
        for (tag, held) in [
            ("redefinedProperty", meta.redefined),
            ("subsettedProperty", meta.subsets),
        ] {
            let written: Vec<_> = of_tag(node, tag)
                .into_iter()
                .map(|it| row_of(target(it)))
                .collect();
            assert_eq!(named(held), written, "{id} {tag}");
        }
        // an attribute names its association; one that holds data has none
        assert_eq!(meta.opposite.is_some(), has("association"), "{id}");
        held += 1;
    }
    let all: usize = ELEMENT_KINDS
        .iter()
        .map(|it| it.own_features().len() + it.own_ends().len())
        .sum();
    assert_eq!(held, all, "a row of the table no file writes");
}

/// The way back along the way back is the way there, and each leads to
/// where the other is of.
#[test]
fn an_opposite_is_the_opposite_of_its_opposite() {
    let find = |it: sysml_model::PropertyRef, back: (ElementKind, &str)| {
        let all = it.metaclass.own_features().iter();
        all.chain(it.metaclass.own_ends()).any(|meta| {
            meta.name == it.name
                && meta.ty == FeatureType::Class(back.0)
                && meta
                    .opposite
                    .is_some_and(|it| (it.metaclass, it.name) == back)
        })
    };
    for &kind in ELEMENT_KINDS {
        for meta in kind.own_features().iter().chain(kind.own_ends()) {
            let Some(opposite) = meta.opposite else {
                assert!(!matches!(meta.ty, FeatureType::Class(_)), "{kind:?}");
                continue;
            };
            assert!(find(opposite, (kind, meta.name)), "{kind:?}::{}", meta.name);
        }
    }
}

/// What the standard says of a redefinition and a subsetting holds of the
/// table: the one that redefines is of a metaclass that is the other's,
/// leads to nothing the other does not, and holds no more values.
#[test]
fn what_redefines_or_subsets_is_no_wider() {
    let mut wider = Vec::new();
    for &kind in ELEMENT_KINDS {
        for meta in kind.own_features() {
            for of in meta.redefined.iter().chain(meta.subsets) {
                let general = of.metaclass.own_features().iter();
                let general = general
                    .chain(of.metaclass.own_ends())
                    .find(|it| it.name == of.name)
                    .unwrap();
                let narrower = match (meta.ty, general.ty) {
                    (FeatureType::Class(one), FeatureType::Class(other)) => one.is_a(other),
                    (one, other) => one == other,
                };
                let no_more = general
                    .upper
                    .is_none_or(|most| meta.upper.is_some_and(|upper| upper <= most));
                if !(kind.is_a(of.metaclass) && narrower && no_more) {
                    wider.push(format!("{}::{} of {}", kind.name(), meta.name, of.name));
                }
            }
        }
    }
    assert!(wider.is_empty(), "{wider:?}");
}

/// What a model states of an element: for every metaclass, the features
/// that are neither worked out nor said by another one, and no more. A
/// feature left out is found again from one that is kept.
#[test]
fn what_is_stored_is_what_nothing_else_says() {
    let mut kept = std::collections::BTreeSet::new();
    for &kind in ELEMENT_KINDS {
        let lineage = || std::iter::once(kind).chain(kind.ancestors().iter().copied());
        let declared: Vec<_> = lineage()
            .flat_map(|of| of.own_features().iter().map(move |meta| (of, meta)))
            .collect();
        let stored = kind.stored_features();
        for (of, meta) in &declared {
            let is_kept = stored
                .iter()
                .any(|it| (it.metaclass, it.name) == (*of, meta.name));
            let redefined = declared.iter().any(|(_, by)| {
                by.redefined
                    .iter()
                    .any(|it| (it.metaclass, it.name) == (*of, meta.name))
            });
            let way_back = meta.opposite.is_some_and(|back| {
                let back = back
                    .metaclass
                    .own_features()
                    .iter()
                    .find(|it| it.name == back.name);
                !meta.ordered && back.is_some_and(|back| back.ordered && !back.derived)
            });
            let otherwise = meta.derived || meta.id || redefined || way_back;
            assert_eq!(is_kept, !otherwise, "{kind:?}: {of:?}::{}", meta.name);
        }
        // no two of them have one name: a name asked of an element has
        // one answer
        let names: std::collections::BTreeSet<_> = stored.iter().map(|it| it.name).collect();
        assert_eq!(names.len(), stored.len(), "{kind:?}");
        kept.extend(stored.iter().map(|it| (it.metaclass, it.name)));
    }
    // the two ways to own are kept from the owner's side, in its order
    assert!(kept.contains(&(ElementKind::Element, "ownedRelationship")));
    assert!(kept.contains(&(ElementKind::Relationship, "ownedRelatedElement")));
    assert!(!kept.contains(&(ElementKind::Element, "owningRelationship")));
    assert!(!kept.contains(&(ElementKind::Relationship, "owningRelatedElement")));
    eprintln!("{} stored: {kept:?}", kept.len());
}
