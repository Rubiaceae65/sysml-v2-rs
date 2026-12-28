//! What the names of the standard's libraries lead to, held to OMG's own export
//! of them (`sysml.library.xmi`): the one check of the lookup that is not ours.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use roxmltree::{Document, Node};
use sysml_model::{ElementKind as K, Value};
use sysml_semantics::Workspace;

const XMI: &str = "http://www.omg.org/XMI";
const XSI: &str = "http://www.w3.org/2001/XMLSchema-instance";

/// What is compared: a relationship whose one end is written by name.
const NAMED: [(K, &str); 6] = [
    (K::FeatureTyping, "type"),
    (K::Subclassification, "superclassifier"),
    (K::Subsetting, "subsettedFeature"),
    (K::Redefinition, "redefinedFeature"),
    (K::Membership, "memberElement"),
    (K::FeatureChaining, "chainingFeature"),
];

/// The kind a name is counted under: `a.b` in a value is written as a chain by
/// the one and as an expression by the other.
fn counted_as(kind: K) -> &'static str {
    match kind {
        K::FeatureChaining => K::Membership.name(),
        _ => kind.name(),
    }
}

/// Where the export says another thing, how often, and which of the two the
/// clauses give.
const OTHERWISE: [(&str, &str, &str, usize, &str); 5] = [
    (
        "ShapeItems",
        "ShapeItems::Rectangle::length",
        "ShapeItems::PlanarCurve::length",
        4,
        "ours: in `item :>> e1 { attribute :>> length = ..; }` the general of `e1` is asked, and what \
         stands around that is `Quadrilateral` (KerML 8.2.3.5.1); the export has the `length` that \
         stands around the text",
    ),
    (
        "ShapeItems",
        "ShapeItems::RightTriangularPrism::length",
        "ISQBase::length",
        9,
        "ours: the same, and `TriangularPrism` has no `length`",
    ),
    (
        "Actions",
        "Actions::AcceptAction::aState::aTransition",
        "States::StateTransitionAction::receiver",
        1,
        "the export's, by the letter: in `accept apayload : Anything via receiver` the nearest \
         `receiver` is the parameter the value is given to, which the text does not mean",
    ),
    (
        "Actions",
        "Actions::AcceptMessageAction::acceptedMessage",
        "Actions::AcceptAction::acceptedMessage",
        1,
        "ours: the trigger of a transition is an accept action, and so an `AcceptAction` \
         (`checkAcceptActionUsageSpecialization`), which redefines it; the export asks what is \
         written alone",
    ),
    (
        "Actions",
        "Actions::AcceptAction::aState::aTransition::apayload",
        "Actions::AcceptAction::aState::aTransition::accepter",
        1,
        "the same: of the payload and the accepter of the transition each side leaves the other \
         without a name",
    ),
];

/// How often the export names `collect` or `select` where this model does not:
/// `xs->collect { .. }` is an `InvocationExpression` by the grammar (KerML
/// 8.2.5.8.2, `FunctionOperationExpression`) and is built as the
/// `CollectExpression` that `xs.{ .. }` is. Ours to repair.
const BEHIND_AN_ARROW: usize = 17;

type Export<'a> = HashMap<&'a str, Node<'a, 'a>>;

fn files(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        match path.is_dir() {
            true => files(&path, found),
            false => found.push(path),
        }
    }
}

fn kind<'a>(node: Node<'a, 'a>) -> &'a str {
    let kind = node.attribute((XSI, "type")).unwrap_or_default();
    kind.rsplit(':').next().unwrap()
}

/// What `says` of a relationship leads to: an element of this file, or of
/// another by `href`.
fn target<'a>(all: &Export<'a>, node: Node<'a, 'a>, says: &str) -> Option<Node<'a, 'a>> {
    let id = node.attribute(says).or_else(|| {
        let child = node.children().find(|it| it.has_tag_name(says))?;
        child.attribute("href")?.rsplit('#').next()
    })?;
    all.get(id).copied()
}

/// The name of an element: its own, or that of what it redefines first, or of
/// where it leads as a chain.
fn name<'a>(all: &Export<'a>, node: Node<'a, 'a>, deep: usize) -> Option<&'a str> {
    if let Some(name) = node.attribute("declaredName") {
        return Some(name);
    }
    let mut steps = node.children().filter(|it| kind(*it) == "FeatureChaining");
    let named = match steps.next_back() {
        Some(step) => target(all, step, "chainingFeature"),
        None => {
            let first = node.children().find(|it| kind(*it) == "Redefinition")?;
            target(all, first, "redefinedFeature")
        }
    };
    let named = named.filter(|_| deep < 20)?;
    name(all, named, deep + 1)
}

/// Its path, by the elements on it that have a name.
fn path<'a>(all: &Export<'a>, node: Node<'a, 'a>) -> String {
    let mut steps: Vec<&str> = node
        .ancestors()
        .filter(|it| it.has_tag_name("ownedRelatedElement"))
        .filter_map(|it| name(all, it, 0))
        .collect();
    steps.reverse();
    steps.join("::")
}

/// How often each file names each element by each kind of relationship.
type Counted = BTreeMap<(&'static str, String), BTreeMap<String, usize>>;

fn exported(root: &Path) -> Counted {
    let mut paths = Vec::new();
    files(&root.join("sysml.library.xmi"), &mut paths);
    paths.retain(|it| {
        matches!(
            it.extension().and_then(|it| it.to_str()),
            Some("sysmlx" | "kermlx")
        )
    });
    let texts: Vec<(String, String)> = paths
        .iter()
        .map(|it| {
            let name = it.file_stem().unwrap().to_str().unwrap().to_owned();
            (name, std::fs::read_to_string(it).unwrap())
        })
        .collect();
    let documents: Vec<(&str, Document)> = texts
        .iter()
        .map(|(name, text)| (name.as_str(), Document::parse(text).unwrap()))
        .collect();
    let mut all: Export = HashMap::new();
    for (_, document) in &documents {
        for node in document.descendants() {
            if let Some(id) = node.attribute((XMI, "id")) {
                all.insert(id, node);
            }
        }
    }
    let mut counted = Counted::new();
    for (file, document) in &documents {
        for node in document.descendants() {
            let asked = NAMED.iter().find(|it| it.0.name() == kind(node));
            let unsaid = node.attribute("isImplied") == Some("true");
            let Some((of, says)) = asked.filter(|_| !unsaid) else {
                continue;
            };
            let to = target(&all, node, says).unwrap_or_else(|| panic!("{file}: {node:?}"));
            let named = counted
                .entry((counted_as(*of), (*file).to_owned()))
                .or_default();
            *named.entry(path(&all, to)).or_default() += 1;
        }
    }
    counted
}

fn ours(root: &Path) -> Counted {
    let mut ws = Workspace::new();
    ws.load_dir(&root.join("sysml.library")).unwrap();
    ws.resolve_all();
    let model = ws.model();
    let mut counted = Counted::new();
    for file in 0..ws.file_count() {
        let stem = Path::new(ws.file_name(file)).file_stem().unwrap();
        let stem = stem.to_str().unwrap().to_owned();
        let elements = ws.file_roots(file).iter().copied();
        for it in elements.flat_map(|root| std::iter::once(root).chain(model.descendants(root))) {
            let asked = NAMED.iter().find(|(of, _)| *of == model.kind(it));
            let Some((of, says)) = asked.filter(|_| !model.flag(it, "isImplied")) else {
                continue;
            };
            let Some(Value::Ref(to)) = model.maybe(it, says) else {
                panic!("{stem}: a {} names nothing", of.name());
            };
            let path = ws.qualified_name_of(*to);
            let steps: Vec<&str> = path.split("::").filter(|it| *it != "?").collect();
            let named = counted.entry((counted_as(*of), stem.clone())).or_default();
            *named.entry(steps.join("::")).or_default() += 1;
        }
    }
    counted
}

/// Whether two paths are of one element, of which one says a step more: a
/// parameter that the standard names and the text does not.
fn one(a: &str, b: &str) -> bool {
    let within = |short: &str, long: &str| {
        let mut long = long.split("::");
        short.split("::").all(|step| long.any(|it| it == step))
    };
    a.rsplit("::").next() == b.rsplit("::").next() && (within(a, b) || within(b, a))
}

#[test]
fn the_libraries_name_what_the_published_export_says() {
    let Some(root) = sysml_corpus::vendor() else {
        return;
    };
    let (theirs, ours) = (exported(&root), ours(&root));
    let (mut same, mut wrong) = (0, Vec::new());
    let mut otherwise = [0; OTHERWISE.len()];
    let mut arrows = 0;
    for (key, named) in &theirs {
        let mut left = ours.get(key).cloned().unwrap_or_default();
        let mut other: Vec<&str> = Vec::new();
        for (path, &count) in named {
            let had = left.get(path).copied().unwrap_or_default();
            let met = had.min(count);
            same += met;
            left.insert(path.clone(), had - met);
            other.extend(std::iter::repeat_n(path.as_str(), count - met));
        }
        for theirs in other {
            let mut take = |is: &dyn Fn(&str) -> bool| {
                let (_, count) = left.iter_mut().find(|(it, n)| **n > 0 && is(it))?;
                *count -= 1;
                Some(())
            };
            if take(&|it| one(theirs, it)).is_some() {
                same += 1;
                continue;
            }
            let known = OTHERWISE
                .iter()
                .position(|it| it.0 == key.1 && it.1 == theirs);
            match known.filter(|&at| take(&|it| it == OTHERWISE[at].2).is_some()) {
                Some(at) => otherwise[at] += 1,
                None if matches!(
                    theirs,
                    "ControlFunctions::collect" | "ControlFunctions::select"
                ) =>
                {
                    arrows += 1;
                }
                None => wrong.push(format!("{} in {}: `{theirs}`, and not ours", key.0, key.1)),
            }
        }
        // what the export has and this model writes in another way is no name
        let more = left.iter().filter(|it| *it.1 > 0);
        wrong.extend(more.map(|(it, n)| format!("{} in {}: ours `{it}` ({n})", key.0, key.1)));
    }
    assert!(
        wrong.is_empty(),
        "{same} the same, and:\n{}",
        wrong.join("\n")
    );
    assert_eq!(
        (otherwise, arrows),
        (OTHERWISE.map(|it| it.3), BEHIND_AN_ARROW)
    );
    assert!(same > 18_000, "{same} names compared");
}
