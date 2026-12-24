//! Which features of an element a model states.
//!
//! Most of what the metamodel declares is worked out: of a feature's four
//! names for its type, one is written. What is left when everything that
//! follows from something else is taken away is what a model has to hold,
//! and it is read off the table, for every metaclass there is.

use std::sync::OnceLock;

use crate::generated::ELEMENT_KINDS;
use crate::{ElementKind, FeatureMeta, PropertyRef};

/// Whether the table says of `meta` that the other end of its association
/// says the same and says the order too: `owningRelationship` is where
/// `ownedRelationship` stands.
fn is_the_way_back(meta: &FeatureMeta) -> bool {
    !meta.ordered
        && meta.opposite.is_some_and(|back| {
            back.metaclass
                .own_features()
                .iter()
                .any(|it| it.name == back.name && it.ordered && !it.derived)
        })
}

impl ElementKind {
    /// The features a model states of an element of this metaclass, each
    /// by the metaclass that declares it: those it has, its own and
    /// inherited, less
    ///
    /// - the derived ones;
    /// - the one that is the element's identity;
    /// - one that another it has redefines, under whatever name: of a
    ///   `FeatureTyping`, `type` is stated and `general` is the same;
    /// - the way back along one that is stated in order.
    pub fn stored_features(self) -> &'static [PropertyRef] {
        static STORED: OnceLock<Vec<Vec<PropertyRef>>> = OnceLock::new();
        let stored = STORED.get_or_init(|| {
            ELEMENT_KINDS
                .iter()
                .map(|&kind| {
                    let has = || {
                        std::iter::once(kind)
                            .chain(kind.ancestors().iter().copied())
                            .flat_map(|of| of.own_features().iter().map(move |meta| (of, meta)))
                    };
                    let redefined: Vec<PropertyRef> = has()
                        .flat_map(|(_, meta)| meta.redefined.iter().copied())
                        .collect();
                    has()
                        .filter(|(_, meta)| !meta.derived && !meta.id && !is_the_way_back(meta))
                        .map(|(metaclass, meta)| PropertyRef {
                            metaclass,
                            name: meta.name,
                        })
                        .filter(|it| !redefined.contains(it))
                        .collect()
                })
                .collect()
        });
        stored.get(self as usize).map_or(&[], Vec::as_slice)
    }
}

impl PropertyRef {
    /// What the table says of it: a feature of its metaclass, or an end
    /// that leads from it.
    pub fn meta(self) -> Option<&'static FeatureMeta> {
        let mut all = self
            .metaclass
            .own_features()
            .iter()
            .chain(self.metaclass.own_ends());
        all.find(|it| it.name == self.name)
    }
}
