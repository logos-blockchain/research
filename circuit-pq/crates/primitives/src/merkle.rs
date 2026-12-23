//! Merkle paths, the sparse Merkle tree and the nullifier indexed Merkle tree
//! (spec §3).

use std::collections::BTreeMap;
use std::fmt;

use p3_field::{PrimeCharacteristicRing, PrimeField64};

use crate::suite::{Digest, Dst, Suite};

/// A Merkle path, from the leaf level up to the root: `nodes[i]` is the
/// sibling at level `i`, `selectors[i]` is bit `i` of the leaf index (`true`:
/// the sibling is on the left).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MerklePath<F> {
    pub nodes: Vec<Digest<F>>,
    pub selectors: Vec<bool>,
}

/// The root reached from `leaf` along `path`: at each level, `compress(node,
/// acc)` if the selector is set, else `compress(acc, node)`. Panics unless
/// `path` has as many selectors as nodes.
pub fn path_root<S: Suite>(leaf: &Digest<S::F>, path: &MerklePath<S::F>) -> Digest<S::F> {
    assert_eq!(
        path.nodes.len(),
        path.selectors.len(),
        "path_root: nodes and selectors must have the same length"
    );
    path.nodes
        .iter()
        .zip(&path.selectors)
        .fold(leaf.clone(), |acc, (node, &left)| {
            if left {
                S::compress(node, &acc)
            } else {
                S::compress(&acc, node)
            }
        })
}

/// The zero digest: `DIGEST_LEN` zero elements.
fn zero<S: Suite>() -> Digest<S::F> {
    Digest(vec![S::F::ZERO; S::DIGEST_LEN])
}

/// A Merkle tree of `2^depth` leaves, every leaf the zero digest unless set.
/// Only the set leaves and their ancestors are stored.
#[derive(Clone, Debug)]
pub struct SparseTree<S: Suite> {
    depth: usize,
    /// `nodes[h]`: the stored nodes at height `h` by index (`nodes[0]`: leaves).
    nodes: Vec<BTreeMap<u64, Digest<S::F>>>,
    /// `empty[h]`: root of a subtree of height `h` whose leaves are all zero.
    empty: Vec<Digest<S::F>>,
}

impl<S: Suite> SparseTree<S> {
    /// The empty tree of `2^depth` leaves. Panics unless `depth < 64`.
    pub fn new(depth: usize) -> Self {
        assert!(depth < 64, "SparseTree: depth must be below 64");
        let mut empty = vec![zero::<S>()];
        for h in 0..depth {
            empty.push(S::compress(&empty[h], &empty[h]));
        }
        Self {
            depth,
            nodes: vec![BTreeMap::new(); depth + 1],
            empty,
        }
    }

    /// Sets leaf `index` and updates its ancestors. Panics unless `index <
    /// 2^depth`.
    pub fn set(&mut self, index: u64, leaf: Digest<S::F>) {
        self.check_index(index);
        assert_eq!(leaf.0.len(), S::DIGEST_LEN, "SparseTree: leaf length");
        self.nodes[0].insert(index, leaf);
        let mut i = index;
        for h in 0..self.depth {
            let (l, r) = (self.node(h, i & !1), self.node(h, i | 1));
            i >>= 1;
            let parent = S::compress(l, r);
            self.nodes[h + 1].insert(i, parent);
        }
    }

    /// The root.
    pub fn root(&self) -> Digest<S::F> {
        self.node(self.depth, 0).clone()
    }

    /// The path of leaf `index`. Panics unless `index < 2^depth`.
    pub fn path(&self, index: u64) -> MerklePath<S::F> {
        self.check_index(index);
        let (nodes, selectors) = (0..self.depth)
            .map(|h| {
                let i = index >> h;
                (self.node(h, i ^ 1).clone(), i & 1 == 1)
            })
            .unzip();
        MerklePath { nodes, selectors }
    }

    fn node(&self, h: usize, i: u64) -> &Digest<S::F> {
        self.nodes[h].get(&i).unwrap_or(&self.empty[h])
    }

    fn check_index(&self, index: u64) {
        assert!(index >> self.depth == 0, "SparseTree: index out of range");
    }
}

/// Leaf of the nullifier IMT: `hash(NULLIFIER_IMT_LEAF_V1, nf ‖ next)`.
/// Panics unless both digests have `DIGEST_LEN` elements.
pub fn imt_leaf<S: Suite>(nf: &Digest<S::F>, next: &Digest<S::F>) -> Digest<S::F> {
    assert_eq!(
        nf.0.len(),
        S::DIGEST_LEN,
        "imt_leaf: nf must have DIGEST_LEN elements"
    );
    assert_eq!(
        next.0.len(),
        S::DIGEST_LEN,
        "imt_leaf: next must have DIGEST_LEN elements"
    );
    let input: Vec<S::F> = nf.0.iter().chain(&next.0).copied().collect();
    S::hash(Dst::NullifierImtLeafV1, &input)
}

/// An IMT insertion or lookup error.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ImtError {
    /// The nullifier is already in the tree (the sentinel's zero included).
    AlreadyPresent,
    /// All `2^depth` leaves are used.
    Full,
}

impl fmt::Display for ImtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::AlreadyPresent => "nullifier already present",
            Self::Full => "nullifier tree full",
        })
    }
}

impl std::error::Error for ImtError {}

/// Nullifier indexed Merkle tree (Mantle): leaves `(nf, next)` in insertion
/// order, leaf 0 the sentinel `(0, 0)`; `next` is the least inserted
/// nullifier above `nf` in digest order, or the zero digest if none.
#[derive(Clone, Debug)]
pub struct Imt<S: Suite> {
    tree: SparseTree<S>,
    /// `(nf, next)` of each used leaf, by index.
    leaves: Vec<ImtEntry<S::F>>,
    /// Leaf index of each nullifier, keyed by [`order_key`].
    index: BTreeMap<Vec<u64>, u64>,
}

/// The canonical integers of a digest's elements: `Vec<u64>` ordering is the
/// digest order ([`crate::digest_lt`]) on digests of equal length.
fn order_key<F: PrimeField64>(d: &Digest<F>) -> Vec<u64> {
    d.0.iter().map(F::as_canonical_u64).collect()
}

/// `(nf, next)` of a used IMT leaf.
type ImtEntry<F> = (Digest<F>, Digest<F>);

/// `(index, low_nf, next_nf)`, see [`Imt::low_leaf`].
type LowLeaf<F> = (u64, Digest<F>, Digest<F>);

impl<S: Suite> Imt<S> {
    /// The tree of `2^depth` leaves holding only the sentinel. Panics unless
    /// `depth < 64`.
    pub fn new(depth: usize) -> Self {
        let mut tree = SparseTree::new(depth);
        tree.set(0, imt_leaf::<S>(&zero::<S>(), &zero::<S>()));
        Self {
            tree,
            leaves: vec![(zero::<S>(), zero::<S>())],
            index: BTreeMap::from([(order_key(&zero::<S>()), 0)]),
        }
    }

    /// Inserts `nf`: the low leaf's `next` becomes `nf`, and `(nf, old next)`
    /// is appended. Nothing changes on error.
    pub fn insert(&mut self, nf: Digest<S::F>) -> Result<(), ImtError> {
        let (low, low_nf, old_next) = self.low_leaf(&nf)?;
        let index = self.leaves.len() as u64;
        if index >> self.tree.depth != 0 {
            return Err(ImtError::Full);
        }
        self.tree.set(low, imt_leaf::<S>(&low_nf, &nf));
        self.leaves[low as usize].1 = nf.clone();
        self.tree.set(index, imt_leaf::<S>(&nf, &old_next));
        self.index.insert(order_key(&nf), index);
        self.leaves.push((nf, old_next));
        Ok(())
    }

    /// The root.
    pub fn root(&self) -> Digest<S::F> {
        self.tree.root()
    }

    /// The low leaf of `nf`, `(index, low_nf, next_nf)`: the leaf with the
    /// greatest `low_nf < nf` (the sentinel's zero is the least). Then
    /// `next_nf` is zero or `nf < next_nf`. `AlreadyPresent` if `nf` is in the
    /// tree (zero included). Panics unless `nf` has `DIGEST_LEN` elements.
    /// `O(log n)`.
    pub fn low_leaf(&self, nf: &Digest<S::F>) -> Result<LowLeaf<S::F>, ImtError> {
        assert_eq!(
            nf.0.len(),
            S::DIGEST_LEN,
            "Imt: nf must have DIGEST_LEN elements"
        );
        let key = order_key(nf);
        if self.index.contains_key(&key) {
            return Err(ImtError::AlreadyPresent);
        }
        // The sentinel's zero key is the least key and `nf` is not zero, so a
        // smaller key always exists.
        let (_, &low) = self
            .index
            .range(..key)
            .next_back()
            .expect("the sentinel is below every non-zero nullifier");
        let (low_nf, next) = self.leaves[low as usize].clone();
        Ok((low, low_nf, next))
    }

    /// The path of leaf `index`. Panics unless `index < 2^depth`.
    pub fn path(&self, index: u64) -> MerklePath<S::F> {
        self.tree.path(index)
    }

    /// The number of used leaves, the sentinel included (so at least 1).
    #[allow(clippy::len_without_is_empty)] // never empty: the sentinel
    pub fn len(&self) -> usize {
        self.leaves.len()
    }

    /// `(nf, next)` of leaf `index`, `None` if the position is unused.
    pub fn leaf(&self, index: u64) -> Option<ImtEntry<S::F>> {
        self.leaves.get(usize::try_from(index).ok()?).cloned()
    }
}
