//! Merkle paths, the sparse Merkle tree and the nullifier indexed Merkle tree
//! (spec §3).

use std::collections::BTreeMap;
use std::fmt;

use p3_field::PrimeCharacteristicRing;

use crate::encode::digest_lt;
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
pub fn imt_leaf<S: Suite>(nf: &Digest<S::F>, next: &Digest<S::F>) -> Digest<S::F> {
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
    /// tree (zero included).
    pub fn low_leaf(&self, nf: &Digest<S::F>) -> Result<LowLeaf<S::F>, ImtError> {
        let mut low = 0;
        for (i, (leaf_nf, _)) in self.leaves.iter().enumerate() {
            if leaf_nf == nf {
                return Err(ImtError::AlreadyPresent);
            }
            if digest_lt(leaf_nf, nf) && digest_lt(&self.leaves[low].0, leaf_nf) {
                low = i;
            }
        }
        let (low_nf, next) = self.leaves[low].clone();
        Ok((low as u64, low_nf, next))
    }

    /// The path of leaf `index`. Panics unless `index < 2^depth`.
    pub fn path(&self, index: u64) -> MerklePath<S::F> {
        self.tree.path(index)
    }
}
