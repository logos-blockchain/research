//! Toy ledger (spec §5.3), mirroring the Mantle ledger (logos-lips
//! `bedrock-mantle.md` § "Ledger", "Commitment Merkle Mountain Range",
//! "Nullifier Indexed Merkle Tree"; `cryptarchia-proof-of-leadership.md`
//! § "Eligible Sets"): note sets, each a commitment tree and a nullifier IMT,
//! and the eligible tree over the sets. It builds honest witnesses; it does
//! not validate transactions.

use pq_primitives::{Digest, Imt, ImtError, MerklePath, SparseTree, Suite};

use crate::notes::eligible_leaf;

/// Depth of the commitment tree and of the nullifier IMT of a note set.
pub const NOTE_SET_DEPTH: usize = 40;
/// Depth of the eligible tree (one leaf per note set).
pub const ELIGIBLE_DEPTH: usize = 40;

/// A note set: its commitments, in append order, at the leaves of a tree of
/// depth [`NOTE_SET_DEPTH`] (positions past the last commitment are zero; the
/// Mantle commitment MMR has the same root), and its nullifier IMT.
#[derive(Clone, Debug)]
pub struct NoteSet<S: Suite> {
    cms: SparseTree<S>,
    /// Number of appended commitments.
    cm_count: u64,
    nfs: Imt<S>,
}

/// Non-membership witness of a nullifier in a note set's IMT: the low leaf
/// `(low_nf, next_nf)`, its index and its path.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LowLeafWitness<F> {
    pub index: u64,
    pub low_nf: Digest<F>,
    pub next_nf: Digest<F>,
    pub path: MerklePath<F>,
}

impl<S: Suite> Default for NoteSet<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: Suite> NoteSet<S> {
    /// The empty set: no commitment, the IMT holding only its sentinel.
    pub fn new() -> Self {
        Self {
            cms: SparseTree::new(NOTE_SET_DEPTH),
            cm_count: 0,
            nfs: Imt::new(NOTE_SET_DEPTH),
        }
    }

    /// Appends `cm` and returns its index. Panics if the tree is full.
    pub fn append_note(&mut self, cm: Digest<S::F>) -> u64 {
        let index = self.cm_count;
        assert!(
            index >> NOTE_SET_DEPTH == 0,
            "NoteSet: commitment tree full"
        );
        self.cms.set(index, cm);
        self.cm_count += 1;
        index
    }

    /// Spends a note: inserts its nullifier into the IMT. Nothing changes on
    /// error.
    pub fn spend(&mut self, nf: Digest<S::F>) -> Result<(), ImtError> {
        self.nfs.insert(nf)
    }

    /// Root of the commitment tree.
    pub fn cm_root(&self) -> Digest<S::F> {
        self.cms.root()
    }

    /// Root of the nullifier IMT.
    pub fn nf_root(&self) -> Digest<S::F> {
        self.nfs.root()
    }

    /// Number of appended commitments.
    pub fn cm_count(&self) -> u64 {
        self.cm_count
    }

    /// The nullifier IMT.
    pub fn nfs(&self) -> &Imt<S> {
        &self.nfs
    }

    /// `eligible_leaf(cm_root, nf_root)`.
    pub fn eligible_leaf(&self) -> Digest<S::F> {
        eligible_leaf::<S>(&self.cm_root(), &self.nf_root())
    }

    /// Path of commitment `index` to [`NoteSet::cm_root`]. Panics unless
    /// `index < cm_count`.
    pub fn cm_path(&self, index: u64) -> MerklePath<S::F> {
        assert!(
            index < self.cm_count,
            "NoteSet: index past the last commitment"
        );
        self.cms.path(index)
    }

    /// Non-membership witness of `nf` against [`NoteSet::nf_root`];
    /// `AlreadyPresent` if `nf` is spent (or zero).
    pub fn low_leaf(&self, nf: &Digest<S::F>) -> Result<LowLeafWitness<S::F>, ImtError> {
        let (index, low_nf, next_nf) = self.nfs.low_leaf(nf)?;
        Ok(LowLeafWitness {
            index,
            low_nf,
            next_nf,
            path: self.nfs.path(index),
        })
    }
}

/// The note sets and the eligible tree of depth [`ELIGIBLE_DEPTH`], whose leaf
/// `i` is the [`NoteSet::eligible_leaf`] of set `i` (positions past the last
/// set are zero). Mutations go through the ledger, which keeps the eligible
/// tree in step. A [`Ledger::snapshot`] is the aged state of PoL.
#[derive(Clone, Debug)]
pub struct Ledger<S: Suite> {
    sets: Vec<NoteSet<S>>,
    eligible: SparseTree<S>,
}

impl<S: Suite> Default for Ledger<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: Suite> Ledger<S> {
    /// The ledger without note sets.
    pub fn new() -> Self {
        Self {
            sets: Vec::new(),
            eligible: SparseTree::new(ELIGIBLE_DEPTH),
        }
    }

    /// Adds an empty note set and returns its index. Panics if the eligible
    /// tree is full.
    pub fn add_set(&mut self) -> usize {
        let index = self.sets.len();
        assert!(
            (index as u64) >> ELIGIBLE_DEPTH == 0,
            "Ledger: eligible tree full"
        );
        self.sets.push(NoteSet::new());
        self.refresh(index);
        index
    }

    /// Appends `cm` to set `set` and returns its index in the set.
    pub fn append_note(&mut self, set: usize, cm: Digest<S::F>) -> u64 {
        let index = self.set_mut(set).append_note(cm);
        self.refresh(set);
        index
    }

    /// Spends a note of set `set`: inserts `nf` into its IMT.
    pub fn spend(&mut self, set: usize, nf: Digest<S::F>) -> Result<(), ImtError> {
        self.set_mut(set).spend(nf)?;
        self.refresh(set);
        Ok(())
    }

    /// Note set `set`. Panics unless `set < num_sets`, as every method taking
    /// a set index.
    pub fn set(&self, set: usize) -> &NoteSet<S> {
        self.sets.get(set).expect("Ledger: no such note set")
    }

    /// Number of note sets.
    pub fn num_sets(&self) -> usize {
        self.sets.len()
    }

    /// Root of the eligible tree.
    pub fn eligible_root(&self) -> Digest<S::F> {
        self.eligible.root()
    }

    /// A copy of the current state, unaffected by later changes.
    pub fn snapshot(&self) -> Self {
        self.clone()
    }

    /// Path of commitment `index` of set `set` to the set's commitment root.
    pub fn cm_path(&self, set: usize, index: u64) -> MerklePath<S::F> {
        self.set(set).cm_path(index)
    }

    /// Path of the leaf of set `set` to [`Ledger::eligible_root`]; its
    /// selectors are the bits of `set`.
    pub fn set_path(&self, set: usize) -> MerklePath<S::F> {
        let _ = self.set(set); // panics on an unknown set
        self.eligible.path(set as u64)
    }

    /// Non-membership witness of `nf` in the IMT of set `set`.
    pub fn low_leaf(
        &self,
        set: usize,
        nf: &Digest<S::F>,
    ) -> Result<LowLeafWitness<S::F>, ImtError> {
        self.set(set).low_leaf(nf)
    }

    fn set_mut(&mut self, set: usize) -> &mut NoteSet<S> {
        self.sets.get_mut(set).expect("Ledger: no such note set")
    }

    /// Recomputes the eligible leaf of set `set`.
    fn refresh(&mut self, set: usize) {
        let leaf = self.set(set).eligible_leaf();
        self.eligible.set(set as u64, leaf);
    }
}
