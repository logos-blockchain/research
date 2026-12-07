//! Proof of Quota (spec §8): the relation of `blend/poq.circom`
//! (`ProofOfQuota(20, 20, 40)`) over digests, and a builder of honest
//! instances.
//!
//! A node proves that it may emit the `index`-th Blend message of the epoch
//! under one of three roles — a registered core node, a would-be leader of
//! the frozen stake distribution, or a PoW winner — and outputs a key
//! nullifier that is the same for every proof of the same key and index.
//! `check_poq` checks a statement natively and returns the key nullifier, or
//! the first violated constraint in the order of spec §8.5. Every branch is
//! derived whatever the role, as in the circuit: a witness of another shape in
//! any branch (path or digest lengths) is not a witness of the statement, and
//! the checker panics on it.

use std::fmt;

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    Digest, Dst, Limbs, MerklePath, SparseTree, Suite, digest_lt, imt_leaf, path_root, ticket_int,
    vrf_order,
};
use rand::{Rng, RngExt};

use crate::ledger::NOTE_SET_DEPTH;
use crate::notes::{note_nullifier, public_key};
use crate::pol::{AgedNote, WinningNote, aged_ledger, winning_note, would_win_leadership};
use crate::random::{random_digest, random_elems};

/// Depth of the core-node key tree (circom `nLevelsPK`).
pub const CORE_DEPTH: usize = 20;
/// Bits of the index and of the quotas (circom `bitsQuota`).
pub const QUOTA_BITS: u32 = 20;
/// Depth of the PoL paths: commitment tree, nullifier IMT and eligible tree
/// (circom `depth_merkle_tree`).
pub const DEPTH: usize = 40;

const _: () = assert!(DEPTH == NOTE_SET_DEPTH && DEPTH == crate::pol::DEPTH);

/// The role a proof is made under (circom `selector`: 0, 1, 2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum QuotaRole {
    /// A core node whose key is registered under `core_root`.
    Core,
    /// A node with a note that would win a slot of the window under the frozen
    /// stake distribution.
    Leader,
    /// A node with a PoW nonce below the difficulty.
    Pow,
}

/// Public inputs, in the circom order (`poq.circom:212`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqPublic<F> {
    pub core_quota: u32,
    pub leader_quota: u32,
    pub pow_quota: u32,
    /// Root of the core-node key tree (depth [`CORE_DEPTH`]).
    pub core_root: Digest<F>,
    /// First half of the Blend one-time signature key; no constraint uses it.
    pub k_part_one: [u8; 16],
    /// Second half of the Blend one-time signature key; no constraint uses it.
    pub k_part_two: [u8; 16],
    pub pol_epoch_nonce: Digest<F>,
    /// Lottery constant `t0` (spec §4.2), in `[0, VRF_order)`.
    pub pol_t0: BigUint,
    /// Lottery constant `t1_pub` (spec §4.2), in `[0, VRF_order)`.
    pub pol_t1: BigUint,
    /// First slot of the window `pol_sl` lies in.
    pub pol_window_first_slot: u64,
    /// Last slot of the window `pol_sl` lies in.
    pub pol_window_last_slot: u64,
    /// Eligible root when the stake distribution was frozen.
    pub pol_eligible_aged: Digest<F>,
    /// PoW threshold, in `[0, VRF_order)`.
    pub pow_blend_difficulty: BigUint,
}

/// The PoL branch of the witness: the aged side of a PoL witness (spec §7.2)
/// and its slot, with the low leaf taken in the nullifier IMT of the set at
/// the freeze.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqPolBranch<F> {
    /// The slot the note would win; it must lie in the public window.
    pub pol_sl: u64,
    /// The nullifier key of the note (`SECRET_LEN` elements; circom
    /// `pol_nullifier_key`), from which its public key and its nullifier
    /// derive.
    pub nf_key: Vec<F>,
    /// The staking secret key of the note (`SECRET_LEN` elements).
    pub staking_sk: Vec<F>,
    pub value: u64,
    pub nonce: Digest<F>,
    /// Position of the note set in the eligible tree.
    pub set_selectors: Vec<bool>,
    /// Path of the note commitment to the aged commitment root of its set.
    pub cm_aged_path: MerklePath<F>,
    /// Nodes of the path of the set leaf to `pol_eligible_aged`.
    pub set_aged_path: Vec<Digest<F>>,
    /// The greatest nullifier of the set at the freeze below the note
    /// nullifier.
    pub low_leaf_nf: Digest<F>,
    /// The next greater nullifier of the set at the freeze, zero if none.
    pub low_leaf_next_nf: Digest<F>,
    /// Path of the low leaf to the aged nullifier root of the set.
    pub low_leaf_path: MerklePath<F>,
}

/// Private witness: the role, the index, and the three branches, each of the
/// statement's shape whatever the role.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PoqWitness<F> {
    pub role: QuotaRole,
    /// The message index, below the quota of the role.
    pub index: u32,
    /// The core-node secret key (`SECRET_LEN` elements), from which the
    /// `zk_id` derives.
    pub core_sk: Vec<F>,
    /// Path of the `zk_id` to `core_root` ([`CORE_DEPTH`] levels).
    pub core_path: MerklePath<F>,
    pub pol: PoqPolBranch<F>,
    /// The PoW nonce (`SECRET_LEN` elements).
    pub pow_nonce: Vec<F>,
}

/// A violated constraint.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PoqViolation {
    /// `pol_sl` is outside `[pol_window_first_slot, pol_window_last_slot]`.
    SlotOutOfWindow,
    /// `index` is not below the quota of the role, or one of them is not
    /// below `2^QUOTA_BITS`.
    IndexOverQuota,
    /// Core: the `zk_id` is not under `core_root`.
    NotRegistered,
    /// Leader: the note is not under `pol_eligible_aged`, loses the lottery,
    /// or was spent at the freeze.
    NotLeader,
    /// PoW: the PoW ticket is not below `pow_blend_difficulty`.
    PowNotWinning,
    /// `pol_t0`, `pol_t1` or `pow_blend_difficulty` is not below `VRF_order`,
    /// or the quota of a role other than the selected one is not below `p`
    /// (it has no encoding as one element; the selected quota is
    /// range-checked by `IndexOverQuota`).
    PublicOutOfRange,
}

impl fmt::Display for PoqViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::SlotOutOfWindow => "pol_sl outside the slot window",
            Self::IndexOverQuota => "index not below the quota of the role",
            Self::NotRegistered => "zk_id not under core_root",
            Self::NotLeader => "note not a leader at the freeze",
            Self::PowNotWinning => "PoW ticket not below the difficulty",
            Self::PublicOutOfRange => {
                "pol_t0, pol_t1 or pow_blend_difficulty not below VRF_order, or a quota not below p"
            }
        })
    }
}

impl std::error::Error for PoqViolation {}

/// The quota of `role`.
fn quota_of<F>(p: &PoqPublic<F>, role: QuotaRole) -> u32 {
    match role {
        QuotaRole::Core => p.core_quota,
        QuotaRole::Leader => p.leader_quota,
        QuotaRole::Pow => p.pow_quota,
    }
}

/// The PoW ticket: `hash(Empty, pow_nonce ‖ epoch_nonce)`.
fn pow_ticket<S: Suite>(pow_nonce: &[S::F], epoch_nonce: &Digest<S::F>) -> Digest<S::F> {
    S::hash(Dst::Empty, &[pow_nonce, &epoch_nonce.0].concat())
}

/// Checks the PoQ statement (spec §8.5) and returns the key nullifier, or the
/// first violation in this order: `pol_t0`, `pol_t1` or
/// `pow_blend_difficulty` out of range, or the quota of another role than the
/// selected one not below `p`; `pol_sl` outside the window;
/// `index` not below the role's quota (or either not below `2^20`); the role
/// check — `NotRegistered`, `NotLeader` or `PowNotWinning` for the selected
/// role only. After the range check this is the order of the circom source.
/// `k_part_one` and `k_part_two` take no part. Panics on a witness of another
/// shape in any branch: paths of other than [`CORE_DEPTH`] (core) or
/// [`DEPTH`] (PoL) levels, digests or secrets of other lengths.
pub fn check_poq<S: Suite>(
    p: &PoqPublic<S::F>,
    w: &PoqWitness<S::F>,
) -> Result<Digest<S::F>, PoqViolation> {
    use PoqViolation::*;
    use QuotaRole::*;

    assert!(
        [&p.core_root, &p.pol_epoch_nonce, &p.pol_eligible_aged]
            .iter()
            .all(|d| d.0.len() == S::DIGEST_LEN),
        "check_poq: core_root, pol_epoch_nonce and pol_eligible_aged must have DIGEST_LEN elements"
    );
    assert!(
        w.core_path.nodes.len() == CORE_DEPTH && w.core_path.selectors.len() == CORE_DEPTH,
        "check_poq: core_path must have CORE_DEPTH levels"
    );
    let pol = &w.pol;
    assert!(
        [&pol.cm_aged_path, &pol.low_leaf_path]
            .iter()
            .all(|path| path.nodes.len() == DEPTH && path.selectors.len() == DEPTH)
            && pol.set_selectors.len() == DEPTH
            && pol.set_aged_path.len() == DEPTH,
        "check_poq: PoL paths must have DEPTH levels"
    );
    // The PoW ticket hashes pow_nonce whatever its length, and the three
    // keys share one input of the selection randomness: their lengths are
    // checked here.
    assert!(
        w.core_sk.len() == S::SECRET_LEN && w.pow_nonce.len() == S::SECRET_LEN,
        "check_poq: core_sk and pow_nonce must have SECRET_LEN elements"
    );

    // Every branch is derived, whatever the role (poq.circom:100-182).
    // Core: zk_id under core_root (:100-115).
    let zk_id = public_key::<S>(&w.core_sk);
    let registered = path_root::<S>(&zk_id, &w.core_path) == p.core_root;
    // Leader: the aged nullifier root from the low leaf (:118-132), the note
    // would win against pol_eligible_aged (:137-153), and its nullifier is
    // not in the IMT at the freeze (:156-173).
    let nf_root_aged = path_root::<S>(
        &imt_leaf::<S>(&pol.low_leaf_nf, &pol.low_leaf_next_nf),
        &pol.low_leaf_path,
    );
    let set_aged_path = MerklePath {
        nodes: pol.set_aged_path.clone(),
        selectors: pol.set_selectors.clone(),
    };
    let would_win = would_win_leadership::<S>(
        pol.pol_sl,
        &p.pol_epoch_nonce,
        &p.pol_t0,
        &p.pol_t1,
        &p.pol_eligible_aged,
        &AgedNote {
            nf_key: &pol.nf_key,
            staking_sk: &pol.staking_sk,
            value: pol.value,
            nonce: &pol.nonce,
            cm_aged_path: &pol.cm_aged_path,
            nf_root_aged: &nf_root_aged,
            set_aged_path: &set_aged_path,
        },
    );
    let nf = note_nullifier::<S>(&would_win.cm, &pol.nf_key);
    let zero = Digest(vec![S::F::ZERO; S::DIGEST_LEN]);
    let unspent_at_freeze = digest_lt(&pol.low_leaf_nf, &nf)
        && (pol.low_leaf_next_nf == zero || digest_lt(&nf, &pol.low_leaf_next_nf));
    let leader = would_win.aged && would_win.wins && unspent_at_freeze;
    // PoW (:176-182).
    let pow_wins = ticket_int::<S>(&pow_ticket::<S>(&w.pow_nonce, &p.pol_epoch_nonce))
        < p.pow_blend_difficulty;

    // 0. The lottery constants and the difficulty are below VRF_order, and
    // the quotas of the other roles below p (the selected one: step 2).
    let order = vrf_order::<S>();
    let other_quota_over_p = [Core, Leader, Pow]
        .into_iter()
        .any(|r| r != w.role && u64::from(quota_of(p, r)) >= S::F::ORDER_U64);
    if p.pol_t0 >= order
        || p.pol_t1 >= order
        || p.pow_blend_difficulty >= order
        || other_quota_over_p
    {
        return Err(PublicOutOfRange);
    }
    // 1. first ≤ pol_sl ≤ last, as 64-bit integers (:84-88).
    if !(p.pol_window_first_slot <= pol.pol_sl && pol.pol_sl <= p.pol_window_last_slot) {
        return Err(SlotOutOfWindow);
    }
    // 2. SafeLessThan(20): index and the role's quota below 2^20, and
    // index < quota (:91-97).
    let quota = quota_of(p, w.role);
    if !(quota >> QUOTA_BITS == 0 && w.index >> QUOTA_BITS == 0 && w.index < quota) {
        return Err(IndexOverQuota);
    }
    // 3. The selected role's check (:185-188).
    match w.role {
        Core if !registered => return Err(NotRegistered),
        Leader if !leader => return Err(NotLeader),
        Pow if !pow_wins => return Err(PowNotWinning),
        _ => {}
    }

    // Key nullifier (:191-208), from an index below 2^20, so below p.
    let key = match w.role {
        Core => &w.core_sk,
        Leader => &pol.staking_sk,
        Pow => &w.pow_nonce,
    };
    let x = match w.role {
        Leader => {
            let mut x = Limbs::<S::F>::from_u64(pol.pol_sl).0;
            x.resize(S::DIGEST_LEN, S::F::ZERO);
            x
        }
        Core | Pow => p.pol_epoch_nonce.0.clone(),
    };
    let input = [&key[..], &[S::F::from_u32(w.index)], &x].concat();
    let selection_randomness = S::hash(Dst::SelectionRandomnessV1, &input);
    Ok(S::hash(Dst::KeyNullifierV1, &selection_randomness.0))
}

/// Registered keys in the core tree of [`build_poq`], the node's included.
const CORE_KEYS: u64 = 4;

/// An honest instance of `role`. Public inputs: quotas uniform in
/// `[1, 2^20)`, a core tree of `CORE_KEYS` (4) registered keys, PoL inputs as
/// [`crate::pol::build_pol`]'s aged state (the note of value in `[2^20, 2^40)`
/// with `α = 4`), a window of up to `2^16` slots on each side of the note's
/// slot, a difficulty of `VRF_order / 16`, and random `k_part_*`. The index is
/// uniform below the role's quota. The selected branch is honest; the other
/// two hold random data of the statement's shape that fails their checks (a
/// random core key and path; the note's slot with random keys, note, paths
/// and low leaf; a PoW nonce redrawn until it loses), so that the witness is
/// valid for `role` only.
pub fn build_poq<S: Suite>(
    rng: &mut impl Rng,
    role: QuotaRole,
) -> (PoqPublic<S::F>, PoqWitness<S::F>) {
    let core_quota = rng.random_range(1..1 << QUOTA_BITS);
    let leader_quota = rng.random_range(1..1 << QUOTA_BITS);
    let pow_quota = rng.random_range(1..1 << QUOTA_BITS);

    // Core: the node's key among the registered keys.
    let mut core_sk = random_elems::<S>(rng, S::SECRET_LEN);
    let position = rng.random_range(0..CORE_KEYS);
    let mut core_tree = SparseTree::<S>::new(CORE_DEPTH);
    for i in 0..CORE_KEYS {
        let key = if i == position {
            public_key::<S>(&core_sk)
        } else {
            random_digest::<S>(rng)
        };
        core_tree.set(i, key);
    }
    let mut core_path = core_tree.path(position);

    // Leader: a winning note in the aged state, unspent at the freeze.
    let WinningNote {
        nf_key,
        staking_sk,
        value,
        nonce,
        cm,
        t0,
        t1,
        epoch_nonce,
        slot,
    } = winning_note::<S>(rng);
    let (ledger, set, index) = aged_ledger::<S>(rng, &cm);
    let low = ledger
        .low_leaf(set, &note_nullifier::<S>(&cm, &nf_key))
        .expect("the note is unspent");
    let set_path = ledger.set_path(set);
    let mut pol = PoqPolBranch {
        pol_sl: slot,
        nf_key,
        staking_sk,
        value,
        nonce,
        set_selectors: set_path.selectors,
        cm_aged_path: ledger.cm_path(set, index),
        set_aged_path: set_path.nodes,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
    };
    let window_first = slot.saturating_sub(rng.random_range(0..1 << 16));
    let window_last = slot.saturating_add(rng.random_range(0..1 << 16));

    // PoW: a nonce that wins exactly when the role is PoW.
    let pow_blend_difficulty = vrf_order::<S>() / 16u32;
    let pow_nonce = loop {
        let nonce = random_elems::<S>(rng, S::SECRET_LEN);
        let wins = ticket_int::<S>(&pow_ticket::<S>(&nonce, &epoch_nonce)) < pow_blend_difficulty;
        if wins == (role == QuotaRole::Pow) {
            break nonce;
        }
    };

    // The other branches: random data of the statement's shape.
    if role != QuotaRole::Core {
        core_sk = random_elems::<S>(rng, S::SECRET_LEN);
        core_path = random_path::<S>(rng, CORE_DEPTH);
    }
    if role != QuotaRole::Leader {
        let cm_aged_path = random_path::<S>(rng, DEPTH);
        let low_leaf_path = random_path::<S>(rng, DEPTH);
        let set_aged_path = random_path::<S>(rng, DEPTH);
        pol = PoqPolBranch {
            pol_sl: slot,
            nf_key: random_elems::<S>(rng, S::SECRET_LEN),
            staking_sk: random_elems::<S>(rng, S::SECRET_LEN),
            value: rng.random(),
            nonce: random_digest::<S>(rng),
            set_selectors: set_aged_path.selectors,
            cm_aged_path,
            set_aged_path: set_aged_path.nodes,
            low_leaf_nf: random_digest::<S>(rng),
            low_leaf_next_nf: random_digest::<S>(rng),
            low_leaf_path,
        };
    }

    let mut k_part_one = [0u8; 16];
    let mut k_part_two = [0u8; 16];
    rng.fill_bytes(&mut k_part_one);
    rng.fill_bytes(&mut k_part_two);
    let public = PoqPublic {
        core_quota,
        leader_quota,
        pow_quota,
        core_root: core_tree.root(),
        k_part_one,
        k_part_two,
        pol_epoch_nonce: epoch_nonce,
        pol_t0: t0,
        pol_t1: t1,
        pol_window_first_slot: window_first,
        pol_window_last_slot: window_last,
        pol_eligible_aged: ledger.eligible_root(),
        pow_blend_difficulty,
    };
    let quota = quota_of(&public, role);
    let witness = PoqWitness {
        role,
        index: rng.random_range(0..quota),
        core_sk,
        core_path,
        pol,
        pow_nonce,
    };
    (public, witness)
}

/// A path of `depth` random nodes and selectors.
fn random_path<S: Suite>(rng: &mut impl Rng, depth: usize) -> MerklePath<S::F> {
    MerklePath {
        nodes: (0..depth).map(|_| random_digest::<S>(rng)).collect(),
        selectors: (0..depth).map(|_| rng.random()).collect(),
    }
}
