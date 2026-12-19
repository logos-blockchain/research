//! Proof of Leadership (spec §7): the relation of `mantle/pol_lib.circom`
//! (`proof_of_leadership(40)`, with `would_win_leadership`) over digests, and
//! a builder of honest instances.
//!
//! `check_pol` checks a statement natively and returns its outputs, or the
//! first violated constraint in the order of spec §7. A witness of another
//! shape (path or digest lengths) is not a witness of the statement: the
//! checker panics on it.

use std::fmt;

use num_bigint::BigUint;
use p3_field::PrimeCharacteristicRing;
use pq_primitives::{
    Digest, MerklePath, Suite, digest_lt, imt_leaf, lottery_constants, path_root, vrf_order, wins,
};
use rand::{Rng, RngExt};

use crate::ledger::{ELIGIBLE_DEPTH, Ledger, NOTE_SET_DEPTH};
use crate::notes::{
    eligible_leaf, entropy_contribution, lottery_ticket, note_commitment, note_nullifier,
    nullifier_key, public_key, reward_nonce, reward_randomness,
};
use crate::random::{random_digest, random_elems};

/// Depth of every path: commitment, nullifier IMT and eligible tree.
pub const DEPTH: usize = 40;

const _: () = assert!(DEPTH == NOTE_SET_DEPTH && DEPTH == ELIGIBLE_DEPTH);

/// Public inputs, in the circom order (`mantle/pol.circom:6`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolPublic<F> {
    pub slot: u64,
    pub epoch_nonce: Digest<F>,
    /// Lottery constant `t0` (spec §4.2), in `[0, VRF_order)`.
    pub t0: BigUint,
    /// Lottery constant `t1_pub` (spec §4.2), in `[0, VRF_order)`.
    pub t1: BigUint,
    /// Eligible root when the stake distribution was frozen.
    pub eligible_aged: Digest<F>,
    /// Latest eligible root.
    pub eligible_latest: Digest<F>,
    /// The hash of the header of the proposed block; no constraint uses it.
    pub msg: [u8; 32],
    /// Value of the leader reward note.
    pub reward_value: u64,
}

/// Private witness.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolWitness<F> {
    /// The nullifier key of the note (`SECRET_LEN` elements; circom
    /// `nf_sk`), from which its public key and its nullifier derive.
    pub nf_key: Vec<F>,
    /// The staking secret key of the note (`SECRET_LEN` elements); the wallet
    /// default is `staking_sk = nf_key` (cold staking, `stake_pk = pk`).
    pub staking_sk: Vec<F>,
    pub value: u64,
    pub nonce: Digest<F>,
    /// Position of the note set in the eligible tree, for both the aged and
    /// the latest paths.
    pub set_selectors: Vec<bool>,
    /// Path of the note commitment to the aged commitment root of its set.
    pub cm_aged_path: MerklePath<F>,
    /// Nullifier root of the set when the stake distribution was frozen.
    pub nf_root_aged: Digest<F>,
    /// Nodes of the path of the set leaf to `eligible_aged`.
    pub set_aged_path: Vec<Digest<F>>,
    /// The greatest nullifier of the set below the note nullifier.
    pub low_leaf_nf: Digest<F>,
    /// The next greater nullifier of the set, zero if none.
    pub low_leaf_next_nf: Digest<F>,
    /// Path of the low leaf to the latest nullifier root of the set.
    pub low_leaf_path: MerklePath<F>,
    /// Latest commitment root of the set.
    pub cm_root_latest: Digest<F>,
    /// Nodes of the path of the set leaf to `eligible_latest`.
    pub set_latest_path: Vec<Digest<F>>,
    /// Public key and staking key of the leader reward note, free of the
    /// winning note.
    pub reward_public_key: Digest<F>,
    /// Randomness of the reward nonce (`SECRET_LEN` elements).
    pub reward_randomness: Vec<F>,
}

/// Statement outputs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PolOutputs<F> {
    pub entropy_contribution: Digest<F>,
    /// Commitment of the leader reward note.
    pub reward_commitment: Digest<F>,
}

/// A violated constraint.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PolViolation {
    /// The note is not under `eligible_aged`.
    NotAged,
    /// The note does not win the lottery.
    LosesLottery,
    /// The low leaf is not under `eligible_latest` (in the note's set).
    NotLatest,
    /// The low leaf nullifier is not below the note nullifier.
    LowLeafNotBelow,
    /// The next nullifier of the low leaf is neither zero nor above the note
    /// nullifier.
    NextLeafNotAbove,
    /// `t0` or `t1` is not below `VRF_order`.
    PublicOutOfRange,
}

impl fmt::Display for PolViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NotAged => "note not under eligible_aged",
            Self::LosesLottery => "note loses the lottery",
            Self::NotLatest => "low leaf not under eligible_latest",
            Self::LowLeafNotBelow => "low leaf nullifier not below the note nullifier",
            Self::NextLeafNotAbove => "next nullifier neither zero nor above the note nullifier",
            Self::PublicOutOfRange => "t0 or t1 not below VRF_order",
        })
    }
}

impl std::error::Error for PolViolation {}

/// The note of `would_win_leadership` (`pol_lib.circom:30-47`) and its aged
/// witness: the nullifier root of its set in the aged state, and the path of
/// the set leaf (with the set selectors) to `eligible_aged`.
pub(crate) struct AgedNote<'a, F> {
    pub nf_key: &'a [F],
    pub staking_sk: &'a [F],
    pub value: u64,
    pub nonce: &'a Digest<F>,
    pub cm_aged_path: &'a MerklePath<F>,
    pub nf_root_aged: &'a Digest<F>,
    pub set_aged_path: &'a MerklePath<F>,
}

/// What `would_win_leadership` derives: the note commitment, whether the note
/// is under `eligible_aged`, and whether its ticket wins.
pub(crate) struct WouldWin<F> {
    pub cm: Digest<F>,
    pub aged: bool,
    pub wins: bool,
}

/// `would_win_leadership` (`pol_lib.circom:30-119`, spec §7.4): the note
/// commitment from the nullifier key (its public key) and the staking secret
/// key (its staking key), its aged membership, and its lottery ticket at
/// `slot` against `t0`, `t1` (taken modulo `VRF_order`; the caller checks
/// their range). Shared by PoL and PoQ. Panics on inputs of another shape.
pub(crate) fn would_win_leadership<S: Suite>(
    slot: u64,
    epoch_nonce: &Digest<S::F>,
    t0: &BigUint,
    t1: &BigUint,
    eligible_aged: &Digest<S::F>,
    note: &AgedNote<'_, S::F>,
) -> WouldWin<S::F> {
    // The note (:56-71): its public key from the nullifier key.
    let pk = public_key::<S>(note.nf_key);
    let stake_pk = public_key::<S>(note.staking_sk);
    let cm = note_commitment::<S>(note.value, note.nonce, &pk, &stake_pk);
    // Aged membership (:76-95).
    let cm_root_aged = path_root::<S>(&cm, note.cm_aged_path);
    let aged_leaf = eligible_leaf::<S>(&cm_root_aged, note.nf_root_aged);
    let aged = path_root::<S>(&aged_leaf, note.set_aged_path) == *eligible_aged;
    // Lottery ticket and threshold (:99-116).
    let ticket = lottery_ticket::<S>(epoch_nonce, slot, &cm, note.staking_sk);
    let wins = wins::<S>(&ticket, note.value, t0, t1);
    WouldWin { cm, aged, wins }
}

/// Checks the PoL statement (spec §7.5) and returns its outputs, or the first
/// violation in this order: `t0` or `t1` out of range, note not under
/// `eligible_aged`, losing ticket, low leaf not under `eligible_latest`, low
/// leaf nullifier not below the note nullifier, next nullifier neither zero
/// nor above it. After the range check this is the order of the circom
/// source. `msg` takes no part. Panics on a witness of another shape: paths of
/// other than [`DEPTH`] levels, digests or secrets of other lengths.
pub fn check_pol<S: Suite>(
    p: &PolPublic<S::F>,
    w: &PolWitness<S::F>,
) -> Result<PolOutputs<S::F>, PolViolation> {
    use PolViolation::*;

    assert!(
        [&p.epoch_nonce, &p.eligible_aged, &p.eligible_latest]
            .iter()
            .all(|d| d.0.len() == S::DIGEST_LEN),
        "check_pol: epoch_nonce, eligible_aged and eligible_latest must have DIGEST_LEN elements"
    );
    assert!(
        [&w.cm_aged_path, &w.low_leaf_path]
            .iter()
            .all(|path| path.nodes.len() == DEPTH && path.selectors.len() == DEPTH)
            && w.set_selectors.len() == DEPTH
            && w.set_aged_path.len() == DEPTH
            && w.set_latest_path.len() == DEPTH,
        "check_pol: paths must have DEPTH levels"
    );
    let set_path = |nodes: &[Digest<S::F>]| MerklePath {
        nodes: nodes.to_vec(),
        selectors: w.set_selectors.clone(),
    };

    // Every derivation first, as in the circuit, so that a witness of another
    // shape panics whatever the violation.
    // The note, its aged membership and its ticket (:56-119).
    let set_aged_path = set_path(&w.set_aged_path);
    let would_win = would_win_leadership::<S>(
        p.slot,
        &p.epoch_nonce,
        &p.t0,
        &p.t1,
        &p.eligible_aged,
        &AgedNote {
            nf_key: &w.nf_key,
            staking_sk: &w.staking_sk,
            value: w.value,
            nonce: &w.nonce,
            cm_aged_path: &w.cm_aged_path,
            nf_root_aged: &w.nf_root_aged,
            set_aged_path: &set_aged_path,
        },
    );
    let cm = would_win.cm;
    // Nullifier (:180-182) and latest membership of the low leaf (:193-218),
    // with the same set selectors as the aged path.
    let nf = note_nullifier::<S>(&cm, &w.nf_key);
    let low_leaf = imt_leaf::<S>(&w.low_leaf_nf, &w.low_leaf_next_nf);
    let nf_root_latest = path_root::<S>(&low_leaf, &w.low_leaf_path);
    let latest_leaf = eligible_leaf::<S>(&w.cm_root_latest, &nf_root_latest);
    let latest_root = path_root::<S>(&latest_leaf, &set_path(&w.set_latest_path));
    // Outputs (:238-260): the reward note has the reward key as both keys.
    let entropy_contribution = entropy_contribution::<S>(p.slot, &cm, &w.staking_sk);
    let reward_nonce = reward_nonce::<S>(p.slot, &w.reward_randomness);
    let reward_commitment = note_commitment::<S>(
        p.reward_value,
        &reward_nonce,
        &w.reward_public_key,
        &w.reward_public_key,
    );

    // 0. The lottery constants are below VRF_order.
    let order = vrf_order::<S>();
    if p.t0 >= order || p.t1 >= order {
        return Err(PublicOutOfRange);
    }
    // 1. The note is under eligible_aged (:95).
    if !would_win.aged {
        return Err(NotAged);
    }
    // 2. The ticket wins (:106-116).
    if !would_win.wins {
        return Err(LosesLottery);
    }
    // 3. The low leaf is under eligible_latest (:218-219).
    if latest_root != p.eligible_latest {
        return Err(NotLatest);
    }
    // 4. low_nf < nf (:224-227).
    if !digest_lt(&w.low_leaf_nf, &nf) {
        return Err(LowLeafNotBelow);
    }
    // 5. next_nf = 0 or nf < next_nf (:229-234).
    let zero = Digest(vec![S::F::ZERO; S::DIGEST_LEN]);
    if w.low_leaf_next_nf != zero && !digest_lt(&nf, &w.low_leaf_next_nf) {
        return Err(NextLeafNotAbove);
    }

    Ok(PolOutputs {
        entropy_contribution,
        reward_commitment,
    })
}

/// Note sets of the ledger of [`build_pol`].
const NUM_SETS: usize = 3;

/// A note that wins its lottery, with the lottery: see [`build_pol`].
pub(crate) struct WinningNote<F> {
    pub nf_key: Vec<F>,
    pub staking_sk: Vec<F>,
    pub value: u64,
    pub nonce: Digest<F>,
    pub cm: Digest<F>,
    pub t0: BigUint,
    pub t1: BigUint,
    pub epoch_nonce: Digest<F>,
    pub slot: u64,
}

/// A note of uniform value in `[2^20, 2^40)`, lottery constants for an
/// inferred total stake of a quarter of it, a uniform epoch nonce and slot,
/// and a nonce drawn again until the note wins. Shared by PoL and PoQ.
pub(crate) fn winning_note<S: Suite>(rng: &mut impl Rng) -> WinningNote<S::F> {
    let nf_key = nullifier_key::<S>(&random_elems::<S>(rng, S::SECRET_LEN));
    let staking_sk = random_elems::<S>(rng, S::SECRET_LEN);
    let value: u64 = rng.random_range(1 << 20..1 << 40);
    let (t0, t1) = lottery_constants::<S>(value / 4);
    let epoch_nonce = random_digest::<S>(rng);
    let slot: u64 = rng.random();
    let pk = public_key::<S>(&nf_key);
    let stake_pk = public_key::<S>(&staking_sk);
    loop {
        let nonce = random_digest::<S>(rng);
        let cm = note_commitment::<S>(value, &nonce, &pk, &stake_pk);
        let ticket = lottery_ticket::<S>(&epoch_nonce, slot, &cm, &staking_sk);
        if wins::<S>(&ticket, value, &t0, &t1) {
            return WinningNote {
                nf_key,
                staking_sk,
                value,
                nonce,
                cm,
                t0,
                t1,
                epoch_nonce,
                slot,
            };
        }
    }
}

/// A ledger of [`NUM_SETS`] note sets holding `cm` in a random set: in every
/// set a decoy, the note (in its set only), a decoy, and a spent random
/// nullifier. Returns the ledger, the note's set and its index in the set.
/// Shared by PoL (as the aged state) and PoQ.
pub(crate) fn aged_ledger<S: Suite>(
    rng: &mut impl Rng,
    cm: &Digest<S::F>,
) -> (Ledger<S>, usize, u64) {
    let set = rng.random_range(0..NUM_SETS);
    let mut ledger = Ledger::<S>::new();
    let mut index = 0;
    for s in 0..NUM_SETS {
        ledger.add_set();
        ledger.append_note(s, random_digest::<S>(rng));
        if s == set {
            index = ledger.append_note(s, cm.clone());
        }
        ledger.append_note(s, random_digest::<S>(rng));
        ledger
            .spend(s, random_digest::<S>(rng))
            .expect("a random nullifier is fresh");
    }
    (ledger, set, index)
}

/// An honest instance and its latest ledger. The note has a uniform value in
/// `[2^20, 2^40)` and the inferred total stake is a quarter of it (`α = 4`), so
/// a nonce wins with probability ≈ 0.13; the nonce is drawn again until the
/// note wins. The ledger has `NUM_SETS` (3) note sets, each with decoy
/// commitments and a spent nullifier; the note is in a random set among
/// decoys. The aged state is a snapshot taken before one more commitment is
/// appended to, and one more nullifier inserted into, every set: every aged
/// root differs from its latest counterpart. The note is unspent; the spent
/// nullifiers are random digests. The reward randomness is the wallet's
/// [`reward_randomness`] of `staking_sk` and the slot (spec §11.3).
pub fn build_pol<S: Suite>(rng: &mut impl Rng) -> (Ledger<S>, PolPublic<S::F>, PolWitness<S::F>) {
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
    let (mut ledger, set, index) = aged_ledger::<S>(rng, &cm);
    let aged = ledger.snapshot();
    // Latest state: later appends and spends in every set.
    for s in 0..NUM_SETS {
        ledger.append_note(s, random_digest::<S>(rng));
        ledger
            .spend(s, random_digest::<S>(rng))
            .expect("a random nullifier is fresh");
    }

    let nf = note_nullifier::<S>(&cm, &nf_key);
    let low = ledger.low_leaf(set, &nf).expect("the note is unspent");
    let aged_set_path = aged.set_path(set);
    let latest_set_path = ledger.set_path(set);
    debug_assert_eq!(aged_set_path.selectors, latest_set_path.selectors);

    let mut msg = [0u8; 32];
    rng.fill_bytes(&mut msg);
    let public = PolPublic {
        slot,
        epoch_nonce,
        t0,
        t1,
        eligible_aged: aged.eligible_root(),
        eligible_latest: ledger.eligible_root(),
        msg,
        reward_value: rng.random(),
    };
    let reward_randomness = reward_randomness::<S>(&staking_sk, slot);
    let witness = PolWitness {
        nf_key,
        staking_sk,
        value,
        nonce,
        set_selectors: aged_set_path.selectors,
        cm_aged_path: aged.cm_path(set, index),
        nf_root_aged: aged.set(set).nf_root(),
        set_aged_path: aged_set_path.nodes,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
        cm_root_latest: ledger.set(set).cm_root(),
        set_latest_path: latest_set_path.nodes,
        reward_public_key: random_digest::<S>(rng),
        reward_randomness,
    };
    (ledger, public, witness)
}
