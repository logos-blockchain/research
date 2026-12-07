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
    nullifier_key, public_key, reward_nonce,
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
    /// The nullifier key of the note (`DIGEST_LEN` elements), from which its
    /// public key derives.
    pub nf_sk: Vec<F>,
    /// The staking secret key of the note (`SECRET_LEN` elements).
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
    /// Public key of the leader reward note, unrelated to the winning note.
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
    assert_eq!(
        w.nf_sk.len(),
        S::DIGEST_LEN,
        "check_pol: nf_sk must have DIGEST_LEN elements"
    );
    let set_path = |nodes: &[Digest<S::F>]| MerklePath {
        nodes: nodes.to_vec(),
        selectors: w.set_selectors.clone(),
    };

    // Every derivation first, as in the circuit, so that a witness of another
    // shape panics whatever the violation.
    // The note (pol_lib.circom:56-71): its public key from the nullifier key.
    let nf_key = Digest(w.nf_sk.clone());
    let pk = public_key::<S>(&nf_key.0);
    let stake_pk = public_key::<S>(&w.staking_sk);
    let cm = note_commitment::<S>(w.value, &w.nonce, &pk, &stake_pk);
    // Aged membership (:76-95).
    let cm_root_aged = path_root::<S>(&cm, &w.cm_aged_path);
    let aged_leaf = eligible_leaf::<S>(&cm_root_aged, &w.nf_root_aged);
    let aged_root = path_root::<S>(&aged_leaf, &set_path(&w.set_aged_path));
    // Lottery ticket (:99-103).
    let ticket = lottery_ticket::<S>(&p.epoch_nonce, p.slot, &cm, &w.staking_sk);
    // Nullifier (:180-182) and latest membership of the low leaf (:193-218),
    // with the same set selectors as the aged path.
    let nf = note_nullifier::<S>(&cm, &nf_key);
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
    if aged_root != p.eligible_aged {
        return Err(NotAged);
    }
    // 2. The ticket wins (:106-116).
    if !wins::<S>(&ticket, w.value, &p.t0, &p.t1) {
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

/// An honest instance and its latest ledger. The note has a uniform value in
/// `[2^20, 2^40)` and the inferred total stake is a quarter of it (`α = 4`), so
/// a nonce wins with probability ≈ 0.13; the nonce is drawn again until the
/// note wins. The ledger has [`NUM_SETS`] note sets, each with decoy
/// commitments and a spent nullifier; the note is in a random set among
/// decoys. The aged state is a snapshot taken before one more commitment is
/// appended to, and one more nullifier inserted into, every set: every aged
/// root differs from its latest counterpart. The note is unspent; the spent
/// nullifiers are random digests.
pub fn build_pol<S: Suite>(rng: &mut impl Rng) -> (Ledger<S>, PolPublic<S::F>, PolWitness<S::F>) {
    // The note and the lottery.
    let nf_sk = nullifier_key::<S>(&random_elems::<S>(rng, S::SECRET_LEN));
    let staking_sk = random_elems::<S>(rng, S::SECRET_LEN);
    let value: u64 = rng.random_range(1 << 20..1 << 40);
    let (t0, t1) = lottery_constants::<S>(value / 4);
    let epoch_nonce = random_digest::<S>(rng);
    let slot: u64 = rng.random();
    let pk = public_key::<S>(&nf_sk.0);
    let stake_pk = public_key::<S>(&staking_sk);
    let (nonce, cm) = loop {
        let nonce = random_digest::<S>(rng);
        let cm = note_commitment::<S>(value, &nonce, &pk, &stake_pk);
        let ticket = lottery_ticket::<S>(&epoch_nonce, slot, &cm, &staking_sk);
        if wins::<S>(&ticket, value, &t0, &t1) {
            break (nonce, cm);
        }
    };

    // Aged state: in every set a decoy, the note (in set `set` only), a
    // decoy, and a spent nullifier.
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
    let aged = ledger.snapshot();
    // Latest state: later appends and spends in every set.
    for s in 0..NUM_SETS {
        ledger.append_note(s, random_digest::<S>(rng));
        ledger
            .spend(s, random_digest::<S>(rng))
            .expect("a random nullifier is fresh");
    }

    let nf = note_nullifier::<S>(&cm, &nf_sk);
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
    let witness = PolWitness {
        nf_sk: nf_sk.0,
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
        reward_randomness: random_elems::<S>(rng, S::SECRET_LEN),
    };
    (ledger, public, witness)
}
