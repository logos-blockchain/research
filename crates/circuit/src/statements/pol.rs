//! The PoL circuit (spec §7, `proof_of_leadership(40)`): one AIR per suite
//! proving the statement of §7.5 with the obligations of §2.6 O1 (canonical
//! digest order, canonical ticket digits, limb ranges), O3 (the threshold
//! and the ticket comparison), O4 (constant lanes: the hash part) and O5
//! (every root compared on all `D` elements, P5's zero test on all `D`).
//!
//! # Public values (O6)
//!
//! [`pol_public_layout`]: `slot` (`L` limbs), `epoch_nonce` (`D`), `t0`,
//! `t1` ([`vrf_limb_count`] = 6 / 10 limbs of `b` = 32 / 16 bits),
//! `eligible_aged`, `eligible_latest` (`D` each), `msg` (5 / 11, bound by
//! the transcript only), `reward_value` (`L` limbs), then the outputs
//! `entropy_contribution` and `reward_commitment` (`D` each).
//!
//! # The circuit, constraint by constraint
//!
//! - Range (§7.5 Range, O1): every limb of `slot` and `reward_value` is
//!   range-checked to `b` bits; `value`'s limbs by their split into
//!   multiplication limbs ([`from_encoding`]), which proves each `< 2^b`.
//! - Aged branch (§7.4, `aged_note`): `pk = hash(KDF, nf_key)`,
//!   `stake_pk = hash(KDF, staking_sk)`, `cm = hash(NOTE_CM_V1, value ‖
//!   nonce ‖ pk ‖ stake_pk)`, its 40-level path to `cm_root_aged`, the set
//!   leaf `hash(ELIGIBLE_SET_LEAF_V1, cm_root_aged ‖ nf_root_aged)` and its
//!   40-level path under `set_selectors` to `aged`.
//! - `ticket = hash(LEAD_V1, epoch_nonce ‖ slot ‖ cm ‖ staking_sk)`.
//! - P0 (`pol_lottery`): `t0`, `t1` split into multiplication limbs
//!   ([`from_encoding`]: each limb `< 2^b`), each `< VRF_order`
//!   ([`assert_below_vrf_order`], last borrow 0).
//! - P2 (`pol_lottery`, [`assert_wins`]): `r = threshold(v, t0, t1)`
//!   (O3: `v·(t0 + t1·v) = q·V + r`, `r < V`, `q < 2^128`), the ticket
//!   integer of the first `k` elements of `ticket` (canonical digits, O1),
//!   and `ticket_int < r` by a borrow chain whose last borrow is the
//!   constant 0.
//! - P1: `aged = eligible_aged` on every element (O5).
//! - `nf = hash(NOTE_NF_V1, cm ‖ nf_key)`; the IMT leaf `hash(
//!   NULLIFIER_IMT_LEAF_V1, low_nf ‖ next_nf)`, its 40-level path to
//!   `nf_root_latest`; the latest set leaf `hash(ELIGIBLE_SET_LEAF_V1,
//!   cm_root_latest ‖ nf_root_latest)` and its 40-level path under the
//!   same `set_selectors` wires (one set of bits: ports of both set paths)
//!   to `latest`.
//! - P3: `latest = eligible_latest` on every element (O5).
//! - P4 ([`assert_unspent`]): `low_nf < nf`, the one-hot form of the
//!   digest order (§2.6 O1: canonical selected elements, last borrow 0).
//! - P5 ([`assert_unspent`]): `z + lt − z·lt = 1` with `z` =
//!   [`digest_is_zero_bit`]`(next_nf)` (all `D` elements, O5) and `lt` the
//!   per-element bit `nf < next_nf` on the canonical limbs of every element
//!   of `nf` and `next_nf` (O1).
//! - Outputs: `entropy_contribution = hash(NONCE_CONTRIB_V1, slot ‖ cm ‖
//!   staking_sk)`, `reward_nonce = hash(REWARD_NONCE_V1, slot ‖
//!   reward_randomness)`, `reward_commitment = hash(NOTE_CM_V1,
//!   reward_value ‖ reward_nonce ‖ reward_public_key ‖ reward_public_key)`,
//!   each equal to its public output on every element.
//!
//! Every Merkle selector is a bit (the hash part's bit constraint), every
//! path is linked to its leaf's call. `msg` is a public value with no
//! constraint (`public_unconstrained`).
//!
//! # Shared with PoQ
//!
//! `aged_note` and `pol_lottery` (both crate-private) are the aged branch
//! and the lottery of `would_win_leadership` without the final checks:
//! PoQ's Leader branch (Q4) takes them with its own aged nullifier root and
//! comparison bits.

use std::ops::Range;

use p3_field::PrimeCharacteristicRing;
use pq_air::AirSuite;
use pq_primitives::{Dst, limb_layout};
use pq_statements::pol::{DEPTH, PolOutputs, PolPublic, PolViolation, PolWitness, check_pol};

use super::component::{COMMITMENTS, KEYS, LOTTERY, MERKLE, NONCES, RANGES};
use super::encoding::{
    PublicEncodingError, check_pol_public_digests, msg_elem_count, pol_public_layout,
    pol_public_values, pol_witness, vrf_limb_count,
};
use crate::gadgets::{
    BigLimbs, CanonicalDigest, ChainWires, OneHotLt, ThresholdWires, TicketWires,
    assert_below_vrf_order, assert_digest_eq, assert_digest_lt, assert_wins, canonical_limbs,
    digest_is_zero_bit, digest_lt_bit_canonical, from_encoding, gate, range_limbs, threshold_wires,
    ticket_int_wires,
};
use crate::{
    Circuit, CircuitBuilder, CircuitConfig, HashOut, Prepared, Proof, ProveError, VerifyError, Wire,
};

fn witnesses<S: AirSuite>(b: &mut CircuitBuilder<S>, n: usize) -> Vec<Wire> {
    (0..n).map(|_| b.witness()).collect()
}

/// `x = y` on every element (O5), one gate each; returns the gate rows.
fn digest_eq_rows<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &[Wire], y: &[Wire]) -> Vec<usize> {
    let start = b.num_gate_rows();
    assert_digest_eq(b, x, y);
    let rows: Vec<usize> = (start..b.num_gate_rows()).collect();
    debug_assert_eq!(rows.len(), x.len(), "one gate per element");
    rows
}

/// The inputs of the aged branch ([`aged_note`]).
pub(crate) struct AgedNoteInputs<'a> {
    /// `nf_key` (`SE`).
    pub nf_key: &'a [Wire],
    /// `staking_sk` (`SE`).
    pub staking_sk: &'a [Wire],
    /// The `L` encoding limbs of `value` (range-checked by the caller).
    pub value: &'a [Wire],
    /// `nonce`.
    pub nonce: &'a [Wire],
    /// The siblings of `cm`'s path to its aged commitment root.
    pub cm_aged_siblings: &'a [Vec<Wire>],
    /// The selectors of that path.
    pub cm_aged_bits: &'a [Wire],
    /// The aged nullifier root of the note's set.
    pub nf_root_aged: &'a [Wire],
    /// The siblings of the aged set leaf's path to the aged eligible root.
    pub set_aged_siblings: &'a [Vec<Wire>],
    /// `set_selectors`, the selectors of that path.
    pub set_selectors: &'a [Wire],
    /// The statement's section of the branch, in its rows' labels (the
    /// component comes first: `Merkle paths / <section> / cm path`).
    pub section: &'a str,
}

/// The hash calls of the aged branch.
#[derive(Clone, Debug)]
pub struct AgedNoteWires {
    /// `pk = hash(KDF, nf_key)`.
    pub pk: HashOut,
    /// `stake_pk = hash(KDF, staking_sk)`.
    pub stake_pk: HashOut,
    /// `cm`.
    pub cm: HashOut,
    /// `cm_root_aged` (the last level of `cm`'s path).
    pub cm_root_aged: HashOut,
    /// The aged set leaf `eligible_leaf(cm_root_aged, nf_root_aged)`.
    pub leaf: HashOut,
    /// `aged` (the last level of the set path).
    pub root: HashOut,
}

/// The aged branch of `would_win_leadership` (§7.4, `pol_lib.circom:56-95`):
/// the note's keys and commitment, the commitment's path to its aged root,
/// the aged set leaf and its path under `set_selectors`. Each path follows
/// its leaf's call (`merkle_root`); no comparison with a public root here.
pub(crate) fn aged_note<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    i: &AgedNoteInputs<'_>,
) -> AgedNoteWires {
    let section = i.section;
    let pk = b.scoped(&format!("{KEYS} / {section} / pk"), |b| {
        b.hash(Dst::Kdf, i.nf_key)
    });
    let stake_pk = b.scoped(&format!("{KEYS} / {section} / stake_pk"), |b| {
        b.hash(Dst::Kdf, i.staking_sk)
    });
    let cm_input = [i.value, i.nonce, &pk.digest, &stake_pk.digest].concat();
    let cm = b.scoped(&format!("{COMMITMENTS} / {section} / cm"), |b| {
        b.hash(Dst::NoteCmV1, &cm_input)
    });
    let cm_root_aged = b.scoped(&format!("{MERKLE} / {section} / cm_aged path"), |b| {
        b.merkle_root(&cm, i.cm_aged_siblings, i.cm_aged_bits)
    });
    let leaf_input = [&cm_root_aged.digest[..], i.nf_root_aged].concat();
    let leaf = b.scoped(&format!("{MERKLE} / {section} / aged set leaf"), |b| {
        b.hash(Dst::EligibleSetLeafV1, &leaf_input)
    });
    let root = b.scoped(&format!("{MERKLE} / {section} / set_aged path"), |b| {
        b.merkle_root(&leaf, i.set_aged_siblings, i.set_selectors)
    });
    AgedNoteWires {
        pk,
        stake_pk,
        cm,
        cm_root_aged,
        leaf,
        root,
    }
}

/// The lottery of a note (§4.2, O3), up to the comparison.
#[derive(Clone, Debug)]
pub struct LotteryWires {
    /// `value` in multiplication limbs.
    pub value: BigLimbs,
    /// `t0` in multiplication limbs.
    pub t0: BigLimbs,
    /// `t1` in multiplication limbs.
    pub t1: BigLimbs,
    /// P0: `t0 < VRF_order`.
    pub below_t0: ChainWires,
    /// P0: `t1 < VRF_order`.
    pub below_t1: ChainWires,
    /// The threshold `r` and its identity.
    pub threshold: ThresholdWires,
    /// The ticket integer and its canonical digits.
    pub ticket: TicketWires,
}

/// P0 and the lottery of §4.2 up to the comparison: the encoding limbs of
/// `value` (§2.1), `t0`, `t1` (§2.5) split into multiplication limbs
/// ([`from_encoding`]: each encoding limb proven `< 2^b`), `t0`, `t1 <
/// VRF_order` ([`assert_below_vrf_order`], required), the threshold
/// ([`threshold_wires`]) and the ticket integer of `ticket_digest`
/// ([`ticket_int_wires`], canonical digits). The caller compares
/// `ticket.ticket` with `threshold.r`: required for PoL ([`assert_wins`]),
/// a bit for PoQ.
pub(crate) fn pol_lottery<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    value_enc: &[Wire],
    t0_enc: &[Wire],
    t1_enc: &[Wire],
    ticket_digest: &[Wire],
) -> LotteryWires {
    let (_, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let t0 = b.scoped("P0 / t0 limbs", |b| from_encoding(b, t0_enc, bits));
    let t1 = b.scoped("P0 / t1 limbs", |b| from_encoding(b, t1_enc, bits));
    let below_t0 = b.scoped("P0 / t0 < VRF order", |b| assert_below_vrf_order(b, &t0));
    let below_t1 = b.scoped("P0 / t1 < VRF order", |b| assert_below_vrf_order(b, &t1));
    let value = b.scoped("value limbs", |b| from_encoding(b, value_enc, bits));
    let threshold = b.scoped("threshold", |b| threshold_wires(b, &value, &t0, &t1));
    let ticket = b.scoped("ticket integer", |b| ticket_int_wires(b, ticket_digest));
    LotteryWires {
        value,
        t0,
        t1,
        below_t0,
        below_t1,
        threshold,
        ticket,
    }
}

/// The wires of P4 and P5 ([`assert_unspent`]).
#[derive(Clone, Debug)]
pub struct UnspentWires {
    /// P4's one-hot comparison `low_nf < nf`.
    pub p4: OneHotLt,
    /// P4's gate rows.
    pub p4_rows: Range<usize>,
    /// The canonical limbs of every element of `nf` (P5).
    pub nf_limbs: CanonicalDigest,
    /// The canonical limbs of every element of `next_nf` (P5).
    pub next_limbs: CanonicalDigest,
    /// The gate rows of each element's canonical decomposition of `next_nf`.
    pub next_canonical_rows: Vec<Range<usize>>,
    /// The bit `next_nf = 0^D`.
    pub is_zero: Wire,
    /// The bit `nf < next_nf` (per-element form).
    pub lt: Wire,
    /// The row of P5's gate `z + lt − z·lt − 1 = 0`.
    pub row: usize,
    /// P5's gate rows (decompositions, comparison, zero test, the gate).
    pub p5_rows: Range<usize>,
}

/// P4 and P5 (§7.5, §3.3): the low leaf `(low_nf, next_nf)` brackets `nf`.
///
/// - P4: `low_nf < nf`, required: [`assert_digest_lt`] (the one-hot form,
///   canonical selected elements, last borrow 0).
/// - P5: `next_nf = 0^D` or `nf < next_nf`: `z` =
///   [`digest_is_zero_bit`]`(next_nf)` (product of the per-element
///   equality bits, all `D`: O5), `lt` = [`digest_lt_bit_canonical`] on
///   the [`canonical_limbs`] of every element of `nf` and `next_nf` (the
///   per-element form: the bit is computed whatever its value, so an
///   honest `next_nf = 0^D` is complete), and one gate
///   `z + lt − z·lt − 1 = 0`, the disjunction of two bits.
///
/// Sound: `z`, `lt` are the right bits (their gadgets), so the gate holds
/// iff one of them is 1; P4's selector cannot express `low_nf ≥ nf`.
pub fn assert_unspent<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    low_nf: &[Wire],
    nf: &[Wire],
    next_nf: &[Wire],
) -> UnspentWires {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let p4_start = b.num_gate_rows();
    let p4 = b.scoped("P4 low_nf < nf", |b| assert_digest_lt(b, low_nf, nf));
    let p4_rows = p4_start..b.num_gate_rows();

    let p5_start = b.num_gate_rows();
    let nf_limbs: CanonicalDigest = b.scoped("P5 / nf canonical limbs", |b| {
        nf.iter().map(|&x| canonical_limbs(b, x)).collect()
    });
    let mut next_limbs = Vec::with_capacity(next_nf.len());
    let mut next_canonical_rows = Vec::with_capacity(next_nf.len());
    b.scoped("P5 / next_nf canonical limbs", |b| {
        for &x in next_nf {
            let start = b.num_gate_rows();
            next_limbs.push(canonical_limbs(b, x));
            next_canonical_rows.push(start..b.num_gate_rows());
        }
    });
    let next_limbs: CanonicalDigest = next_limbs.into_iter().collect();
    let lt = b.scoped("P5 / nf < next_nf", |b| {
        digest_lt_bit_canonical(b, &nf_limbs, &next_limbs)
    });
    let is_zero = b.scoped("P5 / next_nf = 0", |b| digest_is_zero_bit(b, next_nf));
    // −z·lt + z + lt − 1 = 0.
    let row = b.num_gate_rows();
    b.scoped("P5 / disjunction", |b| {
        gate(
            b,
            -one,
            [one, one, zero, zero],
            -one,
            [is_zero, lt, is_zero, is_zero],
        );
    });
    UnspentWires {
        p4,
        p4_rows,
        nf_limbs,
        next_limbs,
        next_canonical_rows,
        is_zero,
        lt,
        row,
        p5_rows: p5_start..b.num_gate_rows(),
    }
}

/// The witness wires of the PoL circuit, in the order of §7.2.
#[derive(Clone, Debug)]
pub struct PolWitnessWires {
    /// `nf_key` (`SE`).
    pub nf_key: Vec<Wire>,
    /// `staking_sk` (`SE`).
    pub staking_sk: Vec<Wire>,
    /// The `L` limbs of `value`.
    pub value: Vec<Wire>,
    /// `nonce`.
    pub nonce: Vec<Wire>,
    /// `set_selectors`: 40 bits, both set paths' selectors.
    pub set_selectors: Vec<Wire>,
    /// `cm_aged_path`: siblings (leaf level up).
    pub cm_aged_siblings: Vec<Vec<Wire>>,
    /// `cm_aged_path`: selectors.
    pub cm_aged_bits: Vec<Wire>,
    /// `nf_root_aged`.
    pub nf_root_aged: Vec<Wire>,
    /// `set_aged_path`: siblings.
    pub set_aged_siblings: Vec<Vec<Wire>>,
    /// `low_nf`.
    pub low_nf: Vec<Wire>,
    /// `next_nf`.
    pub next_nf: Vec<Wire>,
    /// `low_leaf_path`: siblings.
    pub low_leaf_siblings: Vec<Vec<Wire>>,
    /// `low_leaf_path`: selectors.
    pub low_leaf_bits: Vec<Wire>,
    /// `cm_root_latest`.
    pub cm_root_latest: Vec<Wire>,
    /// `set_latest_path`: siblings.
    pub set_latest_siblings: Vec<Vec<Wire>>,
    /// `reward_public_key`.
    pub reward_public_key: Vec<Wire>,
    /// `reward_randomness` (`SE`).
    pub reward_randomness: Vec<Wire>,
}

/// The wires of the PoL circuit (negative tests, costs).
#[derive(Clone, Debug)]
pub struct PolWires {
    /// Public: the `L` limbs of `slot`.
    pub slot: Vec<Wire>,
    /// Public: `epoch_nonce`.
    pub epoch_nonce: Vec<Wire>,
    /// Public: the limbs of `t0`.
    pub t0: Vec<Wire>,
    /// Public: the limbs of `t1`.
    pub t1: Vec<Wire>,
    /// Public: `eligible_aged`.
    pub eligible_aged: Vec<Wire>,
    /// Public: `eligible_latest`.
    pub eligible_latest: Vec<Wire>,
    /// Public: `msg`'s elements (no constraint).
    pub msg: Vec<Wire>,
    /// Public: the `L` limbs of `reward_value`.
    pub reward_value: Vec<Wire>,
    /// Public output: `entropy_contribution`.
    pub entropy_contribution: Vec<Wire>,
    /// Public output: `reward_commitment`.
    pub reward_commitment: Vec<Wire>,
    /// The witness.
    pub witness: PolWitnessWires,
    /// The aged branch.
    pub aged: AgedNoteWires,
    /// The lottery ticket.
    pub ticket: HashOut,
    /// P0 and the lottery.
    pub lottery: LotteryWires,
    /// P2: the chain `ticket_int < r` (last borrow 0).
    pub wins: ChainWires,
    /// The gate rows of P0, the lottery and P2.
    pub lottery_rows: Range<usize>,
    /// P1: the row of each element's equality.
    pub p1_rows: Vec<usize>,
    /// `nf`.
    pub nf: HashOut,
    /// The IMT leaf `imt_leaf(low_nf, next_nf)`.
    pub imt_leaf: HashOut,
    /// `nf_root_latest` (the last level of the low leaf's path).
    pub nf_root_latest: HashOut,
    /// The latest set leaf.
    pub latest_leaf: HashOut,
    /// `latest` (the last level of the latest set path).
    pub latest_root: HashOut,
    /// P3: the row of each element's equality.
    pub p3_rows: Vec<usize>,
    /// P4, P5.
    pub unspent: UnspentWires,
    /// The entropy contribution.
    pub entropy: HashOut,
    /// The reward nonce.
    pub reward_nonce: HashOut,
    /// The reward note's commitment.
    pub reward_commitment_out: HashOut,
}

/// The PoL circuit with its wires.
pub struct PolCircuit<S: AirSuite> {
    /// The circuit.
    pub circuit: Circuit<S>,
    /// Its wires.
    pub wires: PolWires,
}

/// The PoL circuit of `S` (module documentation).
pub fn pol_circuit<S: AirSuite>() -> Circuit<S> {
    pol_circuit_wires::<S>().circuit
}

/// The PoL circuit of `S`, with its wires (module documentation).
pub fn pol_circuit_wires<S: AirSuite>() -> PolCircuit<S> {
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let k = vrf_limb_count::<S>();
    let mut b = CircuitBuilder::<S>::new();

    // Public values (O6): §7.1, then §7.3, in the encodings of §2.5.
    let slot = b.public(l);
    let epoch_nonce = b.public(d);
    let t0 = b.public(k);
    let t1 = b.public(k);
    let eligible_aged = b.public(d);
    let eligible_latest = b.public(d);
    let msg = b.public_unconstrained(msg_elem_count::<S::F>());
    let reward_value = b.public(l);
    let entropy_contribution = b.public(d);
    let reward_commitment = b.public(d);
    debug_assert_eq!(
        b.program.n_public,
        pol_public_layout::<S>().len,
        "the public layout"
    );

    // Witness (§7.2 order).
    let paths = |b: &mut CircuitBuilder<S>| -> Vec<Vec<Wire>> {
        (0..DEPTH).map(|_| witnesses(b, d)).collect()
    };
    let nf_key = witnesses(&mut b, se);
    let staking_sk = witnesses(&mut b, se);
    let value = witnesses(&mut b, l);
    let nonce = witnesses(&mut b, d);
    let set_selectors = witnesses(&mut b, DEPTH);
    let cm_aged_siblings = paths(&mut b);
    let cm_aged_bits = witnesses(&mut b, DEPTH);
    let nf_root_aged = witnesses(&mut b, d);
    let set_aged_siblings = paths(&mut b);
    let low_nf = witnesses(&mut b, d);
    let next_nf = witnesses(&mut b, d);
    let low_leaf_siblings = paths(&mut b);
    let low_leaf_bits = witnesses(&mut b, DEPTH);
    let cm_root_latest = witnesses(&mut b, d);
    let set_latest_siblings = paths(&mut b);
    let reward_public_key = witnesses(&mut b, d);
    let reward_randomness = witnesses(&mut b, se);

    // Range (§7.5): slot and reward_value limbs below 2^b (value's in
    // pol_lottery's split).
    b.scoped(&format!("{RANGES} / Range / slot"), |b| {
        range_limbs(b, &slot, bits)
    });
    b.scoped(&format!("{RANGES} / Range / reward_value"), |b| {
        range_limbs(b, &reward_value, bits);
    });

    // The aged branch and the ticket.
    let aged = aged_note(
        &mut b,
        &AgedNoteInputs {
            nf_key: &nf_key,
            staking_sk: &staking_sk,
            value: &value,
            nonce: &nonce,
            cm_aged_siblings: &cm_aged_siblings,
            cm_aged_bits: &cm_aged_bits,
            nf_root_aged: &nf_root_aged,
            set_aged_siblings: &set_aged_siblings,
            set_selectors: &set_selectors,
            section: "aged branch",
        },
    );
    let ticket_input = [&epoch_nonce[..], &slot, &aged.cm.digest, &staking_sk].concat();
    let ticket = b.scoped(&format!("{LOTTERY} / ticket"), |b| {
        b.hash(Dst::LeadV1, &ticket_input)
    });

    // P0, the lottery, P2.
    let lottery_start = b.num_gate_rows();
    let (lottery, wins) = b.scoped(LOTTERY, |b| {
        let lottery = pol_lottery(b, &value, &t0, &t1, &ticket.digest);
        let wins = b.scoped("P2 ticket < threshold", |b| {
            assert_wins(b, &lottery.ticket.ticket, &lottery.threshold.r)
        });
        (lottery, wins)
    });
    let lottery_rows = lottery_start..b.num_gate_rows();

    // P1.
    let p1_rows = b.scoped(&format!("{MERKLE} / P1 aged root check"), |b| {
        digest_eq_rows(b, &aged.root.digest, &eligible_aged)
    });

    // The nullifier and the latest branch (same set_selectors).
    let nf = b.scoped(&format!("{KEYS} / nf"), |b| {
        b.hash(Dst::NoteNfV1, &[&aged.cm.digest[..], &nf_key].concat())
    });
    let latest = format!("{MERKLE} / latest branch");
    let imt_leaf = b.scoped(&format!("{latest} / IMT low leaf"), |b| {
        b.hash(Dst::NullifierImtLeafV1, &[&low_nf[..], &next_nf].concat())
    });
    let nf_root_latest = b.scoped(&format!("{latest} / low_leaf path"), |b| {
        b.merkle_root(&imt_leaf, &low_leaf_siblings, &low_leaf_bits)
    });
    let latest_input = [&cm_root_latest[..], &nf_root_latest.digest].concat();
    let latest_leaf = b.scoped(&format!("{latest} / latest set leaf"), |b| {
        b.hash(Dst::EligibleSetLeafV1, &latest_input)
    });
    let latest_root = b.scoped(&format!("{latest} / set_latest path"), |b| {
        b.merkle_root(&latest_leaf, &set_latest_siblings, &set_selectors)
    });

    // P3, then P4–P5.
    let p3_rows = b.scoped(&format!("{MERKLE} / P3 latest root check"), |b| {
        digest_eq_rows(b, &latest_root.digest, &eligible_latest)
    });
    let unspent = b.scoped(&format!("{KEYS} / P4–P5 unspent"), |b| {
        assert_unspent(b, &low_nf, &nf.digest, &next_nf)
    });

    // Outputs (§7.4): the entropy contribution and the reward note.
    let entropy_input = [&slot[..], &aged.cm.digest, &staking_sk].concat();
    let entropy = b.scoped(&format!("{NONCES} / entropy contribution"), |b| {
        let entropy = b.hash(Dst::NonceContribV1, &entropy_input);
        b.scoped("output check", |b| {
            digest_eq_rows(b, &entropy.digest, &entropy_contribution)
        });
        entropy
    });
    let reward_nonce = b.scoped(&format!("{NONCES} / reward nonce"), |b| {
        b.hash(
            Dst::RewardNonceV1,
            &[&slot[..], &reward_randomness].concat(),
        )
    });
    let reward_input = [
        &reward_value[..],
        &reward_nonce.digest,
        &reward_public_key,
        &reward_public_key,
    ]
    .concat();
    let reward_commitment_out = b.scoped(&format!("{COMMITMENTS} / reward commitment"), |b| {
        let out = b.hash(Dst::NoteCmV1, &reward_input);
        b.scoped("output check", |b| {
            digest_eq_rows(b, &out.digest, &reward_commitment)
        });
        out
    });

    PolCircuit {
        circuit: b.build(),
        wires: PolWires {
            slot,
            epoch_nonce,
            t0,
            t1,
            eligible_aged,
            eligible_latest,
            msg,
            reward_value,
            entropy_contribution,
            reward_commitment,
            witness: PolWitnessWires {
                nf_key,
                staking_sk,
                value,
                nonce,
                set_selectors,
                cm_aged_siblings,
                cm_aged_bits,
                nf_root_aged,
                set_aged_siblings,
                low_nf,
                next_nf,
                low_leaf_siblings,
                low_leaf_bits,
                cm_root_latest,
                set_latest_siblings,
                reward_public_key,
                reward_randomness,
            },
            aged,
            ticket,
            lottery,
            wins,
            lottery_rows,
            p1_rows,
            nf,
            imt_leaf,
            nf_root_latest,
            latest_leaf,
            latest_root,
            p3_rows,
            unspent,
            entropy,
            reward_nonce,
            reward_commitment_out,
        },
    }
}

/// Why [`prove_pol`] produced no proof; `P` is the prover's error (prover
/// A's zero-knowledge wrappers, `pq_prover::statements`, use
/// `pq_prover::ZkProveError`).
#[derive(Debug)]
pub enum PolProveError<P = ProveError> {
    /// A public input has no encoding (a digest of another length).
    Malformed(PublicEncodingError),
    /// The instance violates the statement (`check_pol`).
    Statement(PolViolation),
    /// The prover failed.
    Prove(P),
}

/// Why [`verify_pol`] rejected a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolVerifyError {
    /// A public input or output has no encoding (Review Focus 5: an `Err`,
    /// never a panic).
    Malformed(PublicEncodingError),
    /// The circuit's verifier rejected the proof.
    Verify(VerifyError),
}

/// The public values of a PoL instance and its outputs.
pub type PolInstance<F> = super::Instance<F, PolOutputs<F>>;

/// The public values of a PoL instance and its outputs: the encoding checks
/// and `check_pol` before any proof.
pub fn pol_instance<S: AirSuite, P>(
    public: &PolPublic<S::F>,
    witness: &PolWitness<S::F>,
) -> Result<PolInstance<S::F>, PolProveError<P>> {
    check_pol_public_digests::<S>(public).map_err(PolProveError::Malformed)?;
    let outputs = check_pol::<S>(public, witness).map_err(PolProveError::Statement)?;
    let publics = pol_public_values::<S>(public, &outputs).map_err(PolProveError::Malformed)?;
    Ok((publics, outputs))
}

/// The PoL circuit of `S` with its prover data and verifier key under one
/// configuration, built once ([`Prepared`]): repeated proofs and
/// verifications pay no circuit build and no preprocessed commitment.
pub struct PreparedPol<S: AirSuite, SC: CircuitConfig<S>>(Prepared<S, SC>);

impl<S: AirSuite, SC: CircuitConfig<S>> PreparedPol<S, SC> {
    /// The circuit ([`pol_circuit`]) under `config`.
    pub fn new(config: SC) -> Result<Self, ProveError> {
        Prepared::new(pol_circuit::<S>(), config).map(Self)
    }

    /// The prepared circuit.
    pub fn prepared(&self) -> &Prepared<S, SC> {
        &self.0
    }

    /// [`prove_pol`] with the prepared circuit.
    pub fn prove(
        &self,
        public: &PolPublic<S::F>,
        witness: &PolWitness<S::F>,
    ) -> Result<(Proof<SC>, PolOutputs<S::F>), PolProveError> {
        let (publics, outputs) = pol_instance::<S, _>(public, witness)?;
        let proof = self
            .0
            .prove(&publics, &pol_witness::<S>(witness))
            .map_err(PolProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// [`verify_pol`] with the prepared verifier key.
    pub fn verify(
        &self,
        public: &PolPublic<S::F>,
        outputs: &PolOutputs<S::F>,
        proof: &Proof<SC>,
    ) -> Result<(), PolVerifyError> {
        let publics = pol_public_values::<S>(public, outputs).map_err(PolVerifyError::Malformed)?;
        self.0
            .verify(&publics, proof)
            .map_err(PolVerifyError::Verify)
    }
}

/// A proof of the PoL statement for `public` and `witness`, with its
/// outputs: the outputs are `check_pol`'s, the public values
/// [`pol_public_values`], the witness [`pol_witness`]. A witness of another
/// shape panics (spec §7.2: it is not a witness of the statement).
/// One-shot: it builds the circuit and its prover data on every call;
/// [`PreparedPol`] builds them once.
pub fn prove_pol<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &PolPublic<S::F>,
    witness: &PolWitness<S::F>,
) -> Result<(Proof<SC>, PolOutputs<S::F>), PolProveError> {
    let (publics, outputs) = pol_instance::<S, _>(public, witness)?;
    let proof = pol_circuit::<S>()
        .prove(config, &publics, &pol_witness::<S>(witness))
        .map_err(PolProveError::Prove)?;
    Ok((proof, outputs))
}

/// Verifies a PoL proof of `public` with the outputs `outputs`. Malformed
/// input — a digest of another length, a lottery constant with no encoding
/// — is an `Err`, never a panic. One-shot, as [`prove_pol`]:
/// [`PreparedPol::verify`] reuses the key.
pub fn verify_pol<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &PolPublic<S::F>,
    outputs: &PolOutputs<S::F>,
    proof: &Proof<SC>,
) -> Result<(), PolVerifyError> {
    let publics = pol_public_values::<S>(public, outputs).map_err(PolVerifyError::Malformed)?;
    pol_circuit::<S>()
        .verify(config, &publics, proof)
        .map_err(PolVerifyError::Verify)
}
