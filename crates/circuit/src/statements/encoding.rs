//! The public values and witnesses of the statement circuits, as field
//! element vectors in the order the circuits declare them.
//!
//! Public values (spec §2.5, §2.6 O6): the statement's public inputs, then
//! its outputs, each in its §2.5 encoding — flags one element each, digests
//! `D` elements, 64-bit integers their limbs (§2.1), `excess_value` its
//! `K` limbs (3 × 32 / 5 × 16 bits), the lottery constants `t0`, `t1`
//! their `⌈log2(VRF_order) / b⌉` limbs (6 × 32 / 10 × 16 bits), `msg`
//! `bytes_to_elems` of its 32 bytes (5 / 11 elements, bound by the
//! transcript only).

use std::ops::Range;

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Limbs, Suite, bytes_to_elems, limb_layout, vrf_order};
use pq_statements::pol::{DEPTH as POL_DEPTH, PolOutputs, PolPublic, PolWitness};
use pq_statements::transfer::{
    DEPTH, MAX_INPUTS, MAX_OUTPUTS, TransferOutputs, TransferPublic, TransferWitness,
};

/// The bytes of `msg` (spec §6.1).
pub const MSG_BYTES: usize = 32;

/// The limb count `K` of `excess_value` (spec §2.5): `excess_value ≤
/// 4·(2^64 − 1) < 2^66` in `b`-bit limbs, `⌈66 / b⌉`: 3 on Goldilocks
/// (`b = 32`), 5 on KoalaBear (`b = 16`).
pub fn excess_limb_count<F: PrimeField64>() -> usize {
    let (_, bits) = limb_layout::<F>();
    66usize.div_ceil(bits as usize)
}

/// A public value with no encoding (malformed verifier input, Review
/// Focus 5): the encoders return it instead of panicking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicEncodingError {
    /// A digest of another length than `DIGEST_LEN`: `field` (and its slot
    /// `index`, 0 for a single digest) has `got` elements.
    DigestLength {
        field: &'static str,
        index: usize,
        expected: usize,
        got: usize,
    },
    /// `excess_value ≥ 2^{bK}`: it does not fit its `K` limbs (a ZKTransfer
    /// excess is at most `4·(2^64 − 1) < 2^66`).
    ExcessOutOfRange(u128),
    /// A lottery constant (`field`: `t0`, `t1`) `≥ 2^bits`, `bits` the
    /// capacity of its limbs (192 / 160): it has no encoding. A constant in
    /// `[VRF_order, 2^bits)` has one; the circuit rejects it (P0).
    ConstantOutOfRange { field: &'static str, bits: usize },
}

impl std::fmt::Display for PublicEncodingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DigestLength {
                field,
                index,
                expected,
                got,
            } => write!(f, "{field} {index}: {got} elements, expected {expected}"),
            Self::ExcessOutOfRange(e) => write!(f, "excess_value {e} has no encoding"),
            Self::ConstantOutOfRange { field, bits } => {
                write!(f, "{field} ≥ 2^{bits} has no encoding")
            }
        }
    }
}

impl std::error::Error for PublicEncodingError {}

/// `excess_value` in its `K` little-endian `b`-bit limbs (spec §2.5), or
/// [`PublicEncodingError::ExcessOutOfRange`] if `excess ≥ 2^{bK}`.
pub fn excess_limbs<F: PrimeField64>(excess: u128) -> Result<Vec<F>, PublicEncodingError> {
    let (_, bits) = limb_layout::<F>();
    let (bits, k) = (bits as usize, excess_limb_count::<F>());
    if bits * k < 128 && excess >> (bits * k) != 0 {
        return Err(PublicEncodingError::ExcessOutOfRange(excess));
    }
    let mask = (1u128 << bits) - 1;
    Ok((0..k)
        .map(|i| F::from_u64(((excess >> (bits * i)) & mask) as u64))
        .collect())
}

/// The limb count of a lottery constant (spec §2.5: `t0`, `t1`, `pol_t0`,
/// `pol_t1`, `pow_blend_difficulty`): `⌈log2(VRF_order) / b⌉`, 6 on
/// Goldilocks (`⌈192.0 / 32⌉`), 10 on KoalaBear (`⌈154.94 / 16⌉`).
pub fn vrf_limb_count<S: Suite>() -> usize {
    let (_, bits) = limb_layout::<S::F>();
    (vrf_order::<S>().bits() as usize).div_ceil(bits as usize)
}

/// A lottery constant in its [`vrf_limb_count`] little-endian `b`-bit limbs
/// (spec §2.5), or [`PublicEncodingError::ConstantOutOfRange`] if it does
/// not fit them. `field` names it in the error.
pub fn vrf_limbs<S: Suite>(
    field: &'static str,
    x: &BigUint,
) -> Result<Vec<S::F>, PublicEncodingError> {
    let (_, bits) = limb_layout::<S::F>();
    let (bits, k) = (bits as usize, vrf_limb_count::<S>());
    if x.bits() as usize > bits * k {
        return Err(PublicEncodingError::ConstantOutOfRange {
            field,
            bits: bits * k,
        });
    }
    let mask = (BigUint::from(1u8) << bits) - 1u8;
    Ok((0..k)
        .map(|i| {
            let limb = u64::try_from((x >> (bits * i)) & &mask).expect("a b-bit limb");
            S::F::from_u64(limb)
        })
        .collect())
}

/// The elements of `msg` (spec §2.5): `bytes_to_elems` of its 32 bytes, 5
/// (Goldilocks) or 11 (KoalaBear).
pub fn msg_elems<F: PrimeField64>(msg: &[u8; MSG_BYTES]) -> Vec<F> {
    bytes_to_elems(msg)
}

/// The element count of `msg` (5 / 11): that of `bytes_to_elems` on 32
/// bytes, so that the two cannot differ.
pub fn msg_elem_count<F: PrimeField64>() -> usize {
    bytes_to_elems::<F>(&[0; MSG_BYTES]).len()
}

/// The positions of the ZKTransfer public values (spec §6.1 then §6.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransferPublicLayout {
    /// `inputs_active`: 4 flags.
    pub inputs_active: Range<usize>,
    /// `outputs_active`: 8 flags.
    pub outputs_active: Range<usize>,
    /// `tx_cm_root`: a digest.
    pub tx_cm_root: Range<usize>,
    /// `msg`: 5 / 11 elements, in no constraint.
    pub msg: Range<usize>,
    /// `N_0 … N_3`: a digest each.
    pub nullifiers: Vec<Range<usize>>,
    /// `C_0 … C_7`: a digest each.
    pub commitments: Vec<Range<usize>>,
    /// `excess_value`: `K` limbs.
    pub excess: Range<usize>,
    /// The public value count.
    pub len: usize,
}

/// The ZKTransfer public-value layout of `S`: 72 values on Goldilocks, 145
/// on KoalaBear.
pub fn transfer_public_layout<S: Suite>() -> TransferPublicLayout {
    let d = S::DIGEST_LEN;
    let mut at = 0;
    let mut take = |n: usize| {
        at += n;
        at - n..at
    };
    let inputs_active = take(MAX_INPUTS);
    let outputs_active = take(MAX_OUTPUTS);
    let tx_cm_root = take(d);
    let msg = take(msg_elem_count::<S::F>());
    let nullifiers = (0..MAX_INPUTS).map(|_| take(d)).collect();
    let commitments = (0..MAX_OUTPUTS).map(|_| take(d)).collect();
    let excess = take(excess_limb_count::<S::F>());
    TransferPublicLayout {
        inputs_active,
        outputs_active,
        tx_cm_root,
        msg,
        nullifiers,
        commitments,
        excess,
        len: at,
    }
}

/// The ZKTransfer public values (spec §2.6 O6): the public inputs of §6.1 —
/// `inputs_active` (4 bits), `outputs_active` (8 bits), `tx_cm_root`, `msg`
/// — then the outputs of §6.3 — `N_0 … N_3`, `C_0 … C_7`, `excess_value`
/// — in the encodings of §2.5 ([`transfer_public_layout`]).
///
/// Malformed input (verifier side: the outputs come with a transaction) is
/// an `Err`, never a panic: a digest of other than `DIGEST_LEN` elements
/// ([`PublicEncodingError::DigestLength`]), or an `excess_value` with no
/// encoding ([`PublicEncodingError::ExcessOutOfRange`]).
pub fn transfer_public_values<S: Suite>(
    p: &TransferPublic<S::F>,
    o: &TransferOutputs<S::F>,
) -> Result<Vec<S::F>, PublicEncodingError> {
    let mut v = Vec::with_capacity(transfer_public_layout::<S>().len);
    v.extend(p.inputs_active.iter().map(|&a| S::F::from_bool(a)));
    v.extend(p.outputs_active.iter().map(|&b| S::F::from_bool(b)));
    v.extend(checked_digest::<S>("tx_cm_root", 0, &p.tx_cm_root.0)?);
    v.extend(msg_elems::<S::F>(&p.msg));
    for (i, n) in o.nullifiers.iter().enumerate() {
        v.extend(checked_digest::<S>("nullifier", i, &n.0)?);
    }
    for (j, c) in o.commitments.iter().enumerate() {
        v.extend(checked_digest::<S>("commitment", j, &c.0)?);
    }
    v.extend(excess_limbs::<S::F>(o.excess_value)?);
    Ok(v)
}

/// `Ok(d)` if `d` is a digest of `S`.
pub(crate) fn checked_digest<'a, S: Suite>(
    field: &'static str,
    index: usize,
    d: &'a [S::F],
) -> Result<&'a [S::F], PublicEncodingError> {
    if d.len() == S::DIGEST_LEN {
        Ok(d)
    } else {
        Err(PublicEncodingError::DigestLength {
            field,
            index,
            expected: S::DIGEST_LEN,
            got: d.len(),
        })
    }
}

/// The ZKTransfer witness values, in the order of spec §6.2: per input `i`,
/// `spending_sk_i` (`SE`), `stake_pk_i`, `nonce_i` (`D` each), `value_i`
/// (`L` limbs), the path's 40 nodes (`D` each, from the leaf level up) and
/// its 40 selectors (one bit each); per output `j`, `pk'_j`, `stake_pk'_j`
/// (`D` each), `value'_j` (`L` limbs); then `nonce_randomness` (`SE`).
///
/// # Panics
///
/// On a witness of another shape (spec §6.2: it is not a witness of the
/// statement): secrets of other than `SECRET_LEN` elements, digests of
/// other than `DIGEST_LEN`, paths of other than 40 levels.
pub fn transfer_witness<S: Suite>(w: &TransferWitness<S::F>) -> Vec<S::F> {
    let mut v = Vec::new();
    for input in &w.inputs {
        v.extend(secret::<S>("spending_sk", &input.spending_sk));
        v.extend(digest::<S>("stake_pk", &input.stake_pk.0));
        v.extend(digest::<S>("nonce", &input.nonce.0));
        v.extend(Limbs::<S::F>::from_u64(input.value).0);
        assert!(
            input.path.nodes.len() == DEPTH && input.path.selectors.len() == DEPTH,
            "transfer_witness: paths of {DEPTH} levels"
        );
        for node in &input.path.nodes {
            v.extend(digest::<S>("path node", &node.0));
        }
        v.extend(input.path.selectors.iter().map(|&s| S::F::from_bool(s)));
    }
    for output in &w.outputs {
        v.extend(digest::<S>("pk", &output.pk.0));
        v.extend(digest::<S>("stake_pk", &output.stake_pk.0));
        v.extend(Limbs::<S::F>::from_u64(output.value).0);
    }
    v.extend(secret::<S>("nonce_randomness", &w.nonce_randomness));
    v
}

fn digest<'a, S: Suite>(name: &str, d: &'a [S::F]) -> &'a [S::F] {
    assert_eq!(d.len(), S::DIGEST_LEN, "{name}: DIGEST_LEN elements");
    d
}

fn secret<'a, S: Suite>(name: &str, s: &'a [S::F]) -> &'a [S::F] {
    assert_eq!(s.len(), S::SECRET_LEN, "{name}: SECRET_LEN elements");
    s
}

/// The positions of the PoL public values (spec §7.1 then §7.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolPublicLayout {
    /// `slot`: `L` limbs.
    pub slot: Range<usize>,
    /// `epoch_nonce`: a digest.
    pub epoch_nonce: Range<usize>,
    /// `t0`: [`vrf_limb_count`] limbs.
    pub t0: Range<usize>,
    /// `t1` (`t1_pub`): [`vrf_limb_count`] limbs.
    pub t1: Range<usize>,
    /// `eligible_aged`: a digest.
    pub eligible_aged: Range<usize>,
    /// `eligible_latest`: a digest.
    pub eligible_latest: Range<usize>,
    /// `msg`: 5 / 11 elements, in no constraint.
    pub msg: Range<usize>,
    /// `reward_value`: `L` limbs.
    pub reward_value: Range<usize>,
    /// Output `entropy_contribution`: a digest.
    pub entropy_contribution: Range<usize>,
    /// Output `reward_commitment`: a digest.
    pub reward_commitment: Range<usize>,
    /// The public value count.
    pub len: usize,
}

/// The PoL public-value layout of `S`: 41 values on Goldilocks, 84 on
/// KoalaBear.
pub fn pol_public_layout<S: Suite>() -> PolPublicLayout {
    let d = S::DIGEST_LEN;
    let (l, _) = limb_layout::<S::F>();
    let k = vrf_limb_count::<S>();
    let mut at = 0;
    let mut take = |n: usize| {
        at += n;
        at - n..at
    };
    let slot = take(l);
    let epoch_nonce = take(d);
    let t0 = take(k);
    let t1 = take(k);
    let eligible_aged = take(d);
    let eligible_latest = take(d);
    let msg = take(msg_elem_count::<S::F>());
    let reward_value = take(l);
    let entropy_contribution = take(d);
    let reward_commitment = take(d);
    PolPublicLayout {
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
        len: at,
    }
}

/// The digests of the PoL public inputs, checked: `epoch_nonce`,
/// `eligible_aged`, `eligible_latest` of `DIGEST_LEN` elements each.
pub(crate) fn check_pol_public_digests<S: Suite>(
    p: &PolPublic<S::F>,
) -> Result<(), PublicEncodingError> {
    checked_digest::<S>("epoch_nonce", 0, &p.epoch_nonce.0)?;
    checked_digest::<S>("eligible_aged", 0, &p.eligible_aged.0)?;
    checked_digest::<S>("eligible_latest", 0, &p.eligible_latest.0)?;
    Ok(())
}

/// The PoL public values (spec §2.6 O6): the public inputs of §7.1 —
/// `slot` (`L` limbs), `epoch_nonce`, `t0`, `t1` ([`vrf_limb_count`] limbs
/// each), `eligible_aged`, `eligible_latest`, `msg`, `reward_value` (`L`
/// limbs) — then the outputs of §7.3 — `entropy_contribution`,
/// `reward_commitment` — in the encodings of §2.5 ([`pol_public_layout`]).
///
/// Malformed input is an `Err`, never a panic: a digest of other than
/// `DIGEST_LEN` elements ([`PublicEncodingError::DigestLength`]), or a
/// lottery constant with no encoding
/// ([`PublicEncodingError::ConstantOutOfRange`]).
pub fn pol_public_values<S: Suite>(
    p: &PolPublic<S::F>,
    o: &PolOutputs<S::F>,
) -> Result<Vec<S::F>, PublicEncodingError> {
    let mut v = Vec::with_capacity(pol_public_layout::<S>().len);
    v.extend(Limbs::<S::F>::from_u64(p.slot).0);
    v.extend(checked_digest::<S>("epoch_nonce", 0, &p.epoch_nonce.0)?);
    v.extend(vrf_limbs::<S>("t0", &p.t0)?);
    v.extend(vrf_limbs::<S>("t1", &p.t1)?);
    v.extend(checked_digest::<S>("eligible_aged", 0, &p.eligible_aged.0)?);
    v.extend(checked_digest::<S>(
        "eligible_latest",
        0,
        &p.eligible_latest.0,
    )?);
    v.extend(msg_elems::<S::F>(&p.msg));
    v.extend(Limbs::<S::F>::from_u64(p.reward_value).0);
    v.extend(checked_digest::<S>(
        "entropy_contribution",
        0,
        &o.entropy_contribution.0,
    )?);
    v.extend(checked_digest::<S>(
        "reward_commitment",
        0,
        &o.reward_commitment.0,
    )?);
    Ok(v)
}

/// The PoL witness values, in the order of spec §7.2: `nf_key`,
/// `staking_sk` (`SE` each), `value` (`L` limbs), `nonce`, `set_selectors`
/// (40 bits), `cm_aged_path` (40 nodes, then 40 selectors),
/// `nf_root_aged`, `set_aged_path` (40 nodes), `low_nf`, `next_nf`,
/// `low_leaf_path` (40 nodes, then 40 selectors), `cm_root_latest`,
/// `set_latest_path` (40 nodes), `reward_public_key`, `reward_randomness`
/// (`SE`). Nodes from the leaf level up.
///
/// # Panics
///
/// On a witness of another shape (spec §7.2: it is not a witness of the
/// statement): secrets of other than `SECRET_LEN` elements, digests of
/// other than `DIGEST_LEN`, paths of other than 40 levels.
pub fn pol_witness<S: Suite>(w: &PolWitness<S::F>) -> Vec<S::F> {
    let bit = |s: &bool| S::F::from_bool(*s);
    let nodes = |v: &mut Vec<S::F>, name: &str, nodes: &[pq_primitives::Digest<S::F>]| {
        assert_eq!(
            nodes.len(),
            POL_DEPTH,
            "pol_witness: {name} of {POL_DEPTH} levels"
        );
        for node in nodes {
            v.extend(digest::<S>(name, &node.0));
        }
    };
    let selectors = |name: &str, s: &[bool]| {
        assert_eq!(
            s.len(),
            POL_DEPTH,
            "pol_witness: {name} of {POL_DEPTH} levels"
        );
        s.iter().map(bit).collect::<Vec<_>>()
    };
    let mut v = Vec::new();
    v.extend(secret::<S>("nf_key", &w.nf_key));
    v.extend(secret::<S>("staking_sk", &w.staking_sk));
    v.extend(Limbs::<S::F>::from_u64(w.value).0);
    v.extend(digest::<S>("nonce", &w.nonce.0));
    v.extend(selectors("set_selectors", &w.set_selectors));
    nodes(&mut v, "cm_aged_path", &w.cm_aged_path.nodes);
    v.extend(selectors("cm_aged_path", &w.cm_aged_path.selectors));
    v.extend(digest::<S>("nf_root_aged", &w.nf_root_aged.0));
    nodes(&mut v, "set_aged_path", &w.set_aged_path);
    v.extend(digest::<S>("low_nf", &w.low_leaf_nf.0));
    v.extend(digest::<S>("next_nf", &w.low_leaf_next_nf.0));
    nodes(&mut v, "low_leaf_path", &w.low_leaf_path.nodes);
    v.extend(selectors("low_leaf_path", &w.low_leaf_path.selectors));
    v.extend(digest::<S>("cm_root_latest", &w.cm_root_latest.0));
    nodes(&mut v, "set_latest_path", &w.set_latest_path);
    v.extend(digest::<S>("reward_public_key", &w.reward_public_key.0));
    v.extend(secret::<S>("reward_randomness", &w.reward_randomness));
    v
}
