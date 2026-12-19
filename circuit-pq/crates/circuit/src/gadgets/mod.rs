//! Integer and digest gadgets (spec §2.6 "From field to integer", O1, O5):
//! builder functions over gates, hints and byte range checks.
//!
//! A hint constrains nothing; each gadget's soundness is entirely in the
//! gates and range checks it adds, argued in each function's documentation.
//! No 64-bit or other multi-limb integer is ever reconstructed as one field
//! element: integers are compared and split limb by limb, and every limb
//! relation holds over the integers because both of its sides are bounded
//! below `p` by range checks.
//!
//! - limbs: [`range_limbs`] ([`RangedLimbs`]), [`split`], [`range_signed`].
//! - canonical decomposition (O1): [`canonical_limbs`] ([`CanonicalLimbs`]),
//!   [`canonical_digest`] ([`CanonicalDigest`]).
//! - comparisons: [`borrow_chain`], [`lt_bit`], [`assert_lt`],
//!   [`assert_le`]; [`eq_bit`], [`select`].
//! - multi-limb integers (O3): [`BigLimbs`], [`from_encoding`],
//!   [`constant_big`], [`mul_add`], the no-wrap rule [`assert_no_wrap`].
//! - the lottery (§2.4, O3, §4.2): [`threshold`], [`ticket_int`],
//!   [`wins_bit`], [`assert_wins`], [`assert_below_vrf_order`].
//! - digests: [`digest_eq_bit`] ([`digest_eq_bit_wires`]), [`assert_digest_eq`],
//!   [`digest_is_zero_bit`] (O5); the order of §2.3, per element
//!   ([`digest_lt_bit`], [`digest_lt_bit_canonical`]) and one-hot
//!   ([`assert_digest_lt`]); distinctness ([`assert_distinct_when`], O5).
//!
//! The comparisons' preconditions are types: a borrow chain takes
//! [`RangedLimbs`] (every limb proven below `2^m`), and
//! [`digest_lt_bit_canonical`] a [`CanonicalDigest`] (the elements with
//! their own canonical limbs).
//!
//! Widths: the encoding limbs of §2.1 have `b` = 32 / 16 bits
//! (`pq_primitives::limb_layout`), the multiplication and canonical limbs
//! `m` = 16 / 8 bits ([`mul_limb_bits`]; Goldilocks / KoalaBear).

mod bigint;
mod canonical;
mod compare;
mod digest;
mod limbs;
mod lottery;

pub use bigint::{
    BigLimbs, Columns, MulAddWires, NoWrap, assert_no_wrap, check_no_wrap, constant_big,
    from_encoding, mul_add, mul_add_wires,
};
pub use canonical::{
    CANONICAL_LIMBS, CanonicalDigest, CanonicalLimbs, canonical_digest, canonical_limbs,
};
pub use compare::{
    ChainWires, assert_le, assert_lt, borrow_chain, borrow_chain_wires, eq_bit, eq_bit_wires,
    lt_bit, select,
};
pub use digest::{
    DigestEqWires, DistinctWires, OneHotLt, assert_digest_eq, assert_digest_lt,
    assert_distinct_when, digest_eq_bit, digest_eq_bit_wires, digest_is_zero_bit, digest_lt_bit,
    digest_lt_bit_canonical,
};
pub use limbs::{RangedLimbs, range_limbs, range_signed, split};
pub use lottery::{
    ThresholdWires, TicketWires, assert_below_vrf_order, assert_wins, threshold, threshold_wires,
    ticket_int, ticket_int_wires, wins_bit,
};

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use crate::{CircuitBuilder, Gate, Wire};

/// `p` of Goldilocks, `2^64 − 2^32 + 1`.
pub(crate) const GOLDILOCKS_ORDER: u64 = 0xffff_ffff_0000_0001;
/// `p` of KoalaBear, `2^31 − 2^24 + 1`.
pub(crate) const KOALABEAR_ORDER: u64 = 0x7f00_0001;

/// The multiplication-limb width `m` of field `F` (spec §2.6 O3): 16 bits on
/// Goldilocks, 8 on KoalaBear. It divides the encoding width `b` (32 / 16),
/// and it is the width of [`canonical_limbs`].
///
/// # Panics
///
/// For any other field (the gadgets' bounds are those of these two `p`).
pub fn mul_limb_bits<F: PrimeField64>() -> usize {
    match F::ORDER_U64 {
        GOLDILOCKS_ORDER => 16,
        KOALABEAR_ORDER => 8,
        p => panic!("mul_limb_bits: no limb width for p = {p:#x}"),
    }
}

/// `v` as a field element (`−|v|` for a negative `v`).
pub(crate) fn from_i64<F: PrimeCharacteristicRing>(v: i64) -> F {
    if v >= 0 {
        F::from_u64(v as u64)
    } else {
        -F::from_u64(v.unsigned_abs())
    }
}

/// `2^k` as a field element (`k < 64`).
pub(crate) fn pow2<F: PrimeCharacteristicRing>(k: usize) -> F {
    F::from_u64(1u64 << k)
}

/// Constrains `Σ c_i·w_i + c = 0` with every constant wire folded into `c`
/// and zero coefficients dropped: a constant costs no gate slot. The
/// constant's value is then a coefficient of the gate (preprocessed), not a
/// cell: no prover can set it (the PoQ Leader padding of O4 (f), through
/// [`select`], relies on this). Unlike [`CircuitBuilder::assert_lin`],
/// which keeps every term, it may record no gate at all (every term a
/// constant and the sum 0).
pub(crate) fn assert_lin_folded<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    terms: &[(S::F, Wire)],
    c: S::F,
) {
    let mut c = c;
    let mut kept = Vec::with_capacity(terms.len());
    for &(k, w) in terms {
        match b.constant_value(w) {
            Some(v) => c += k * v,
            None if k != S::F::ZERO => kept.push((k, w)),
            None => {}
        }
    }
    if kept.is_empty() && c == S::F::ZERO {
        return;
    }
    b.assert_lin(&kept, c);
}

/// `Σ c_i·w_i + c`, a new wire bound by gates, constants folded as in
/// [`assert_lin_folded`] (unlike [`CircuitBuilder::lin`]).
pub(crate) fn lin_folded<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    terms: &[(S::F, Wire)],
    c: S::F,
) -> Wire {
    let (coefs, ws): (Vec<S::F>, Vec<Wire>) = terms.iter().copied().unzip();
    let out = b.hint1(&ws, move |v| {
        v.iter().zip(&coefs).map(|(x, k)| *x * *k).sum::<S::F>() + c
    });
    let mut all = terms.to_vec();
    all.push((S::F::NEG_ONE, out));
    assert_lin_folded(b, &all, c);
    out
}

/// One gate `q_m·w0·w1 + Σ q_k·w_k + q_c = 0`.
pub(crate) fn gate<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    q_m: S::F,
    q: [S::F; 4],
    q_c: S::F,
    wires: [Wire; 4],
) {
    b.gate(Gate { q_m, q, q_c }, wires);
}

/// The bytes of a fresh `k`-bit value, little-endian, computed by the prover
/// as `value(inputs)` (a hint) and range-checked: every byte by the byte
/// bus, and the top byte below `2^r` (`r = k − 8(n − 1)`, `n = ⌈k/8⌉`) by a
/// byte check of `2^{8−r}` times it. So `Σ_i 256^i·byte_i < 2^k`. The bytes
/// are not bound to anything: the caller puts `Σ_i 256^i·byte_i` into its
/// own equation (no separate wire for the value). `value` returns a field
/// element; a value of `k` bits or more (a cheating or inconsistent
/// witness) gives bytes that do not sum to it, and the caller's equation
/// fails.
pub(crate) fn fresh_bytes<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    inputs: &[Wire],
    k: usize,
    value: impl Fn(&[S::F]) -> S::F + Send + Sync + 'static,
) -> Vec<Wire> {
    assert!(
        (1..64).contains(&k) && (1u128 << k) < u128::from(S::F::ORDER_U64),
        "fresh_bytes: 2^{k} must be below the field order"
    );
    bytes_below(b, inputs, k, value)
}

/// [`fresh_bytes`] without the bound `2^k < p`: the caller argues that its
/// equation on `Σ_i 256^i·byte_i < 2^k` cannot wrap (the KoalaBear
/// canonical decomposition, `k = 31`: the sum is below `2^31 < 2p`).
pub(crate) fn bytes_below<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    inputs: &[Wire],
    k: usize,
    value: impl Fn(&[S::F]) -> S::F + Send + Sync + 'static,
) -> Vec<Wire> {
    assert!((1..64).contains(&k), "bytes_below: 1 ≤ {k} < 64");
    let n = k.div_ceil(8);
    let r = k - 8 * (n - 1);
    let bytes = b.hint(
        inputs,
        n,
        Box::new(move |v| {
            let x = value(v).as_canonical_u64();
            (0..n)
                .map(|i| S::F::from_u64((x >> (8 * i)) & 0xff))
                .collect()
        }),
    );
    for &byte in &bytes {
        b.range_byte(byte);
    }
    if r < 8 {
        let shifted = lin_folded(b, &[(pow2(8 - r), bytes[n - 1])], S::F::ZERO);
        b.range_byte(shifted);
    }
    bytes
}

/// The terms `Σ_i 256^i·byte_i` with coefficient `k`.
pub(crate) fn byte_terms<F: PrimeCharacteristicRing + Copy>(
    bytes: &[Wire],
    k: F,
) -> Vec<(F, Wire)> {
    bytes
        .iter()
        .enumerate()
        .map(|(i, &byte)| (k * F::from_u64(1 << (8 * i)), byte))
        .collect()
}
