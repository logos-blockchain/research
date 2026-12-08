//! Digest equality, zero test, order (spec §2.3, §2.6 O1) and distinctness
//! (O5).

use std::ops::Range;

use p3_field::{Field, PrimeCharacteristicRing};
use pq_air::AirSuite;

use super::{
    CANONICAL_LIMBS, assert_lin, assert_lt, borrow_chain, canonical_digest, canonical_limbs, eq_bit,
};
use super::{gate, lin, mul_limb_bits};
use crate::{CircuitBuilder, Wire};

fn check_lengths(x: &[Wire], y: &[Wire]) {
    assert!(
        !x.is_empty() && x.len() == y.len(),
        "digests of lengths {} and {} are not comparable",
        x.len(),
        y.len()
    );
}

/// The product of `bits` (bits), one `mul` gate per factor after the first.
fn product<S: AirSuite>(b: &mut CircuitBuilder<S>, bits: &[Wire]) -> Wire {
    let (&first, rest) = bits.split_first().expect("at least one bit");
    rest.iter().fold(first, |acc, &e| b.mul(acc, e))
}

/// The bit `x = y` on all `D` elements (O5): the product of the per-element
/// [`eq_bit`]s ([`digest_eq_bit_wires`]`.bit`).
pub fn digest_eq_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &[Wire], y: &[Wire]) -> Wire {
    digest_eq_bit_wires(b, x, y).bit
}

/// The internal wires of [`digest_eq_bit_wires`] (negative tests).
#[derive(Clone, Debug)]
pub struct DigestEqWires {
    /// The per-element equality bits.
    pub eqs: Vec<Wire>,
    /// The gate rows of each element's inverse gadget.
    pub rows: Vec<Range<usize>>,
    /// Their product: the bit `x = y`.
    pub bit: Wire,
}

/// [`digest_eq_bit`], with the per-element bits and their rows: one
/// [`eq_bit`] per element (an inverse gadget, the right bit whatever its
/// hints), then their product, one `mul` gate per factor after the first.
///
/// Sound: each factor is the right bit, so the product is 1 iff every
/// element is equal — no prefix suffices (O5).
pub fn digest_eq_bit_wires<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    x: &[Wire],
    y: &[Wire],
) -> DigestEqWires {
    check_lengths(x, y);
    let mut eqs = Vec::with_capacity(x.len());
    let mut rows = Vec::with_capacity(x.len());
    for (&u, &v) in x.iter().zip(y) {
        let start = b.num_gate_rows();
        eqs.push(eq_bit(b, u, v));
        rows.push(start..b.num_gate_rows());
    }
    let bit = product(b, &eqs);
    DigestEqWires { eqs, rows, bit }
}

/// `x = y` on all `D` elements (O5), required: one equality per element.
pub fn assert_digest_eq<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &[Wire], y: &[Wire]) {
    check_lengths(x, y);
    for (&u, &v) in x.iter().zip(y) {
        assert_lin(b, &[(S::F::ONE, u), (S::F::NEG_ONE, v)], S::F::ZERO);
    }
}

/// The bit `x = 0^D` (O5: P5's and Q4's `next_nf = 0^D`): the product of the
/// per-element [`eq_bit`]s against the constant 0.
pub fn digest_is_zero_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &[Wire]) -> Wire {
    assert!(!x.is_empty(), "an empty digest");
    let zero = b.constant(S::F::ZERO);
    let eqs: Vec<Wire> = x.iter().map(|&u| eq_bit(b, u, zero)).collect();
    product(b, &eqs)
}

/// The bit `a < c` in the digest order (§2.3), per-element form (§2.6 O1):
/// the canonical limbs of every element of `a` and `c`
/// ([`canonical_limbs`]), then [`digest_lt_bit_canonical`]. For a
/// comparison whose result is an output bit (P5's `nf < next_nf`, both of
/// Q4's comparisons).
pub fn digest_lt_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, a: &[Wire], c: &[Wire]) -> Wire {
    check_lengths(a, c);
    let a_limbs = canonical_digest(b, a);
    let c_limbs = canonical_digest(b, c);
    digest_lt_bit_canonical(b, a, &a_limbs, c, &c_limbs)
}

/// [`digest_lt_bit`] on canonical limbs the caller already holds
/// (`a_limbs[i]` = [`canonical_limbs`] of `a[i]`, likewise `c`; a digest
/// compared twice, like Q4's `nf`, is decomposed once).
///
/// For each element: `lt_i = 1 − β_i` with `β_i` the last borrow of the
/// strict [`borrow_chain`] `[a_i] < [c_i]` on the canonical limbs, and
/// `eq_i` = [`eq_bit`]`(a_i, c_i)` (`i < D − 1`). The bit is
/// `Σ_i lt_i·P_i` with `P_0 = 1`, `P_{i+1} = P_i·eq_i` (the prefix before
/// `i` equal), accumulated as `acc_i = acc_{i−1} + P_i − β_i·P_i`.
///
/// Sound: canonical limbs make `[a_i]`, `[c_i]` the canonical integers, so
/// `lt_i` is `[a_i] < [c_i]` and, the element encoding being injective,
/// `eq_i` is `[a_i] = [c_i]`. A term is 1 only at the first index `j` where
/// the elements differ, and only if `[a_j] < [c_j]` (at `j`, `eq_j = 0`
/// zeroes every later `P`), so at most one term is 1 and the sum is the
/// lexicographic bit. Every index is computed: no index is a hint.
///
/// # Panics
///
/// If the lengths differ or a limb vector is not [`CANONICAL_LIMBS`] long.
pub fn digest_lt_bit_canonical<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &[Wire],
    a_limbs: &[Vec<Wire>],
    c: &[Wire],
    c_limbs: &[Vec<Wire>],
) -> Wire {
    check_lengths(a, c);
    assert!(
        a_limbs.len() == a.len()
            && c_limbs.len() == c.len()
            && a_limbs
                .iter()
                .chain(c_limbs)
                .all(|l| l.len() == CANONICAL_LIMBS),
        "digest_lt_bit_canonical: one canonical limb vector per element"
    );
    let d = a.len();
    let m = mul_limb_bits::<S::F>();
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let betas: Vec<Wire> = (0..d)
        .map(|i| borrow_chain(b, &a_limbs[i], &c_limbs[i], m, true))
        .collect();
    if d == 1 {
        return lin(b, &[(-one, betas[0])], one);
    }
    let eqs: Vec<Wire> = (0..d - 1).map(|i| eq_bit(b, a[i], c[i])).collect();
    // P_1 = eq_0; acc_1 = (1 − β_0) + P_1 − β_1·P_1.
    let mut p = eqs[0];
    let mut acc = b.hint1(&[betas[0], p, betas[1]], |v| {
        (S::F::ONE - v[0]) + v[1] - v[2] * v[1]
    });
    // −β_1·P_1 + P_1 − β_0 + 1 − acc_1 = 0.
    gate(
        b,
        -one,
        [zero, one, -one, -one],
        one,
        [betas[1], p, betas[0], acc],
    );
    for i in 2..d {
        p = b.mul(p, eqs[i - 1]);
        let next = b.hint1(&[acc, p, betas[i]], |v| v[0] + v[1] - v[2] * v[1]);
        // −β_i·P_i + P_i + acc_{i−1} − acc_i = 0.
        gate(
            b,
            -one,
            [zero, one, one, -one],
            zero,
            [betas[i], p, acc, next],
        );
        acc = next;
    }
    acc
}

/// The internal wires of [`assert_digest_lt`] (negative tests): the one-hot
/// selector and the canonical limbs of the selected elements.
#[derive(Clone, Debug)]
pub struct OneHotLt {
    /// `s_0..s_{D−1}`.
    pub selector: Vec<Wire>,
    /// The canonical limbs of `A = Σ_i s_i·a_i`.
    pub a_limbs: Vec<Wire>,
    /// The canonical limbs of `C = Σ_i s_i·c_i`.
    pub c_limbs: Vec<Wire>,
}

/// `a < c` in the digest order (§2.3), required: the one-hot selector form
/// (§2.6 O1, P4 only). With a hinted selector `s` (each `s_i` a bit,
/// `Σ_i s_i = 1`) and `pre_i = Σ_{t>i} s_t`: `pre_i·(a_i − c_i) = 0` for
/// every `i < D − 1`, the selected elements `A = Σ_i s_i·a_i`,
/// `C = Σ_i s_i·c_i`, their [`canonical_limbs`], and [`assert_lt`] on them.
///
/// Sound: `s` is one-hot at some `j`, so `pre_i = 1` exactly for `i < j`
/// and the elements before `j` are equal (as elements, hence as canonical
/// integers); `A = a_j`, `C = c_j`, and the chain proves `[a_j] < [c_j]` on
/// canonical limbs. That is `a < c`. For `a ≥ c` no selector satisfies the
/// constraints: an index after the first difference has `pre = 1` there
/// (N1d), and the first difference has `[a_j] > [c_j]`. Cheaper than the
/// per-element form (two canonical decompositions instead of `2D`), but it
/// cannot express a false comparison: never for an output bit.
pub fn assert_digest_lt<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &[Wire],
    c: &[Wire],
) -> OneHotLt {
    check_lengths(a, c);
    let d = a.len();
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let mut inputs = a.to_vec();
    inputs.extend(c);
    // Honest: one-hot at the first differing index (index 0 if equal).
    let selector = b.hint(
        &inputs,
        d,
        Box::new(move |v| {
            let j = (0..d).find(|&i| v[i] != v[d + i]).unwrap_or(0);
            (0..d).map(|i| S::F::from_bool(i == j)).collect()
        }),
    );
    for &s in &selector {
        b.assert_bool(s);
    }
    let sum: Vec<(S::F, Wire)> = selector.iter().map(|&s| (one, s)).collect();
    assert_lin(b, &sum, -one);
    // pre_i = Σ_{t>i} s_t for i < D − 1: pre_{D−2} = s_{D−1},
    // pre_i = pre_{i+1} + s_{i+1}.
    let mut pre = selector[1..].to_vec();
    for i in (0..d.saturating_sub(2)).rev() {
        pre[i] = lin(b, &[(one, pre[i + 1]), (one, selector[i + 1])], zero);
    }
    for i in 0..d - 1 {
        // pre_i·(a_i − c_i) = 0.
        match b.constant_value(c[i]) {
            Some(k) => gate(
                b,
                one,
                [-k, zero, zero, zero],
                zero,
                [pre[i], a[i], a[i], a[i]],
            ),
            None => {
                let delta = lin(b, &[(one, a[i]), (-one, c[i])], zero);
                gate(b, one, [zero; 4], zero, [pre[i], delta, delta, delta]);
            }
        }
    }
    let sel_a = selected(b, &selector, a);
    let sel_c = selected(b, &selector, c);
    let a_limbs = canonical_limbs(b, sel_a);
    let c_limbs = canonical_limbs(b, sel_c);
    assert_lt(b, &a_limbs, &c_limbs, mul_limb_bits::<S::F>());
    OneHotLt {
        selector,
        a_limbs,
        c_limbs,
    }
}

/// `Σ_i s_i·x_i`: one gate per term (`acc_i = acc_{i−1} + s_i·x_i`).
fn selected<S: AirSuite>(b: &mut CircuitBuilder<S>, s: &[Wire], x: &[Wire]) -> Wire {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let mut acc = b.mul(s[0], x[0]);
    for i in 1..x.len() {
        let next = b.hint1(&[acc, s[i], x[i]], |v| v[0] + v[1] * v[2]);
        // s_i·x_i + acc − next = 0.
        gate(
            b,
            one,
            [zero, zero, one, -one],
            zero,
            [s[i], x[i], acc, next],
        );
        acc = next;
    }
    acc
}

/// The internal wires of [`assert_distinct_when`] (negative tests).
#[derive(Clone, Debug)]
pub struct DistinctWires {
    /// The hinted selector `s_0..s_{D−1}`.
    pub selector: Vec<Wire>,
    /// The hinted inverse of `z = Σ_e s_e·(x_e − y_e)`.
    pub inv: Wire,
}

/// `gate = 1 ⇒ x ≠ y` (C2, O5); `gate = 0` imposes nothing. With a hinted
/// selector `s` (honestly one-hot at the first index where `x` and `y`
/// differ) and a hinted `inv`: `z = Σ_e s_e·(x_e − y_e)` and the gate
/// `z·inv = gate`.
///
/// Sound: for `gate ≠ 0`, `z·inv = gate` forces `z ≠ 0`, and `z = 0`
/// whenever `x = y`, whatever `s` (O5: "an inverse proves distinctness
/// soundly whatever the combination"); `s` needs no constraint. Complete:
/// for `x ≠ y`, the one-hot `s` gives `z = x_j − y_j ≠ 0` and
/// `inv = gate·z^{-1}`; for `gate = 0`, `inv = 0`. Every element is
/// compared (O5). Gate rows: `2D + 1`.
pub fn assert_distinct_when<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    gate_bit: Wire,
    x: &[Wire],
    y: &[Wire],
) -> DistinctWires {
    check_lengths(x, y);
    let d = x.len();
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let mut inputs = x.to_vec();
    inputs.extend(y);
    let selector = b.hint(
        &inputs,
        d,
        Box::new(move |v| {
            let j = (0..d).find(|&i| v[i] != v[d + i]).unwrap_or(0);
            (0..d).map(|i| S::F::from_bool(i == j)).collect()
        }),
    );
    // z = Σ_e s_e·x_e − Σ_e s_e·y_e: one gate per product.
    let mut z = b.mul(selector[0], x[0]);
    for e in 1..d {
        let next = b.hint1(&[z, selector[e], x[e]], |v| v[0] + v[1] * v[2]);
        gate(
            b,
            one,
            [zero, zero, one, -one],
            zero,
            [selector[e], x[e], z, next],
        );
        z = next;
    }
    for e in 0..d {
        let next = b.hint1(&[z, selector[e], y[e]], |v| v[0] - v[1] * v[2]);
        // −s_e·y_e + z − next = 0.
        gate(
            b,
            -one,
            [zero, zero, one, -one],
            zero,
            [selector[e], y[e], z, next],
        );
        z = next;
    }
    let inv = b.hint1(&[z, gate_bit], |v| {
        v[0].try_inverse().map_or(S::F::ZERO, |i| i * v[1])
    });
    // z·inv − gate = 0.
    gate(
        b,
        one,
        [zero, zero, -one, zero],
        zero,
        [z, inv, gate_bit, gate_bit],
    );
    DistinctWires { selector, inv }
}
