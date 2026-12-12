//! Borrow chains, equality bits and selection.

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use super::{RangedLimbs, assert_lin_folded, byte_terms, fresh_bytes, gate, lin_folded, pow2};
use crate::{CircuitBuilder, Wire};

/// The last borrow of a chain: a constrained bit (an output), or the
/// constant 0 (the comparison required).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Last {
    Bit,
    Zero,
}

/// The borrow chain of `a < c` (`strict`) or `a ≤ c` on little-endian limbs
/// of `m` bits (spec §2.6 "borrow chain"): in column `k`,
///
/// ```text
/// c_k − a_k − β_{k−1} = d_k − 2^m·β_k,     β_{−1} = strict ? 1 : 0,
/// ```
///
/// with every difference limb `d_k < 2^m` (fresh bytes, range-checked; no
/// separate wire) and every borrow `β_k` a bit (`β·β − β = 0`). Returns the
/// last borrow `β`: `β = 0 ⇔ c − a − [strict] ≥ 0`, i.e. `1 − β` is the bit
/// of `a < c` (resp. `a ≤ c`). Precondition, in the operands' type: every
/// limb of `a` and `c` is below `2^m` ([`RangedLimbs`] of `m` bits), `a`
/// and `c` of the same non-zero length.
///
/// Sound: in each column both sides are integers in `[−2^m, 2^m)` (the
/// left: limbs `< 2^m`, a bit; the right: `d_k < 2^m`, a bit), so they
/// differ by less than `2^{m+1} < p` and the column holds over the
/// integers.
/// Weighting column `k` by `2^{mk}` and summing telescopes the borrows:
/// `c − a − [strict] = Σ_k d_k·2^{mk} − 2^{mn}·β_{n−1}` with
/// `0 ≤ Σ_k d_k·2^{mk} < 2^{mn}`, so `β_{n−1} = 1` iff the left side is
/// negative. A borrow that is not a bit (a field solution of its column)
/// is rejected by its bit constraint.
///
/// Constant limbs (e.g. those of `VRF_order`) are folded into the gates.
///
/// # Panics
///
/// If the lengths or the widths differ, a length is 0, or
/// `2^{m+1} + 2 ≥ p`.
pub fn borrow_chain<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &RangedLimbs,
    c: &RangedLimbs,
    strict: bool,
) -> Wire {
    let wires = borrow_chain_wires(b, a, c, strict);
    *wires.borrows.last().expect("one borrow per column")
}

/// The internal wires of a borrow chain (negative tests, and callers that
/// need an intermediate borrow).
#[derive(Clone, Debug)]
pub struct ChainWires {
    /// `β_0, β_1, …`: one per column, but the last column's when the chain
    /// asserts it 0 ([`assert_lt`], [`assert_le`]).
    pub borrows: Vec<Wire>,
    /// The bytes of each column's difference limb `d_k`, little-endian.
    pub diffs: Vec<Vec<Wire>>,
}

/// [`borrow_chain`], with every borrow and difference byte.
pub fn borrow_chain_wires<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &RangedLimbs,
    c: &RangedLimbs,
    strict: bool,
) -> ChainWires {
    chain(b, a, c, strict, Last::Bit)
}

/// The bit `a < c` on `m`-bit limbs: `1 − β` of the strict
/// [`borrow_chain`] (one more gate).
pub fn lt_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, a: &RangedLimbs, c: &RangedLimbs) -> Wire {
    let beta = borrow_chain(b, a, c, true);
    lin_folded(b, &[(S::F::NEG_ONE, beta)], S::F::ONE)
}

/// `a < c` on `m`-bit limbs, required: the strict [`borrow_chain`] with the
/// last borrow constrained 0 (the constant 0 in the last column, so
/// that `a < c` holds strictly). Same precondition. Returns the chain's wires (negative tests).
pub fn assert_lt<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &RangedLimbs,
    c: &RangedLimbs,
) -> ChainWires {
    chain(b, a, c, true, Last::Zero)
}

/// `a ≤ c` on `m`-bit limbs, required: the non-strict [`borrow_chain`] with
/// the last borrow constrained 0. Same precondition. Returns the chain's
/// wires (negative tests).
pub fn assert_le<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &RangedLimbs,
    c: &RangedLimbs,
) -> ChainWires {
    chain(b, a, c, false, Last::Zero)
}

fn chain<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &RangedLimbs,
    c: &RangedLimbs,
    strict: bool,
    last: Last,
) -> ChainWires {
    assert!(
        !a.is_empty() && a.len() == c.len(),
        "borrow chain: limb counts {} and {} must be equal and non-zero",
        a.len(),
        c.len()
    );
    assert_eq!(
        a.bits(),
        c.bits(),
        "borrow chain: limbs of {} and {} bits",
        a.bits(),
        c.bits()
    );
    let m = a.bits();
    assert!(
        m < 62 && (1u128 << (m + 1)) + 2 < u128::from(S::F::ORDER_U64),
        "borrow chain: 2^({m} + 1) + 2 must be below the field order"
    );
    let n = a.len();
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    // The incoming borrow: a wire, or the constant `strict` of column 0.
    let mut prev: Result<Wire, S::F> = Err(if strict { one } else { zero });
    let mut wires = ChainWires {
        borrows: Vec::with_capacity(n),
        diffs: Vec::with_capacity(n),
    };
    for k in 0..n {
        // Hint inputs: c_k, a_k, then β_{k−1} if it is a wire.
        let mut inputs = vec![c[k], a[k]];
        let prev_const = match prev {
            Ok(w) => {
                inputs.push(w);
                None
            }
            Err(v) => Some(v),
        };
        let incoming = move |v: &[S::F]| prev_const.unwrap_or_else(|| v[2]);
        let beta = (k + 1 < n || last == Last::Bit).then(|| {
            let beta = b.hint1(&inputs, move |v| {
                let diff = i128::from(v[0].as_canonical_u64())
                    - i128::from(v[1].as_canonical_u64())
                    - i128::from(incoming(v).as_canonical_u64());
                S::F::from_bool(diff < 0)
            });
            b.assert_bool(beta);
            beta
        });
        // d_k = c_k − a_k − β_{k−1} + 2^m·β_k, as the field element the
        // cells give (a cheating β gives its own d).
        let mut d_inputs = inputs.clone();
        let n_in = inputs.len();
        if let Some(beta) = beta {
            d_inputs.push(beta);
        }
        let bytes = fresh_bytes(b, &d_inputs, m, move |v| {
            let beta = if v.len() > n_in { v[n_in] } else { S::F::ZERO };
            v[0] - v[1] - incoming(v) + pow2::<S::F>(m) * beta
        });
        // c_k − a_k − β_{k−1} + 2^m·β_k − Σ_i 256^i·byte_i = 0.
        let mut terms = vec![(one, c[k]), (-one, a[k])];
        let mut constant = zero;
        match prev {
            Ok(w) => terms.push((-one, w)),
            Err(v) => constant = -v,
        }
        if let Some(beta) = beta {
            terms.push((pow2(m), beta));
        }
        terms.extend(byte_terms(&bytes, -one));
        assert_lin_folded(b, &terms, constant);
        wires.diffs.push(bytes);
        if let Some(beta) = beta {
            wires.borrows.push(beta);
            prev = Ok(beta);
        }
    }
    wires
}

/// The bit `x = y`, by the inverse gadget of spec §2.6 O5: with
/// `δ = x − y` and hinted `inv`, `eq`, the constraints `δ·inv = 1 − eq` and
/// `δ·eq = 0`.
///
/// Sound: if `δ ≠ 0` the second forces `eq = 0`; if `δ = 0` the first
/// forces `eq = 1`. So `eq` is a bit, the right one, whatever the hints.
/// Gate rows: 3 (`δ` and the two constraints); 2 when `y` (or `x`) is a
/// constant, folded into the constraints.
pub fn eq_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, x: Wire, y: Wire) -> Wire {
    eq_bit_wires(b, x, y).0
}

/// [`eq_bit`], with its hinted inverse: `(eq, inv)` (negative tests).
pub fn eq_bit_wires<S: AirSuite>(b: &mut CircuitBuilder<S>, x: Wire, y: Wire) -> (Wire, Wire) {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    // δ = u − k with u a wire and k a constant (0 for a wire difference).
    let (u, k) = match (b.constant_value(x), b.constant_value(y)) {
        (_, Some(k)) => (x, k),
        (Some(k), None) => (y, k),
        (None, None) => (lin_folded(b, &[(one, x), (-one, y)], zero), zero),
    };
    let inv = b.hint1(&[u], move |v| {
        (v[0] - k).try_inverse().unwrap_or(S::F::ZERO)
    });
    let eq = b.hint1(&[u], move |v| S::F::from_bool(v[0] == k));
    // u·inv − k·inv + eq − 1 = 0.
    gate(b, one, [zero, -k, one, zero], -one, [u, inv, eq, eq]);
    // u·eq − k·eq = 0.
    gate(b, one, [zero, -k, zero, zero], zero, [u, eq, eq, eq]);
    (eq, inv)
}

/// `bit ? x : y`, as `bit·(x − y) + y` (2 gate rows). `bit` must be a bit
/// (constrained by the caller).
///
/// A constant `x` or `y` (a [`CircuitBuilder::constant`] wire) is folded into
/// the coefficients of the difference gate (`assert_lin_folded`): the constraints
/// are `δ = x − y` with the constant a preprocessed literal, and
/// `bit·δ + y − out = 0`. For `x` the constant 0 (the PoQ Leader padding,
/// O4 (f)) this is `out = y − bit·y`: no cell holds the 0, so a prover
/// cannot set it.
pub fn select<S: AirSuite>(b: &mut CircuitBuilder<S>, bit: Wire, x: Wire, y: Wire) -> Wire {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let delta = lin_folded(b, &[(one, x), (-one, y)], zero);
    let out = b.hint1(&[bit, delta, y], |v| v[0] * v[1] + v[2]);
    // bit·δ + y − out = 0.
    gate(b, one, [zero, zero, one, -one], zero, [bit, delta, y, out]);
    out
}
