//! Range checks of limbs, exact splits and signed ranges.

use std::ops::Deref;

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use super::{assert_lin_folded, from_i64, lin_folded, pow2};
use crate::{CircuitBuilder, Wire};

/// Little-endian limbs each proven below `2^bits`: the precondition of the
/// borrow chains ([`borrow_chain`] and the comparisons built on it), as a
/// type. Built only by gadgets that prove it: [`range_limbs`] (a range
/// check per limb), [`canonical_limbs`] (the canonical limbs of an element)
/// and [`BigLimbs::ranged`] (the [`BigLimbs`] invariant: range-checked
/// wires or constants below `2^m`).
///
/// [`borrow_chain`]: super::borrow_chain
/// [`canonical_limbs`]: super::canonical_limbs
/// [`BigLimbs`]: super::BigLimbs
/// [`BigLimbs::ranged`]: super::BigLimbs::ranged
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RangedLimbs {
    limbs: Vec<Wire>,
    bits: usize,
}

impl RangedLimbs {
    /// `limbs`, each of which the caller has proven below `2^bits` (a range
    /// check, or a constant below `2^bits`).
    pub(crate) fn proven(limbs: Vec<Wire>, bits: usize) -> Self {
        Self { limbs, bits }
    }

    /// `limbs` taken as ranged without any check (tests of the comparison
    /// gadgets on unchecked operands, and of their gate counts).
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn assume_ranged(limbs: &[Wire], bits: usize) -> Self {
        Self::proven(limbs.to_vec(), bits)
    }

    /// The bound: every limb is below `2^bits`.
    pub fn bits(&self) -> usize {
        self.bits
    }

    /// The limbs, least significant first.
    pub fn wires(&self) -> &[Wire] {
        &self.limbs
    }
}

impl Deref for RangedLimbs {
    type Target = [Wire];

    fn deref(&self) -> &[Wire] {
        &self.limbs
    }
}

/// Every limb `< 2^bits` (`2^bits < p`): one `range_bits` per limb.
/// Returns the limbs as [`RangedLimbs`].
///
/// Sound: `range_bits` binds the limb to bytes that the byte bus bounds,
/// whose weighted sum is below `2^bits < p` and so does not wrap.
pub fn range_limbs<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    limbs: &[Wire],
    bits: usize,
) -> RangedLimbs {
    for &limb in limbs {
        b.range_bits(limb, bits);
    }
    RangedLimbs::proven(limbs.to_vec(), bits)
}

/// The exact little-endian split of `w` into parts of `widths` bits:
/// `w = Σ_i x_i·2^{o_i}` with `o_i = Σ_{j<i} widths_j`, each `x_i < 2^{widths_i}`
/// (range-checked). It proves `w < 2^W`, `W = Σ widths`, which must satisfy
/// `2^W < p`. Returns the parts, least significant first.
///
/// Sound: the right side is below `2^W < p`, so the equation holds over the
/// integers and the parts are the base-`2^width` digits of the integer
/// `[w]`, unique. Used to split an encoding limb (`b` bits) into
/// multiplication limbs (`m` bits, O3): one encoding limb only, never a
/// recomposition across limbs (§2.6 "From field to integer").
///
/// # Panics
///
/// If a width is 0 or `2^W ≥ p`.
pub fn split<S: AirSuite>(b: &mut CircuitBuilder<S>, w: Wire, widths: &[usize]) -> Vec<Wire> {
    let total: usize = widths.iter().sum();
    assert!(
        widths.iter().all(|&k| k > 0)
            && total < 64
            && (1u128 << total) < u128::from(S::F::ORDER_U64),
        "split: widths {widths:?} must be non-zero with 2^Σ below the field order"
    );
    let ws = widths.to_vec();
    let parts = b.hint(
        &[w],
        widths.len(),
        Box::new(move |v| {
            let mut x = v[0].as_canonical_u64();
            ws.iter()
                .map(|&k| {
                    let part = x & ((1 << k) - 1);
                    x >>= k;
                    S::F::from_u64(part)
                })
                .collect()
        }),
    );
    let mut terms = Vec::with_capacity(parts.len() + 1);
    let mut offset = 0;
    for (&part, &k) in parts.iter().zip(widths) {
        b.range_bits(part, k);
        terms.push((pow2::<S::F>(offset), part));
        offset += k;
    }
    terms.push((S::F::NEG_ONE, w));
    assert_lin_folded(b, &terms, S::F::ZERO);
    parts
}

/// `c ∈ [lo, hi]` exactly, for a span `hi − lo + 1 = 2^w` (the C5
/// carries, `[−8, 7]` at the spec's slots, O2): `c − lo ∈ [0, 2^w)`. A
/// caller whose honest range is not a power of two passes its power-of-two
/// superset (C5: `[−O, −O + 2^w)` around the honest `[−O, I − 1]`).
///
/// Sound: `range_bits` proves the field element `c − lo` is an integer
/// below `2^w < p`; `c` is that integer plus `lo`.
///
/// # Panics
///
/// If `hi < lo`, the span is not a power of two (the check would prove
/// `[lo, lo + 2^⌈log2 span⌉)`, not `[lo, hi]`), or `2^w ≥ p`.
pub fn range_signed<S: AirSuite>(b: &mut CircuitBuilder<S>, c: Wire, lo: i64, hi: i64) {
    assert!(lo <= hi, "range_signed: empty range [{lo}, {hi}]");
    let span = (i128::from(hi) - i128::from(lo) + 1) as u128;
    assert!(
        span.is_power_of_two(),
        "range_signed: the span of [{lo}, {hi}] is not a power of two"
    );
    let w = span.trailing_zeros() as usize;
    let shifted = lin_folded(b, &[(S::F::ONE, c)], -from_i64::<S::F>(lo));
    b.range_bits(shifted, w);
}
