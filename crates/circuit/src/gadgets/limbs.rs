//! Range checks of limbs, exact splits and signed ranges.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use super::{assert_lin, from_i64, lin, pow2};
use crate::{CircuitBuilder, Wire};

/// Every limb `< 2^bits` (`2^bits < p`): one `range_bits` per limb.
///
/// Sound: `range_bits` binds the limb to bytes that the byte bus bounds,
/// whose weighted sum is below `2^bits < p` and so does not wrap.
pub fn range_limbs<S: AirSuite>(b: &mut CircuitBuilder<S>, limbs: &[Wire], bits: usize) {
    for &limb in limbs {
        b.range_bits(limb, bits);
    }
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
    assert_lin(b, &terms, S::F::ZERO);
    parts
}

/// `c − lo ∈ [0, 2^w)` with `w = ⌈log2(hi − lo + 1)⌉`: exactly
/// `c ∈ [lo, hi]` when `hi − lo + 1` is a power of two (the C5 carries,
/// `[−8, 7]`, O2), else `c ∈ [lo, lo + 2^w)`.
///
/// Sound: `range_bits` proves the field element `c − lo` is an integer
/// below `2^w < p`; `c` is that integer plus `lo`.
///
/// # Panics
///
/// If `hi < lo` or `2^w ≥ p`.
pub fn range_signed<S: AirSuite>(b: &mut CircuitBuilder<S>, c: Wire, lo: i64, hi: i64) {
    assert!(lo <= hi, "range_signed: empty range [{lo}, {hi}]");
    let span = (i128::from(hi) - i128::from(lo) + 1) as u128;
    let w = (128 - (span - 1).leading_zeros()) as usize;
    let shifted = lin(b, &[(S::F::ONE, c)], -from_i64::<S::F>(lo));
    b.range_bits(shifted, w);
}
