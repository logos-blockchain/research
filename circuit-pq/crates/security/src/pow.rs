//! Proof of work: the exact credit of a `g`-bit grind and the largest `g` an
//! honest prover can always meet (on KoalaBear the witness is one element,
//! so large grinds can have no solution).
//!
//! The challenger checks a grind by sampling one base element `x` after the
//! witness and testing that its `g` low bits are zero. Over a uniform `x`
//! that succeeds for `λ_g = ⌊(p − 1)/2^g⌋ + 1` of the `p` values, so the
//! grind costs the attacker `p/λ_g` tries: [`credit_bits`] is
//! `log2 p − log2 λ_g`, not `g`. On KoalaBear (`p − 1 = 127·2^24`) it is
//! `4.4·10^-5` bits short of `g` at `g = 16` and 0.0113 bits short for every
//! `g ≥ 24`; on Goldilocks the difference is below `10^-14`.
//!
//! The witness is one base element, so a transcript state has no valid
//! witness with probability about `e^{−λ_g}`, and the honest prover then
//! fails. [`max_pow_bits`] keeps that below `2^-128`: `λ_g ≥ 89`
//! (`89 > 128·ln 2`), 24 bits on KoalaBear and 57 on Goldilocks.

use crate::BaseField;

/// The least `λ_g` admitted: `e^{−λ_g} ≤ 2^-128` needs `λ_g ≥ 128·ln 2`.
pub const MIN_WITNESSES: u64 = 89;

/// `λ_g = ⌊(p − 1)/2^g⌋ + 1`: the base elements whose `g` low bits are zero.
const fn witnesses(field: BaseField, g: usize) -> u64 {
    if g >= 64 {
        1
    } else {
        ((field.order() - 1) >> g) + 1
    }
}

/// The soundness a `g`-bit proof of work adds: `log2 p − log2 λ_g` (0 for
/// `g = 0`).
pub fn credit_bits(field: BaseField, g: usize) -> f64 {
    if g == 0 {
        return 0.0;
    }
    field.log2_order() - (witnesses(field, g) as f64).log2()
}

/// The largest `g` with `λ_g ≥ 89` ([`MIN_WITNESSES`]): 24 on KoalaBear, 57
/// on Goldilocks.
pub const fn max_pow_bits(field: BaseField) -> usize {
    let mut g = 0;
    while witnesses(field, g + 1) >= MIN_WITNESSES {
        g += 1;
    }
    g
}
