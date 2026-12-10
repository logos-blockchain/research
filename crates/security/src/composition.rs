//! The composed soundness level: the algebraic terms and the hash term added
//! as the Fiat–Shamir bound adds them (proof-system review 2026-12-10, S-3).
//!
//! The round-by-round terms compose by their minimum, `alg` (2024/1553
//! Thm 1–2: `ε_RbR = max_r ε_r`, then `(t + k)·ε_RbR` for the non-interactive
//! argument). The hash term does not: the BCS / Chiesa–Yogev bound adds it.
//! An attacker making `T` permutation calls succeeds with probability at most
//!
//! ```text
//!     T·2^−alg + T²·2^−2b + Σ_lin T·2^−b_lin
//! ```
//!
//! - `b` is the smallest bits of the exponent-2 generic terms
//!   ([`crate::hash::GenericTerm`]): the digest collision, the leaf-sponge
//!   capacity and the duplex capacity (and the meet-in-the-middle compression
//!   when no lane is fixed). They are one event class, `q²/2^c` of the sponge
//!   bound, and count once (review ruling B1, as the review's V1 note models
//!   it with Goldilocks' `T²/(2p⁴)`).
//! - `b_lin` runs over the exponent-1 terms: the fixed compression lanes and
//!   the IV hit. They add.
//!
//! The composed level is the `x` at which that bound reaches 1 with
//! `T = 2^x` ([`composed_bits`]), never rounded up, then capped at the
//! permutations' design level of 128 bits
//! ([`crate::hash::PERMUTATION_DESIGN_BITS`]). The cap is a minimum, not a
//! term: it states where algebraic attacks on the permutation are excluded,
//! not a probability. On Goldilocks (`b = 128.5`) a row needs an algebraic
//! level of about 129.0 to compose to 128; on KoalaBear (`b = 139.95`) about
//! 128.0 ([`required_algebraic_bits`]).

use crate::TARGET_BITS;
use crate::hash::{HashTerm, PERMUTATION_DESIGN_BITS};

/// The label every composed figure is printed with.
pub const COMPOSITION_LABEL: &str = "hash term additive (BCS / Chiesa–Yogev): \
     T·2^−alg + T²·2^−2b + Σ T·2^−b_lin = 1, the digest, leaf-sponge and duplex-capacity \
     birthday events counted once at the smallest b; capped at the permutations' 128-bit \
     design level";

/// The hash side of the bound at `T = 2^x`: the exponent-2 class once at its
/// smallest `b`, every exponent-1 term added.
fn hash_probability(x: f64, hash: &HashTerm) -> f64 {
    let birthday = hash
        .terms
        .iter()
        .filter(|t| t.exponent == 2)
        .map(|t| t.bits)
        .fold(f64::INFINITY, f64::min);
    let linear: f64 = hash
        .terms
        .iter()
        .filter(|t| t.exponent == 1)
        .map(|t| (x - t.bits).exp2())
        .sum();
    (2.0 * (x - birthday)).exp2() + linear
}

/// The largest `x` (to `10^-12`) with `2^{x−alg} + hash(2^x) ≤ 1`, uncapped.
fn solve(algebraic: f64, hash: &HashTerm) -> f64 {
    let total = |x: f64| (x - algebraic).exp2() + hash_probability(x, hash);
    let smallest = hash.terms.iter().map(|t| t.bits).fold(algebraic, f64::min);
    // At most four terms: each below 2^-3 at `smallest − 3`, one at 1 at
    // `smallest`.
    let (mut lo, mut hi) = (smallest - 3.0, smallest);
    while hi - lo > 1e-12 {
        let mid = 0.5 * (lo + hi);
        if total(mid) <= 1.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The composed level of an algebraic level `algebraic` under `hash`
/// (module documentation), capped at the permutations' design level, never
/// below 0.
pub fn composed_bits(algebraic: f64, hash: &HashTerm) -> f64 {
    solve(algebraic, hash).clamp(0.0, PERMUTATION_DESIGN_BITS)
}

/// Whether the hash term sets the composed level: the design cap binds, or
/// the hash side of the bound is at least the algebraic side at the solution.
pub(crate) fn hash_binds(algebraic: f64, hash: &HashTerm) -> bool {
    let x = solve(algebraic, hash);
    x >= PERMUTATION_DESIGN_BITS || hash_probability(x, hash) >= (x - algebraic).exp2()
}

/// The smallest algebraic level that composes to 128 bits under `hash`
/// (`+∞` when the hash term alone stays below 128): about 129.0 on
/// Goldilocks, 128.0 on KoalaBear.
pub fn required_algebraic_bits(hash: &HashTerm) -> f64 {
    let room = 1.0 - hash_probability(TARGET_BITS, hash);
    if room <= 0.0 || hash.bits < TARGET_BITS {
        return f64::INFINITY;
    }
    // `2^{128−alg} = room`, then up past the bisection's rounding.
    let mut algebraic = TARGET_BITS - room.log2();
    while composed_bits(algebraic, hash) < TARGET_BITS {
        algebraic += 1e-9;
    }
    algebraic
}
