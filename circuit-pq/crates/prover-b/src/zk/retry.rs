//! The restart rule (spec §12.6): an attempt restarts, with a fresh counter
//! and fresh entropy, exactly when a LogUp fingerprint is zero on a row of
//! `H`, or when `ζ ∈ H′ ∪ K`; after [`MAX_ATTEMPTS`] rejected attempts the
//! prover returns an error and releases nothing.
//!
//! No challenge other than `ζ` is ever rejected: HAK (ePrint 2024/1037)
//! Lemma 4 and Theorem 7 hold for every fixed constraint challenge, Lemma 2
//! for every fixed batching randomness, and B's randomizer is a uniform
//! extension-field polynomial added with coefficient 1, so no batching
//! coefficient can make it non-uniform (unlike prover A's base-field
//! randomizer columns combined by the FRI challenge).

use p3_field::{ExtensionField, TwoAdicField};

/// The most attempts of one proof.
pub const MAX_ATTEMPTS: usize = 8;

/// Why an attempt restarted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Restart {
    /// A LogUp fingerprint is zero on some row (the LogUp trace cannot be
    /// built: HAK, Appendix A).
    LogUpZero,
    /// `ζ` is in `H′` or in the LDE coset `K`.
    Zeta,
}

/// Whether `zeta` is a good out-of-domain point: outside `H′` (order
/// `2^log_t`, which contains the trace domain `H`) and outside the LDE coset
/// `shift · ⟨ω⟩` of `2^log_lde` points.
pub fn zeta_ok<F: TwoAdicField, EF: ExtensionField<F>>(
    zeta: EF,
    log_t: usize,
    log_lde: usize,
    shift: F,
) -> bool {
    zeta.exp_power_of_2(log_t) != EF::ONE
        && (zeta * shift.inverse()).exp_power_of_2(log_lde) != EF::ONE
}
