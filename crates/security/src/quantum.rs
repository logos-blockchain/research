//! The quantum estimate (security review §4.6, S4): reported, not binding.
//!
//! A Fiat–Shamir attacker searches for a transcript prefix whose proof of
//! work is valid and whose challenge is bad: the good fraction is `2^−g·ε`,
//! and amplitude amplification over that predicate costs `√(2^g/ε)`. Every
//! round's bits, algebraic and grinding alike, are halved (the exponents of
//! Chiesa–Manohar–Spooner, TCC 2019: `O(t²·ε_rbr + t³/2^d)`). Collisions cost
//! `2^{d/3}` (BHT, with large qRAM), so the estimate is
//!
//! ```text
//!     min_r((−log2 ε_r + g_r)/2, d/3, c/3)
//! ```
//!
//! with `d` the digest and `c` the capacity in bits. Any 128-bit classical
//! configuration is therefore about 64 bits quantum. "Grover halves the
//! grinding" is withdrawn: it would report 120 for 112 algebraic + 16
//! grinding bits, where this gives 64.
//!
//! Two limitations, stated in the label (proof-system review 2026-12-10,
//! S-9): CMS19 covers random-oracle hashing, not sponges over a public
//! permutation; and the estimate leaves out the permutations' design level
//! (no claim is made about quantum algebraic attacks on them).

use crate::hash::HashTerm;

/// The label every quantum figure is printed with.
pub const QUANTUM_LABEL: &str = "QROM-style estimate (CMS19 exponents, constants dropped; \
                                 heuristic for permutation-based hashing: CMS19 covers \
                                 random-oracle hashing, not sponges over a public permutation, \
                                 and the permutations' design level is left out)";

/// `min_r(bits_r / 2, d/3, c/3)` over the round terms' bits (grinding
/// included) and the hash configuration's digest and capacity.
pub fn quantum_bits(round_bits: impl IntoIterator<Item = f64>, hash: &HashTerm) -> f64 {
    round_bits.into_iter().map(|b| b / 2.0).fold(
        (hash.digest_bits / 3.0).min(hash.capacity_bits / 3.0),
        f64::min,
    )
}
