//! Prover B's zero-knowledge machinery (spec §12.6), after Haböck–Al Kindi,
//! ePrint 2024/1037 (HAK): the leakage budget and the configuration rules
//! that fail closed ([`Masks`], [`salt_rule`], [`max_pow_bits`]), the masks
//! ([`masks`]), the randomizer polynomial ([`randomizer`]), the attempt's
//! generators ([`rng`]) and the restart rule ([`retry`]).
//!
//! **The budget** (spec §12.6). With `n_D` the IOPP's revealed functionals
//! (the input points its queries open) and `k` the extension degree:
//!
//! - every trace column (main and LogUp, base coordinates) is masked by
//!   `Z_H·r`, `deg r < 2·(k + n_D)` (HAK §4.1 eq. (10), `e = k`, `n_F = 1`):
//!   the Galois closure of `ζ` and `ζ·g`, and every input point `x` with its
//!   translate `x·g` (the quotient chunks opened at `x` read the trace at
//!   `x·g`: the factor 2 is load-bearing);
//! - every quotient chunk by `t_i ∈ EF[X]`, `deg t_i < 1 + n_D` (HAK eq. (9));
//! - the randomizer covers the DEEP polynomial and the whole IOPP transcript
//!   about it (HAK Lemma 2), so no budget.
//!
//! A configuration is refused unless `2·(k + n_D) ≤ |H|` (HAK: `h ≤ |H|`).

pub mod masks;
pub mod randomizer;
pub mod retry;
pub mod rng;

use p3_field::PrimeField64;

use crate::ConfigError;

/// The statistical target of D4, in bits.
pub const TARGET_BITS: usize = 128;

/// The least number `λ_g = ⌊(p − 1)/2^g⌋ + 1` of valid proof-of-work
/// outcomes admitted (`e^{−λ_g} ≤ 2^{−128}` needs `λ_g ≥ 128·ln 2`): an
/// honest grind then finds a witness except with probability below
/// `2^{−128}`.
pub const MIN_WITNESSES: u64 = 89;

/// `SALT_ELEMS` of the field `F` (D4): 3 on Goldilocks (`p > 2^32`), 5 on
/// KoalaBear.
pub fn salt_elems<F: PrimeField64>() -> usize {
    if F::ORDER_U64 > u64::from(u32::MAX) {
        3
    } else {
        5
    }
}

/// The largest proof-of-work bits `g` of `F` with `⌊(p − 1)/2^g⌋ + 1 ≥ 89`
/// ([`MIN_WITNESSES`]): 24 on KoalaBear, 57 on Goldilocks (spec §12.6).
pub fn max_pow_bits<F: PrimeField64>() -> usize {
    let witnesses = |g: usize| ((F::ORDER_U64 - 1) >> g) + 1;
    let mut g = 0;
    while g < 63 && witnesses(g + 1) >= MIN_WITNESSES {
        g += 1;
    }
    g
}

/// The salt bits `s = ⌊SALT_ELEMS · log2 p⌋` of `salt_elems` elements.
pub fn salt_bits<F: PrimeField64>(salt_elems: usize) -> usize {
    (salt_elems as f64 * (F::ORDER_U64 as f64).log2()).floor() as usize
}

/// D4's salt rule: `s ≥ 128 + log2 leaves`, i.e. `leaves ≤ 2^{s − 128}`
/// (exact, in integers), `leaves` every salted leaf of one proof.
///
/// # Errors
///
/// [`ConfigError::Salt`] when the rule fails.
pub fn salt_rule<F: PrimeField64>(salt_elems: usize, leaves: u64) -> Result<(), ConfigError> {
    let salt_bits = salt_bits::<F>(salt_elems);
    let ok = match salt_bits.checked_sub(TARGET_BITS) {
        None => false,
        Some(e) if e >= 64 => true,
        Some(e) => leaves <= 1u64 << e,
    };
    if ok {
        Ok(())
    } else {
        Err(ConfigError::Salt { salt_bits, leaves })
    }
}

/// The mask degrees of spec §12.6: `trace` (`h_w`, the coefficients of a
/// trace column's `r`) and `quotient` (`h_q`, of a chunk mask `t_i`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Masks {
    /// `h_w = 2·(k + n_D)`.
    pub trace: usize,
    /// `h_q = 1 + n_D`.
    pub quotient: usize,
}

impl Masks {
    /// The masks for an extension of degree `k` and an IOPP revealing
    /// `revealed` input points (`n_D`); `None` when a degree overflows
    /// `usize` (no trace has that many rows, so the budget fails).
    pub fn new(k: usize, revealed: usize) -> Option<Self> {
        Some(Self {
            trace: k.checked_add(revealed)?.checked_mul(2)?,
            quotient: revealed.checked_add(1)?,
        })
    }

    /// The budget (spec §12.6): both masks fit a trace of `height` rows.
    ///
    /// # Errors
    ///
    /// [`ConfigError::LeakageBudget`] naming the polynomial whose mask does
    /// not fit.
    pub fn check(&self, height: usize) -> Result<(), ConfigError> {
        for (polynomial, needed) in [("trace", self.trace), ("quotient", self.quotient)] {
            if needed > height {
                return Err(ConfigError::LeakageBudget {
                    polynomial,
                    needed,
                    available: height,
                });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use p3_goldilocks::Goldilocks;
    use p3_koala_bear::KoalaBear;

    use super::*;

    #[test]
    fn pow_caps() {
        assert_eq!(max_pow_bits::<KoalaBear>(), 24);
        assert_eq!(max_pow_bits::<Goldilocks>(), 57);
    }

    #[test]
    fn salts() {
        assert_eq!(salt_elems::<Goldilocks>(), 3);
        assert_eq!(salt_elems::<KoalaBear>(), 5);
        assert_eq!(salt_bits::<KoalaBear>(5), 154);
        assert_eq!(salt_bits::<KoalaBear>(4), 123);
        assert!(salt_bits::<Goldilocks>(3) >= 191);
        assert!(salt_rule::<KoalaBear>(5, 1 << 26).is_ok());
        assert!(salt_rule::<KoalaBear>(5, (1 << 26) + 1).is_err());
        assert!(salt_rule::<Goldilocks>(3, 1 << 62).is_ok());
    }

    #[test]
    fn budget() {
        let m = Masks::new(5, 40).expect("no overflow");
        assert_eq!((m.trace, m.quotient), (90, 41));
        assert!(m.check(90).is_ok());
        assert_eq!(
            m.check(89),
            Err(ConfigError::LeakageBudget {
                polynomial: "trace",
                needed: 90,
                available: 89
            })
        );
    }

    #[test]
    fn budget_overflow() {
        // `2·(k + n_D)` past `usize::MAX`, as from a saturated `num_queries·a`.
        assert_eq!(Masks::new(5, usize::MAX), None);
        assert_eq!(Masks::new(5, usize::MAX / 2), None);
        assert_eq!(
            Masks::new(0, usize::MAX / 2).map(|m| m.trace),
            Some(usize::MAX - 1)
        );
    }
}
