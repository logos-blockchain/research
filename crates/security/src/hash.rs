//! The hash term: the proof-hash configuration's contribution to soundness,
//! derived from the configuration (security review §4.5, S3), never taken as
//! an input.
//!
//! **Convention.** A generic collision bound over a set of size `N` (the
//! `p^D` digests, the `p^c` capacities) is the exact birthday bound
//! `Pr ≤ q(q − 1)/(2N) < q²/(2N)`, so it counts `(log2 N + 1)/2` bits: the
//! work at which the bound reaches 1 (the generic attack needs about
//! `√(πN/2)` queries). This is the tighter standard bound, not a rounding:
//! the Goldilocks 4-element digest gives 128.5 bits although `log2 p^4` is
//! `256 − 1.3·10^-9`.
//!
//! The terms, in bits:
//! - digest collision: `(D·log2 p + 1)/2`;
//! - the Merkle-leaf sponge and the transcript duplex, indifferentiability up
//!   to `q²/p^c`: `(c·log2 p + 1)/2` each;
//! - the 2-to-1 compression: with `k = W − 2D > 0` fixed input lanes (spec
//!   §1.5: lane `2D` is 1, the rest 0), an inverse query lands on them with
//!   probability `≤ 1/p^k`, so `k·log2 p` per query; with `W = 2D` (Plonky3's
//!   `TruncatedPermutation` examples) nothing is fixed and binding rests on a
//!   meet-in-the-middle between forward hashes and inverse chains, at the
//!   digest's birthday bound (security review S3);
//! - the IV hit of spec §1.5: a permutation output hitting one of at most
//!   `16p + 1 ≤ 17p` starting capacities, `≤ 17/p^{D−1}` per query.
//!
//! The reported term is their minimum, capped at the permutations' design
//! level of 128 bits (spec §1.1, §1.2: the KoalaBear generic 139.95 is
//! reported as 128).

use pq_primitives::Suite;
use pq_prover::{ProofChallenger, ProofLeafHasher};

use crate::{BaseField, Error};

/// The security level the suites' permutations are designed for: algebraic
/// attacks are excluded up to `2^128`, whatever the generic bound.
pub const PERMUTATION_DESIGN_BITS: f64 = 128.0;

/// A proof-hash configuration: what of the Merkle leaf sponge, the 2-to-1
/// compression and the Fiat–Shamir duplex the hash term depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HashConfig {
    /// The field the permutation acts on.
    pub field: BaseField,
    /// Permutation width `W`, in elements.
    pub width: usize,
    /// Digest length `D`, in elements.
    pub digest: usize,
    /// Capacity of the Merkle-leaf sponge, in elements.
    pub sponge_capacity: usize,
    /// Capacity of the Fiat–Shamir duplex, in elements.
    pub duplex_capacity: usize,
    /// Input lanes of the 2-to-1 compression fixed to constants (beyond the
    /// two digests).
    pub compression_fixed_lanes: usize,
}

/// The hash term of a configuration ([`HashConfig::hash_term`]).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HashTerm {
    /// The minimum of the generic terms, uncapped.
    pub generic_bits: f64,
    /// The term every regime is capped at: `min(generic, 128)`.
    pub bits: f64,
    /// Which generic term binds.
    pub binding: &'static str,
    /// The digest in bits, `D·log2 p` (the quantum estimate's `d`).
    pub digest_bits: f64,
    /// The smaller capacity in bits, `c·log2 p` (the quantum estimate's `c`).
    pub capacity_bits: f64,
}

impl HashConfig {
    /// The proof hash of suite `S` as prover A runs it (spec §1.5, review
    /// S3): [`Self::of_config`] at the suite's width and digest (prover A's
    /// two shapes, 12 / 4 on Goldilocks and 24 / 9 on KoalaBear).
    ///
    /// # Panics
    ///
    /// For a suite of another width and digest.
    pub fn of_suite<S: Suite>() -> Self {
        match (S::WIDTH, S::DIGEST_LEN) {
            (12, 4) => Self::of_config::<S, 12, 4>(),
            (24, 9) => Self::of_config::<S, 24, 9>(),
            (w, d) => panic!("no proof hash of prover A at width {w}, digest {d}"),
        }
    }

    /// The proof hash of prover A's configuration `W`, `D` of suite `S`,
    /// its sizes read from the prover's own types: the leaf sponge's and the
    /// transcript's capacities (`ProofLeafHasher::CAPACITY`,
    /// `ProofChallenger::CAPACITY`), digest `D`, compression input
    /// `l ‖ r ‖ 1 ‖ 0^{W−2D−1}` (`W − 2D` fixed lanes; none if `2D > W`,
    /// which [`Self::hash_term`] then refuses).
    ///
    /// # Panics
    ///
    /// If `W`, `D` are not the suite's width and digest.
    pub fn of_config<S: Suite, const W: usize, const D: usize>() -> Self {
        use p3_field::PrimeField64;
        assert!(
            W == S::WIDTH && D == S::DIGEST_LEN,
            "{}: width {W} / digest {D} are not the suite's",
            S::NAME
        );
        let field = BaseField::from_order(<S::F as PrimeField64>::ORDER_U64)
            .expect("every suite is over Goldilocks or KoalaBear");
        Self {
            field,
            width: W,
            digest: ProofLeafHasher::<S, W, D>::DIGEST,
            sponge_capacity: ProofLeafHasher::<S, W, D>::CAPACITY,
            duplex_capacity: ProofChallenger::<S, W, D>::CAPACITY,
            compression_fixed_lanes: W.saturating_sub(2 * D),
        }
    }

    /// Plonky3's KoalaBear example and test configuration (security review
    /// §4.5, S3): width 16, an 8-element digest, capacity 8,
    /// `TruncatedPermutation` with `W = 2D`. Never benchmarked; it fails 128.
    pub const fn plonky3_koalabear_example() -> Self {
        Self {
            field: BaseField::KoalaBear,
            width: 16,
            digest: 8,
            sponge_capacity: 8,
            duplex_capacity: 8,
            compression_fixed_lanes: 0,
        }
    }

    /// The hash term, or [`Error::NoHashTerm`] when the configuration has
    /// none: an empty digest or capacity, a sponge without rate, or a
    /// compression whose two digests do not fit the width.
    pub fn hash_term(&self) -> Result<HashTerm, Error> {
        if self.digest == 0 {
            return Err(Error::NoHashTerm("a digest of no element"));
        }
        if self.sponge_capacity == 0 || self.duplex_capacity == 0 {
            return Err(Error::NoHashTerm("a sponge without capacity"));
        }
        if self.sponge_capacity >= self.width || self.duplex_capacity >= self.width {
            return Err(Error::NoHashTerm("a sponge without rate"));
        }
        if 2 * self.digest + self.compression_fixed_lanes > self.width {
            return Err(Error::NoHashTerm(
                "the compression's input does not fit the width",
            ));
        }
        let lp = self.field.log2_order();
        let birthday = |elems: usize| (elems as f64 * lp + 1.0) / 2.0;
        let digest = birthday(self.digest);
        let compression = if self.compression_fixed_lanes > 0 {
            (
                "compression-fixed-lanes",
                self.compression_fixed_lanes as f64 * lp,
            )
        } else {
            ("compression-meet-in-the-middle", digest)
        };
        let terms = [
            ("digest-collision", digest),
            ("sponge-capacity", birthday(self.sponge_capacity)),
            ("duplex-capacity", birthday(self.duplex_capacity)),
            compression,
            ("iv-hit", (self.digest - 1) as f64 * lp - 17f64.log2()),
        ];
        let (binding, generic_bits) = terms
            .into_iter()
            .min_by(|a, b| a.1.total_cmp(&b.1))
            .expect("five terms");
        Ok(HashTerm {
            generic_bits,
            bits: generic_bits.min(PERMUTATION_DESIGN_BITS),
            binding,
            digest_bits: self.digest as f64 * lp,
            capacity_bits: self.sponge_capacity.min(self.duplex_capacity) as f64 * lp,
        })
    }
}

#[cfg(test)]
mod tests {
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};

    use super::*;

    /// Prover A's proof hash per suite: both capacities `D` (from the
    /// prover's types), `W − 2D` fixed compression lanes.
    #[test]
    fn of_suite_reads_the_prover() {
        for (h, w, d) in [
            (HashConfig::of_suite::<GlP2>(), 12, 4),
            (HashConfig::of_suite::<GlRpo>(), 12, 4),
            (HashConfig::of_suite::<KbP2>(), 24, 9),
            (HashConfig::of_suite::<KbRpo>(), 24, 9),
        ] {
            assert_eq!(
                (h.width, h.digest, h.sponge_capacity, h.duplex_capacity),
                (w, d, d, d)
            );
            assert_eq!(h.compression_fixed_lanes, w - 2 * d);
        }
    }

    /// A shape whose two digests do not fit the width has no hash term
    /// (fails closed), never a wrapped lane count.
    #[test]
    fn digests_wider_than_the_width_fail_closed() {
        let h = HashConfig {
            width: 16,
            digest: 9,
            compression_fixed_lanes: 16usize.saturating_sub(18),
            ..HashConfig::of_suite::<KbP2>()
        };
        assert!(matches!(h.hash_term(), Err(Error::NoHashTerm(_))));
    }

    #[test]
    #[should_panic(expected = "not the suite's")]
    fn of_config_checks_the_suite() {
        HashConfig::of_config::<GlP2, 24, 9>();
    }
}
