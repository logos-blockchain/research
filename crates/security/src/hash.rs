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
//!   `16p` starting capacities, `≤ 16/p^{D−1}` per query.
//!
//! The reported term is their minimum, capped at the permutations' design
//! level of 128 bits (spec §1.1, §1.2: the KoalaBear generic 139.95 is
//! reported as 128).

use pq_primitives::Suite;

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
    /// S3): width `S::WIDTH`, digest `S::DIGEST_LEN`, both capacities `D`,
    /// compression input `l ‖ r ‖ 1 ‖ 0^{W−2D−1}` (`W − 2D` fixed lanes).
    /// Prover A's configuration checks these sizes against the suite when it
    /// is built.
    pub fn of_suite<S: Suite>() -> Self {
        use p3_field::PrimeField64;
        let field = BaseField::from_order(<S::F as PrimeField64>::ORDER_U64)
            .expect("every suite is over Goldilocks or KoalaBear");
        Self {
            field,
            width: S::WIDTH,
            digest: S::DIGEST_LEN,
            sponge_capacity: S::DIGEST_LEN,
            duplex_capacity: S::DIGEST_LEN,
            compression_fixed_lanes: S::WIDTH - 2 * S::DIGEST_LEN,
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
            ("iv-hit", (self.digest - 1) as f64 * lp - 4.0),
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
