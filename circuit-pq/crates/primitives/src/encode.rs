//! Encodings (spec §2): 64-bit integers as limbs, bytes as field elements, the
//! digest order and the ticket integer of the lottery.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigUint;
use p3_field::PrimeField64;

use crate::suite::{Digest, Suite};

/// A decoding error.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EncodeError {
    /// A limb is not below `2^bits` (see [`limb_layout`]).
    LimbOutOfRange,
    /// The number of limbs differs from the field's limb count.
    WrongLimbCount,
}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::LimbOutOfRange => "limb out of range",
            Self::WrongLimbCount => "wrong number of limbs",
        })
    }
}

impl std::error::Error for EncodeError {}

/// Limb layout of a 64-bit integer in `F`: `(count, bits)`, `count · bits = 64`.
///
/// `p > 2^63` (Goldilocks): 2 limbs of 32 bits. Otherwise (KoalaBear,
/// `p < 2^31`, where a 32-bit limb would wrap): 4 limbs of 16 bits.
pub fn limb_layout<F: PrimeField64>() -> (usize, u32) {
    if F::ORDER_U64 > 1 << 63 {
        (2, 32)
    } else {
        assert!(F::ORDER_U64 > 1 << 16, "limb_layout: field too small");
        (4, 16)
    }
}

/// A 64-bit integer as little-endian limbs of [`limb_layout`], each below
/// `2^bits`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Limbs<F>(pub Vec<F>);

impl<F: PrimeField64> Limbs<F> {
    /// Encodes `v`.
    pub fn from_u64(v: u64) -> Self {
        let (count, bits) = limb_layout::<F>();
        let mask = (1u64 << bits) - 1;
        Self(
            (0..count as u32)
                .map(|i| F::from_u64((v >> (i * bits)) & mask))
                .collect(),
        )
    }

    /// Checks `e` against the layout: exactly `count` limbs, each below `2^bits`
    /// as a canonical integer. Nothing is reduced.
    pub fn from_elems(e: &[F]) -> Result<Self, EncodeError> {
        let (count, bits) = limb_layout::<F>();
        if e.len() != count {
            return Err(EncodeError::WrongLimbCount);
        }
        if e.iter().any(|x| x.as_canonical_u64() >> bits != 0) {
            return Err(EncodeError::LimbOutOfRange);
        }
        Ok(Self(e.to_vec()))
    }

    /// Decodes. Panics unless the limbs satisfy [`Limbs::from_elems`] (the
    /// field is public, so they may not).
    pub fn to_u64(&self) -> u64 {
        let (_, bits) = limb_layout::<F>();
        Self::from_elems(&self.0).expect("to_u64: invalid limbs");
        self.0
            .iter()
            .rev()
            .fold(0, |acc, x| (acc << bits) | x.as_canonical_u64())
    }
}

/// Bytes to field elements: little-endian chunks of 7 bytes if `p > 2^56`, else
/// 3 bytes; the last chunk may be short. A chunk is below `p`, never reduced.
///
/// Not injective across lengths: `"A"` and `"A\0"` give the same elements. Every
/// caller fixes the length (the DST names, `msg`, `k_part_*`) or encodes it, the
/// Fiat–Shamir transcript included (spec §2.2, §2.6 O6).
pub fn bytes_to_elems<F: PrimeField64>(b: &[u8]) -> Vec<F> {
    let per_elem = if F::ORDER_U64 > 1 << 56 {
        7
    } else {
        assert!(F::ORDER_U64 > 1 << 24, "bytes_to_elems: field too small");
        3
    };
    b.chunks(per_elem)
        .map(|c| F::from_u64(c.iter().rev().fold(0, |acc, &x| (acc << 8) | u64::from(x))))
        .collect()
}

/// Digest order: `a < b` comparing element by element from index 0, each as its
/// canonical integer in `[0, p)`; the first differing element decides. Panics
/// if the lengths differ.
pub fn digest_lt<F: PrimeField64>(a: &Digest<F>, b: &Digest<F>) -> bool {
    assert_eq!(
        a.0.len(),
        b.0.len(),
        "digest_lt: digests must have the same length"
    );
    let a = a.0.iter().map(F::as_canonical_u64);
    let b = b.0.iter().map(F::as_canonical_u64);
    a.cmp(b) == Ordering::Less
}

/// Ticket integer of a digest: `Σ_{i < TICKET_LIMBS} e_i · p^i`, in
/// `[0, VRF_order)`. Panics unless `d` has `DIGEST_LEN` elements.
pub fn ticket_int<S: Suite>(d: &Digest<S::F>) -> BigUint {
    assert_eq!(
        d.0.len(),
        S::DIGEST_LEN,
        "ticket_int: digest must have DIGEST_LEN elements"
    );
    let p = BigUint::from(S::F::ORDER_U64);
    d.0[..S::TICKET_LIMBS]
        .iter()
        .rev()
        .fold(BigUint::ZERO, |acc, e| acc * &p + e.as_canonical_u64())
}

/// `VRF_order = p^TICKET_LIMBS`.
pub fn vrf_order<S: Suite>() -> BigUint {
    let k = u32::try_from(S::TICKET_LIMBS).expect("TICKET_LIMBS fits in u32");
    BigUint::from(S::F::ORDER_U64).pow(k)
}
