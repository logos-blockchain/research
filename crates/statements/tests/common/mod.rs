//! Helpers shared by the integration tests of `pq-statements`.

#![allow(dead_code)] // each test crate uses a subset

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Digest, Suite};
use rand::{Rng, RngExt};

/// `n` uniform field elements.
pub fn random_elems<S: Suite>(rng: &mut impl Rng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random_range(0..S::F::ORDER_U64)))
        .collect()
}

/// A uniform digest.
pub fn random_digest<S: Suite>(rng: &mut impl Rng) -> Digest<S::F> {
    Digest::new::<S>(random_elems::<S>(rng, S::DIGEST_LEN))
}

/// A uniform secret (`SECRET_LEN` elements).
pub fn random_secret<S: Suite>(rng: &mut impl Rng) -> Vec<S::F> {
    random_elems::<S>(rng, S::SECRET_LEN)
}

/// The zero digest.
pub fn zero<S: Suite>() -> Digest<S::F> {
    Digest::new::<S>(vec![S::F::ZERO; S::DIGEST_LEN])
}
