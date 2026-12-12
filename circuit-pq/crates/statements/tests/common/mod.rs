//! Helpers shared by the integration tests of `pq-statements`.

#![allow(dead_code, unused_imports)] // each test crate uses a subset

use p3_field::PrimeCharacteristicRing;
use pq_primitives::{Digest, Suite};
pub use pq_statements::random::{random_digest, random_elems};
use rand::Rng;

/// A uniform secret (`SECRET_LEN` elements).
pub fn random_secret<S: Suite>(rng: &mut impl Rng) -> Vec<S::F> {
    random_elems::<S>(rng, S::SECRET_LEN)
}

/// The zero digest.
pub fn zero<S: Suite>() -> Digest<S::F> {
    Digest::new::<S>(vec![S::F::ZERO; S::DIGEST_LEN])
}
