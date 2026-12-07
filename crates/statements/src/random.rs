//! Uniform sampling for the instance builders.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Digest, Suite};
use rand::{Rng, RngExt};

/// `n` uniform field elements.
pub(crate) fn random_elems<S: Suite>(rng: &mut impl Rng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random_range(0..S::F::ORDER_U64)))
        .collect()
}

/// A uniform digest.
pub(crate) fn random_digest<S: Suite>(rng: &mut impl Rng) -> Digest<S::F> {
    Digest(random_elems::<S>(rng, S::DIGEST_LEN))
}
