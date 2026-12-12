//! Tagged sponge, DST tags and Jive_2 compression (spec §1.2–§1.4).
//!
//! State layout: `state[0..DIGEST_LEN]` is the capacity, `state[DIGEST_LEN..WIDTH]`
//! the rate.

use p3_field::{PrimeCharacteristicRing, PrimeField64};

use crate::encode::bytes_to_elems;
use crate::suite::{Digest, Dst, Suite};

/// Sponge hash: capacity `[len, tag(dst)]`, input absorbed in rate-sized
/// zero-filled blocks with a permutation after each (one for the empty input),
/// digest = the first `DIGEST_LEN` rate elements.
pub(crate) fn hash<S: Suite>(dst: Dst, input: &[S::F]) -> Digest<S::F> {
    let d = S::DIGEST_LEN;
    let len = input.len() as u64;
    assert!(len < S::F::ORDER_U64, "hash: input length must be below p");
    let mut state = vec![S::F::ZERO; S::WIDTH];
    state[0] = S::F::from_u64(len);
    state[1..d].copy_from_slice(tag::<S>(dst));
    #[cfg(feature = "trace")]
    let before = crate::trace::permutations();
    absorb::<S>(&mut state, input);
    #[cfg(feature = "trace")]
    crate::trace::record(crate::trace::Call::Hash {
        dst,
        len: input.len(),
        permutations: crate::trace::permutations() - before,
    });
    Digest(state[d..2 * d].to_vec())
}

/// Jive_2 (Bouvier et al., CRYPTO 2023) on the state `l || r || 0…`:
/// output `i` is `(x + P(x))[i] + (x + P(x))[DIGEST_LEN + i]`.
pub(crate) fn jive2<S: Suite>(l: &Digest<S::F>, r: &Digest<S::F>) -> Digest<S::F> {
    let d = S::DIGEST_LEN;
    assert!(
        l.0.len() == d && r.0.len() == d,
        "compress: digests must have DIGEST_LEN elements"
    );
    let mut x = vec![S::F::ZERO; S::WIDTH];
    x[..d].copy_from_slice(&l.0);
    x[d..2 * d].copy_from_slice(&r.0);
    let mut y = x.clone();
    #[cfg(feature = "trace")]
    let before = crate::trace::permutations();
    S::permute(&mut y);
    #[cfg(feature = "trace")]
    crate::trace::record(crate::trace::Call::Compress {
        permutations: crate::trace::permutations() - before,
    });
    Digest((0..d).map(|i| x[i] + y[i] + x[d + i] + y[d + i]).collect())
}

/// The `DIGEST_LEN − 1` tag elements of `dst` placed in the sponge capacity.
pub fn dst_tag<S: Suite>(dst: Dst) -> Vec<S::F> {
    tag::<S>(dst).to_vec()
}

/// Absorbs `input` into `state` (rate part), permuting after each block.
fn absorb<S: Suite>(state: &mut [S::F], input: &[S::F]) {
    let d = S::DIGEST_LEN;
    if input.is_empty() {
        S::permute(state);
        return;
    }
    for block in input.chunks(S::WIDTH - d) {
        for (s, x) in state[d..].iter_mut().zip(block) {
            *s += *x;
        }
        S::permute(state);
    }
}

/// Tag derivation: the ASCII name encoded as field elements, absorbed with an
/// all-zero capacity; the first `DIGEST_LEN − 1` rate elements.
fn derive_tag<S: Suite>(dst: Dst) -> Vec<S::F> {
    let d = S::DIGEST_LEN;
    let mut state = vec![S::F::ZERO; S::WIDTH];
    absorb::<S>(&mut state, &bytes_to_elems::<S::F>(dst.ascii()));
    state[d..2 * d - 1].to_vec()
}

/// The tag table of a suite: entry `i` is the tag of `Dst::ALL[i]`.
pub type TagTable<F> = [Vec<F>; Dst::ALL.len()];

/// All tags of suite `S`, computed in order.
pub(crate) fn derive_tags<S: Suite>() -> TagTable<S::F> {
    Dst::ALL.map(derive_tag::<S>)
}

fn tag<S: Suite>(dst: Dst) -> &'static [S::F] {
    &S::dst_tags()[dst as usize]
}
