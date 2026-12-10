//! The random generators of prover A (spec §1.5, *RNG hedge*): the
//! `PROOF_RNG_V1` hedge sponge read as a stream ([`ProofRng`]).

use core::convert::Infallible;
use core::fmt;

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Dst, Suite, bytes_to_elems, dst_tag};
use rand::{SeedableRng, TryCryptoRng, TryRng};

/// A generator of spec §1.5: the hedge stream of an input, read through
/// `rand`'s interface so that every field element Plonky3 samples from it
/// is the next stream element.
///
/// - The hedge sponge: capacity `[len, tag(PROOF_RNG_V1)]`, the input over
///   lanes `D..W − 1` in zero-filled blocks of `R − 1`, lane `W − 1` set to
///   `1` before every permutation.
/// - The stream: lanes `D, …, W − 2` after the last absorbing permutation,
///   then, once used up, lane `W − 1` set to `1` and `P` applied to the rest
///   of the state as it is (a squeeze), and lanes `D, …, W − 2` again.
/// - Goldilocks: `next_u64` is `[u]` for the next stream element `u`,
///   `next_u32` its low 32 bits. KoalaBear: `next_u32` is
///   `2 · [u · 2^32 mod p]` (Plonky3 reads `next_u32 >> 1` as a Montgomery
///   form, i.e. `u`), `next_u64` two such words, the first in the low half.
///   `fill_bytes` writes successive words (`next_u64`, resp. `next_u32`) in
///   little-endian order, truncating the last.
/// - [`SeedableRng::from_seed`] with 32 bytes `s` is the hedge stream of
///   `bytes_to_elems(s)`; `from_rng(g)` seeds with 32 bytes of `g`.
///
/// Not `Clone`: a copy would repeat the stream. Its `Debug` shows no state.
/// Output equal to `pq_primitives::proof_rng_stream`.
pub struct ProofRng<S: Suite> {
    state: Vec<S::F>,
    /// The next lane to read, in `D..W − 1`; `W − 1` once used up.
    next: usize,
}

impl<S: Suite> fmt::Debug for ProofRng<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProofRng")
            .field("suite", &S::NAME)
            .finish_non_exhaustive()
    }
}

impl<S: Suite> ProofRng<S> {
    /// Whether the field is Goldilocks (`p > 2^32`); KoalaBear otherwise.
    const WIDE: bool = S::F::ORDER_U64 > u32::MAX as u64;

    /// The hedge stream of `input`.
    pub fn hedge(input: &[S::F]) -> Self {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let len = input.len() as u64;
        assert!(len < S::F::ORDER_U64, "RNG hedge: input length below p");
        let mut state = vec![S::F::ZERO; w];
        state[0] = S::F::from_u64(len);
        state[1..d].copy_from_slice(&dst_tag::<S>(Dst::ProofRngV1));
        if input.is_empty() {
            state[w - 1] = S::F::ONE;
            S::permute(&mut state);
        }
        for block in input.chunks(w - d - 1) {
            state[d..w - 1].fill(S::F::ZERO);
            state[d..d + block.len()].copy_from_slice(block);
            state[w - 1] = S::F::ONE;
            S::permute(&mut state);
        }
        Self { state, next: d }
    }

    /// The root generator of attempt `attempt` of a proof (spec §1.5): the
    /// hedge stream of
    /// `binding ‖ [attempt] ‖ publics ‖ witness ‖ bytes_to_elems(entropy)`.
    pub fn attempt_root(
        binding: &[S::F],
        attempt: u64,
        publics: &[S::F],
        witness: &[S::F],
        entropy: &[u8; 32],
    ) -> Self {
        let entropy = bytes_to_elems::<S::F>(entropy);
        let mut input =
            Vec::with_capacity(binding.len() + 1 + publics.len() + witness.len() + entropy.len());
        input.extend_from_slice(binding);
        input.push(S::F::from_u64(attempt));
        input.extend_from_slice(publics);
        input.extend_from_slice(witness);
        input.extend_from_slice(&entropy);
        Self::hedge(&input)
    }

    /// The next stream element.
    pub fn next_element(&mut self) -> S::F {
        let w = S::WIDTH;
        if self.next == w - 1 {
            self.state[w - 1] = S::F::ONE;
            S::permute(&mut self.state);
            self.next = S::DIGEST_LEN;
        }
        let u = self.state[self.next];
        self.next += 1;
        u
    }

    /// KoalaBear: the word Plonky3 reads as the Montgomery form of the next
    /// stream element `u`, `2 · [u · 2^32 mod p]`.
    fn monty_word(&mut self) -> u32 {
        let p = S::F::ORDER_U64;
        let u = self.next_element().as_canonical_u64();
        // `p < 2^31`: the product is below `2^63`, the word below `2^32`.
        (((u << 32) % p) << 1) as u32
    }
}

impl<S: Suite> TryRng for ProofRng<S> {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(if Self::WIDE {
            self.next_element().as_canonical_u64() as u32
        } else {
            self.monty_word()
        })
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(if Self::WIDE {
            self.next_element().as_canonical_u64()
        } else {
            let lo = self.monty_word();
            u64::from(lo) | (u64::from(self.monty_word()) << 32)
        })
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        if Self::WIDE {
            for chunk in dst.chunks_mut(8) {
                let word = self.try_next_u64()?.to_le_bytes();
                chunk.copy_from_slice(&word[..chunk.len()]);
            }
        } else {
            for chunk in dst.chunks_mut(4) {
                let word = self.try_next_u32()?.to_le_bytes();
                chunk.copy_from_slice(&word[..chunk.len()]);
            }
        }
        Ok(())
    }
}

impl<S: Suite> TryCryptoRng for ProofRng<S> {}

impl<S: Suite> SeedableRng for ProofRng<S> {
    type Seed = [u8; 32];

    /// The hedge stream of `bytes_to_elems(seed)`.
    fn from_seed(seed: [u8; 32]) -> Self {
        Self::hedge(&bytes_to_elems::<S::F>(&seed))
    }
}

/// 32 bytes of operating-system entropy (the `e` of an attempt's root).
pub fn os_entropy() -> Result<[u8; 32], String> {
    let mut e = [0u8; 32];
    rand::rngs::SysRng
        .try_fill_bytes(&mut e)
        .map_err(|err| format!("operating-system entropy: {err}"))?;
    Ok(e)
}
