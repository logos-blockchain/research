//! The `kb-rpo` permutation (spec §1.1): Rescue-Prime Optimized over KoalaBear,
//! width 24, with 8 rounds.
//!
//! Same structure, MDS matrix and S-box as Plonky3's `RpoKoalaBear` (the RPO-M31
//! layout of eprint 2024/1635 with the concluding linear step and `α = 3`), but
//! with 8 rounds, the Rescue-Prime formula's count (review D3), and round
//! constants derived from the RPO seed of this instance.

use p3_field::{InjectiveMonomial, PermutationMonomial, PrimeCharacteristicRing};
use p3_koala_bear::{KoalaBear, MdsMatrixKoalaBear};
use p3_symmetric::{CryptographicPermutation, Permutation};
use shake::Shake256;
use shake::digest::{ExtendableOutput, Update, XofReader};

const WIDTH: usize = 24;

/// RPO over KoalaBear, width 24, 8 rounds, concluding linear step.
///
/// Round `r < ROUNDS`: `MDS, + ARK[2r], x^3, MDS, + ARK[2r+1], x^{1/3}`; then
/// `MDS, + ARK[2·ROUNDS]`. `ARK` is the SHAKE-256 output of [`Self::SEED`] read
/// in chunks of 5 bytes (`⌈log2 p / 8⌉ + 1`), each a little-endian integer
/// reduced mod `p`: `(2·ROUNDS + 1)·24` constants.
#[derive(Clone, Debug)]
pub struct KbRpoPermutation {
    mds: MdsMatrixKoalaBear,
    round_constants: Vec<KoalaBear>,
}

impl KbRpoPermutation {
    /// Number of rounds.
    pub const ROUNDS: usize = 8;
    /// Seed of the round constants: the `"RPO(p,m,c,λ)"` form of eprint
    /// 2022/1577 with `p` the KoalaBear prime, `m = 24`, `c = 9`, `λ = 128`.
    pub const SEED: &'static str = "RPO(2130706433,24,9,128)";
    /// SHAKE-256 bytes per round constant, `⌈log2 p / 8⌉ + 1`.
    const BYTES_PER_CONSTANT: usize = 5;

    /// Derives the round constants.
    pub fn new() -> Self {
        Self::with_params(Self::SEED, Self::ROUNDS)
    }

    /// The same construction with another seed and round count (tests).
    fn with_params(seed: &str, rounds: usize) -> Self {
        let n = (2 * rounds + 1) * WIDTH;
        let mut xof = Shake256::default();
        xof.update(seed.as_bytes());
        let mut bytes = vec![0u8; n * Self::BYTES_PER_CONSTANT];
        xof.finalize_xof().read(&mut bytes);
        let round_constants = bytes
            .chunks(Self::BYTES_PER_CONSTANT)
            .map(|c| {
                let v = c
                    .iter()
                    .rev()
                    .fold(0u64, |acc, &b| (acc << 8) | u64::from(b));
                KoalaBear::from_u64(v)
            })
            .collect();
        Self {
            mds: MdsMatrixKoalaBear::default(),
            round_constants,
        }
    }

    /// The number of rounds the held constants define.
    pub fn rounds(&self) -> usize {
        (self.round_constants.len() - WIDTH) / (2 * WIDTH)
    }

    fn linear(&self, state: &mut [KoalaBear; WIDTH], step: usize) {
        self.mds.permute_mut(state);
        let rc = &self.round_constants[step * WIDTH..(step + 1) * WIDTH];
        for (s, c) in state.iter_mut().zip(rc) {
            *s += *c;
        }
    }
}

impl Default for KbRpoPermutation {
    fn default() -> Self {
        Self::new()
    }
}

impl Permutation<[KoalaBear; WIDTH]> for KbRpoPermutation {
    fn permute_mut(&self, state: &mut [KoalaBear; WIDTH]) {
        for round in 0..self.rounds() {
            self.linear(state, 2 * round);
            state
                .iter_mut()
                .for_each(|s| *s = InjectiveMonomial::<3>::injective_exp_n(s));
            self.linear(state, 2 * round + 1);
            state
                .iter_mut()
                .for_each(|s| *s = PermutationMonomial::<3>::injective_exp_root_n(s));
        }
        self.linear(state, 2 * self.rounds());
    }
}

impl CryptographicPermutation<[KoalaBear; WIDTH]> for KbRpoPermutation {}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_koala_bear::KoalaBear;
    #[allow(deprecated)] // p3-rescue
    use p3_rescue::RpoKoalaBear;
    use p3_symmetric::Permutation;

    use super::{KbRpoPermutation, WIDTH};

    /// With Plonky3's seed and 7 rounds the construction is Plonky3's
    /// `RpoKoalaBear`: only the round count and the seed differ in `kb-rpo`.
    #[test]
    #[allow(deprecated)] // p3-rescue
    fn upstream_parameters_give_upstream_permutation() {
        let ours = KbRpoPermutation::with_params("RPO-KB:p=2130706433,m=24,c=8,n=7", 7);
        assert_eq!(ours.rounds(), 7);
        let upstream = RpoKoalaBear::from_standard_constants();
        let mut x: [KoalaBear; WIDTH] = core::array::from_fn(KoalaBear::from_usize);
        for _ in 0..8 {
            let y = upstream.permute(x);
            assert_eq!(ours.permute(x), y);
            x = y;
        }
    }
}
