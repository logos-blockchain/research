//! The `kb-rpo` permutation (spec §1.1): Rescue-Prime Optimized over KoalaBear,
//! width 24, with 8 rounds.
//!
//! Same structure, MDS matrix and S-box as Plonky3's `RpoKoalaBear` (the RPO-M31
//! layout of eprint 2024/1635 with the concluding linear step and `α = 3`), but
//! with 8 rounds, the Rescue-Prime formula's count (review D3), and round
//! constants derived from the RPO seed of this instance.
//!
//! Also the round constants of `gl-rpo` ([`gl_rpo_round_constants`]), which
//! Plonky3's `RpoGoldilocks` keeps private, derived the same way.

use p3_field::{InjectiveMonomial, PermutationMonomial, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::{KoalaBear, MdsMatrixKoalaBear};
// p3-rescue is deprecated upstream, see `suite.rs`.
#[allow(deprecated)]
use p3_rescue::{
    RPO_GOLDILOCKS_CAPACITY, RPO_GOLDILOCKS_NUM_ROUNDS, RPO_GOLDILOCKS_SECURITY_LEVEL,
    RPO_GOLDILOCKS_WIDTH,
};
use p3_symmetric::{CryptographicPermutation, Permutation};
use shake::Shake256;
use shake::digest::{ExtendableOutput, Update, XofReader};

/// RPO round constants: the SHAKE-256 output of `seed` read in chunks of
/// `⌈log2 p / 8⌉ + 1` bytes, each a little-endian integer reduced mod `p`
/// (eprint 2022/1577 §2.2); `count` of them.
fn shake_constants<F: PrimeField64>(seed: &str, count: usize) -> Vec<F> {
    let p = F::ORDER_U64;
    let bytes_per_constant = (64 - p.leading_zeros() as usize).div_ceil(8) + 1;
    // A chunk is read into a u128: at most 16 bytes. `p < 2^64` gives at most
    // 8 + 1 = 9.
    debug_assert!(bytes_per_constant <= 16, "a constant must fit in a u128");
    let mut xof = Shake256::default();
    xof.update(seed.as_bytes());
    let mut bytes = vec![0u8; count * bytes_per_constant];
    xof.finalize_xof().read(&mut bytes);
    bytes
        .chunks(bytes_per_constant)
        .map(|c| {
            let v = c
                .iter()
                .rev()
                .fold(0u128, |acc, &b| (acc << 8) | u128::from(b));
            let reduced = u64::try_from(v % u128::from(p)).expect("reduced below p < 2^64");
            F::from_u64(reduced)
        })
        .collect()
}

/// The round constants of `gl-rpo`: those of Plonky3's
/// `RpoGoldilocks::from_standard_constants` (private there), derived the same
/// way: seed `"RPO(p,12,4,128)"`, 9 bytes per constant, `2·7·12` constants
/// (7 rounds, no concluding step). Round `r` adds `[2r·12, (2r+1)·12)` after its
/// first MDS and `[(2r+1)·12, (2r+2)·12)` after its second.
#[allow(deprecated)] // p3-rescue
pub fn gl_rpo_round_constants() -> Vec<Goldilocks> {
    let seed = format!(
        "RPO({},{},{},{})",
        Goldilocks::ORDER_U64,
        RPO_GOLDILOCKS_WIDTH,
        RPO_GOLDILOCKS_CAPACITY,
        RPO_GOLDILOCKS_SECURITY_LEVEL,
    );
    shake_constants(&seed, 2 * RPO_GOLDILOCKS_NUM_ROUNDS * RPO_GOLDILOCKS_WIDTH)
}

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

    /// Derives the round constants.
    pub fn new() -> Self {
        Self::with_params(Self::SEED, Self::ROUNDS)
    }

    /// The same construction with another seed and round count (tests).
    fn with_params(seed: &str, rounds: usize) -> Self {
        Self {
            mds: MdsMatrixKoalaBear::default(),
            round_constants: shake_constants(seed, (2 * rounds + 1) * WIDTH),
        }
    }

    /// The round constants `ARK`, `(2·ROUNDS + 1)·24` of them, in the order the
    /// permutation adds them (read-only; the AIR reads them from here).
    pub fn round_constants(&self) -> &[KoalaBear] {
        &self.round_constants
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

    use super::{KbRpoPermutation, WIDTH, gl_rpo_round_constants};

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

    /// `gl_rpo_round_constants` are those of Plonky3's `RpoGoldilocks`: the
    /// round they describe, with its MDS and S-box, is `RpoGoldilocks`.
    #[test]
    #[allow(deprecated)] // p3-rescue
    fn gl_rpo_round_constants_give_upstream_permutation() {
        use p3_field::{InjectiveMonomial, PermutationMonomial};
        use p3_goldilocks::Goldilocks;
        use p3_rescue::{MdsMatrixRpoGoldilocks, RpoGoldilocks};

        let rc = gl_rpo_round_constants();
        assert_eq!(rc.len(), 2 * 7 * 12);
        let upstream = RpoGoldilocks::from_standard_constants();
        let linear = |s: &mut [Goldilocks; 12], step: usize| {
            MdsMatrixRpoGoldilocks.permute_mut(s);
            for (x, c) in s.iter_mut().zip(&rc[step * 12..(step + 1) * 12]) {
                *x += *c;
            }
        };
        let mut x: [Goldilocks; 12] = core::array::from_fn(Goldilocks::from_usize);
        for _ in 0..4 {
            let mut ours = x;
            for round in 0..7 {
                linear(&mut ours, 2 * round);
                ours.iter_mut()
                    .for_each(|s| *s = InjectiveMonomial::<7>::injective_exp_n(s));
                linear(&mut ours, 2 * round + 1);
                ours.iter_mut()
                    .for_each(|s| *s = PermutationMonomial::<7>::injective_exp_root_n(s));
            }
            let y = upstream.permute(x);
            assert_eq!(ours, y);
            x = y;
        }
    }
}
