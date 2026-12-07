//! Test STARK configurations, one per field: Plonky3's uni-stark with FRI over
//! the suite field and the review's extension (review S1: Goldilocks cubic,
//! KoalaBear quintic, never GL² / KB⁴), at the like-for-like baseline of review
//! §4.8: rate `ρ = 1/8`, 38 queries, 16 bits of query grinding.
//!
//! **Preliminary, for tests and measurements only.** The proofs are not
//! zero-knowledge (`TwoAdicFriPcs`, no hiding), the Merkle trees and the
//! Fiat–Shamir transcript hash with Keccak (Plonky3's test configuration), not
//! with the suite permutation as spec §1.5 requires of the real prover, and no
//! security level is claimed: the parameters are sized in plan 2c.

use p3_challenger::{HashChallenger, SerializingChallenger32, SerializingChallenger64};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::Field;
use p3_field::extension::{CubicTrinomialExtensionField, QuinticTrinomialExtensionField};
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::Goldilocks;
use p3_keccak::{Keccak256Hash, KeccakF, VECTOR_LEN};
use p3_koala_bear::KoalaBear;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, PaddingFreeSponge, SerializingHasher};
use p3_uni_stark::StarkConfig;

/// `log2(1/ρ)`: the FRI blowup is 8.
pub const LOG_BLOWUP: usize = 3;
/// FRI queries.
pub const NUM_QUERIES: usize = 38;
/// Grinding bits before the FRI queries are sampled.
pub const QUERY_POW_BITS: usize = 16;

type KeccakSponge = PaddingFreeSponge<KeccakF, 25, 17, 4>;
type KeccakCompress = CompressionFunctionFromHasher<KeccakSponge, 2, 4>;
type ValMmcs<F> = MerkleTreeMmcs<
    [F; VECTOR_LEN],
    [u64; VECTOR_LEN],
    SerializingHasher<KeccakSponge>,
    KeccakCompress,
    2,
    4,
>;
type Pcs<F, EF> =
    TwoAdicFriPcs<F, Radix2DitParallel<F>, ValMmcs<F>, ExtensionMmcs<F, EF, ValMmcs<F>>>;
type Transcript = HashChallenger<u8, Keccak256Hash, 32>;

/// Goldilocks challenge field: the cubic extension.
pub type GlChallenge = CubicTrinomialExtensionField<Goldilocks>;
/// KoalaBear challenge field: the quintic extension.
pub type KbChallenge = QuinticTrinomialExtensionField<KoalaBear>;

/// The Goldilocks test configuration (gl-p2, gl-rpo).
pub type GlConfig = StarkConfig<
    Pcs<Goldilocks, GlChallenge>,
    GlChallenge,
    SerializingChallenger64<Goldilocks, Transcript>,
>;
/// The KoalaBear test configuration (kb-p2, kb-rpo).
pub type KbConfig = StarkConfig<
    Pcs<KoalaBear, KbChallenge>,
    KbChallenge,
    SerializingChallenger32<KoalaBear, Transcript>,
>;

/// FRI over `F` with challenge field `EF` at the baseline parameters.
fn pcs<F: Field, EF>() -> Pcs<F, EF>
where
    Radix2DitParallel<F>: Default,
{
    let sponge = KeccakSponge::new(KeccakF {});
    let val_mmcs = ValMmcs::<F>::new(
        SerializingHasher::new(sponge),
        KeccakCompress::new(sponge),
        0,
    );
    let fri = FriParameters {
        log_blowup: LOG_BLOWUP,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: NUM_QUERIES,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: QUERY_POW_BITS,
        mmcs: ExtensionMmcs::new(val_mmcs.clone()),
    };
    Pcs::new(Radix2DitParallel::default(), val_mmcs, fri)
}

/// The Goldilocks test configuration: non-ZK, GL³ challenges, `ρ = 1/8`,
/// 38 queries, query grinding 16 bits. Preliminary (module documentation).
pub fn test_config_gl() -> GlConfig {
    GlConfig::new(
        pcs(),
        SerializingChallenger64::from_hasher(vec![], Keccak256Hash {}),
    )
}

/// The KoalaBear test configuration: non-ZK, KB⁵ challenges, `ρ = 1/8`,
/// 38 queries, query grinding 16 bits. Preliminary (module documentation).
pub fn test_config_kb() -> KbConfig {
    KbConfig::new(
        pcs(),
        SerializingChallenger32::from_hasher(vec![], Keccak256Hash {}),
    )
}
