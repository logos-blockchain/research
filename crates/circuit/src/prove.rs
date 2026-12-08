//! Proving and verifying a circuit with Plonky3's batch STARK, as a **single
//! instance** (one AIR, one LogUp terminal that must be zero: review Z2),
//! and the configurations.
//!
//! The verifier key — the preprocessed commitment, the degree, the AIR and
//! its packed lookups — is derived from the circuit alone (its AIR and
//! height) by prover and verifier alike, never from a proof or a witness
//! (handover 6). **Not under the ZK smoke configuration**: Plonky3's hiding
//! Merkle tree (`MerkleTreeHidingMmcs::commit`) salts every committed matrix
//! at random, the preprocessed one included, so a key derived afresh does
//! not match the prover's; the key must be computed once and shared
//! ([`Circuit::setup`], [`Circuit::verify_with`], or [`Prepared`], which
//! also saves the circuit build and the commitment on every proof). Plan 2c must commit the
//! preprocessed trace without salts (it holds no secret) before handover 6
//! holds in zero knowledge.
//!
//! # Configurations
//!
//! - [`suite_config`]: the suite's own permutation as the proof hash
//!   (`pq_air::config::ProofHashSuite`), non-ZK.
//! - [`test_config`] (feature `test-config`): the Keccak test configuration
//!   of `pq_air::config`, non-ZK; tests only (handover 8).
//! - [`zk_smoke_config`] (feature `test-config`): Plonky3's hiding FRI PCS
//!   over hiding Merkle trees of the suite permutation, with **fixed** RNG
//!   seeds: it exercises preprocessed columns, the buses and the hiding PCS
//!   together, and hides nothing (tests only; plan 2c sizes the real one).
//!
//! All three use the baseline FRI parameters of `pq_air::config` (`ρ = 1/8`,
//! 38 queries, 16 bits of query grinding). Preliminary: no security level is
//! claimed.

use core::fmt::Debug;

use p3_air::symbolic::SymbolicExpressionExt;
use p3_batch_stark::{
    BatchProof, Challenge, CommonData, Domain, PcsError, ProverData, StarkGenericConfig,
    StarkInstance, Val, prove_batch, verify_batch,
};
use p3_challenger::GrindingChallenger;
use p3_commit::Pcs;
use p3_field::{Algebra, BasedVectorSpace};
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::PcsProverError;
use pq_air::AirSuite;
use pq_air::config::ProofHashSuite;

use crate::Circuit;
use crate::air::StatementAir;
use crate::trace::{CheckError, Trace, WitnessError};

/// A proof of a circuit: Plonky3's batch proof of one instance.
pub type Proof<SC> = BatchProof<SC>;

/// Why no proof was produced.
#[derive(Debug)]
pub enum ProveError {
    /// The public or witness vector does not fit the circuit.
    Witness(WitnessError),
    /// The trace does not satisfy the circuit.
    Unsatisfied(CheckError),
    /// Plonky3's prover failed.
    Backend(String),
}

/// Why a proof was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public vector's length is not the circuit's public count.
    PublicLength { expected: usize, got: usize },
    /// The proof is not of one instance of this circuit's height.
    Shape,
    /// Plonky3's verifier rejected the proof.
    Rejected(String),
}

/// The configuration of `S` hashing with its own permutation: non-ZK.
pub fn suite_config<S: ProofHashSuite>() -> S::Config {
    S::proof_config()
}

/// Seals the methods of [`CircuitConfig`]: they take a [`sealed::Token`],
/// which only this crate can construct, so a caller outside it cannot use
/// this trait to call Plonky3's prover or verifier and skip [`Circuit`]'s
/// checks (the proof shape before the verifier: Review Focus 5). It does not
/// stop a caller from passing [`Circuit::air`] to Plonky3's
/// `prove_batch` / `verify_batch` directly: that path is Plonky3's own, with
/// its own checks, and outside this crate's verification API.
mod sealed {
    /// The token of [`super::CircuitConfig`]'s methods; constructed in this
    /// crate only.
    #[derive(Clone, Copy, Debug)]
    pub struct Token(pub(super) ());
}

use sealed::Token;

/// The configurations a circuit of suite `S` is proven and verified under:
/// every Plonky3 configuration over `S`'s field that the batch prover and
/// verifier accept. Implemented for all of them (blanket implementation, the
/// one place the backend's bounds are written); its methods are the
/// backend calls of [`Circuit`]'s proving API, sealed (a token only this
/// crate constructs): through this crate, callers go through [`Circuit`],
/// which checks the proof's shape before Plonky3's verifier runs.
pub trait CircuitConfig<S: AirSuite>: StarkGenericConfig + Sync + Sized {
    /// Plonky3's prover data of `air` at `degree_bits`.
    #[doc(hidden)]
    fn setup_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        degree_bits: usize,
    ) -> Result<ProverData<Self>, String>;

    /// Plonky3's batch proof of one instance.
    #[doc(hidden)]
    fn prove_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        trace: &RowMajorMatrix<S::F>,
        publics: &[S::F],
        data: &ProverData<Self>,
    ) -> Result<Proof<Self>, String>;

    /// Plonky3's batch verifier on one instance.
    #[doc(hidden)]
    fn verify_air(
        &self,
        token: Token,
        air: &StatementAir<S>,
        proof: &Proof<Self>,
        publics: &[S::F],
        key: &CommonData<Self>,
    ) -> Result<(), String>;
}

impl<S, SC> CircuitConfig<S> for SC
where
    S: AirSuite<F = Val<SC>>,
    SC: StarkGenericConfig + Sync,
    SymbolicExpressionExt<Val<SC>, SC::Challenge>: Algebra<SC::Challenge>,
    Challenge<SC>: BasedVectorSpace<Val<SC>>,
    Domain<SC>: Send + Sync,
    SC::Pcs: Sync,
    PcsProverError<SC>: Send + Debug,
    PcsError<SC>: Debug,
    SC::Challenger: GrindingChallenger<Witness = Val<SC>>,
    <SC::Pcs as Pcs<SC::Challenge, SC::Challenger>>::ProverData: Sync,
    <SC::Pcs as Pcs<SC::Challenge, SC::Challenger>>::Commitment: Sync,
{
    fn setup_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        degree_bits: usize,
    ) -> Result<ProverData<Self>, String> {
        ProverData::from_airs_and_degrees(self, core::slice::from_ref(air), &[degree_bits])
            .map_err(|e| format!("{e:?}"))
    }

    fn prove_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        trace: &RowMajorMatrix<S::F>,
        publics: &[S::F],
        data: &ProverData<Self>,
    ) -> Result<Proof<Self>, String> {
        let instance = StarkInstance {
            air,
            trace,
            public_values: publics.to_vec(),
        };
        prove_batch(self, &[instance], data).map_err(|e| format!("{e:?}"))
    }

    fn verify_air(
        &self,
        _: Token,
        air: &StatementAir<S>,
        proof: &Proof<Self>,
        publics: &[S::F],
        key: &CommonData<Self>,
    ) -> Result<(), String> {
        verify_batch(
            self,
            core::slice::from_ref(air),
            proof,
            &[publics.to_vec()],
            key,
        )
        .map_err(|e| format!("{e:?}"))
    }
}

impl<S: AirSuite> Circuit<S> {
    /// `log2` of the trace domain under `config` (`+1` for ZK).
    fn degree_bits<SC: StarkGenericConfig>(&self, config: &SC) -> usize {
        self.height().trailing_zeros() as usize + config.is_zk()
    }

    /// The prover data of this circuit under `config`; its `common` part is
    /// the verifier key (preprocessed commitment and packed lookups). Derived
    /// from the AIR and its height alone: with a non-hiding configuration
    /// every call gives the same key, so [`Self::prove`] and [`Self::verify`]
    /// derive their own. With a hiding Merkle tree (the ZK smoke
    /// configuration) the preprocessed commitment carries random salts: the
    /// key must then be computed once and shared ([`Self::prove_with`],
    /// [`Self::verify_with`]).
    pub fn setup<SC: CircuitConfig<S>>(&self, config: &SC) -> Result<ProverData<SC>, ProveError> {
        config
            .setup_air(Token(()), self.air(), self.degree_bits(config))
            .map_err(ProveError::Backend)
    }

    /// A proof that `publics` are the public values of a witness of this
    /// circuit: the trace of `publics` and `witness`, checked
    /// ([`Self::check`]), then proven with a fresh [`Self::setup`].
    pub fn prove<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<Proof<SC>, ProveError> {
        let data = self.setup(config)?;
        self.prove_with(config, &data, publics, witness)
    }

    /// [`Self::prove`] with the prover data of [`Self::setup`].
    pub fn prove_with<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        data: &ProverData<SC>,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<Proof<SC>, ProveError> {
        let trace = self.trace(publics, witness).map_err(ProveError::Witness)?;
        self.check(&trace, publics)
            .map_err(ProveError::Unsatisfied)?;
        self.prove_trace(config, data, publics, &trace)
    }

    /// A proof of `trace` with `publics`, unchecked: Plonky3's debug build
    /// panics on an unsatisfied trace, its release build returns a proof that
    /// does not verify. For negative tests; [`Self::prove`] otherwise.
    pub fn prove_trace<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        data: &ProverData<SC>,
        publics: &[S::F],
        trace: &Trace<S::F>,
    ) -> Result<Proof<SC>, ProveError> {
        config
            .prove_air(Token(()), self.air(), &trace.main, publics, data)
            .map_err(ProveError::Backend)
    }

    /// Verifies `proof` against this circuit and `publics`, with a verifier
    /// key derived afresh ([`Self::setup`]). Malformed input — a public
    /// vector of another length, a proof of another circuit or height — is
    /// an `Err`, never a panic.
    pub fn verify<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        self.check_proof_shape(config, publics, proof)?;
        let key = match self.setup(config) {
            Ok(data) => data.common,
            Err(e) => return Err(VerifyError::Rejected(format!("{e:?}"))),
        };
        self.verify_shaped(config, &key, publics, proof)
    }

    /// [`Self::verify`] with the verifier key `key` (the `common` part of
    /// this circuit's [`Self::setup`] under `config`).
    pub fn verify_with<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        key: &CommonData<SC>,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        self.check_proof_shape(config, publics, proof)?;
        self.verify_shaped(config, key, publics, proof)
    }

    /// Plonky3's verifier, on a proof whose shape was checked.
    fn verify_shaped<SC: CircuitConfig<S>>(
        &self,
        config: &SC,
        key: &CommonData<SC>,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        config
            .verify_air(Token(()), self.air(), proof, publics, key)
            .map_err(VerifyError::Rejected)
    }

    /// The checks before Plonky3's verifier: the public count, and one
    /// instance of this circuit's degree.
    fn check_proof_shape<SC: StarkGenericConfig>(
        &self,
        config: &SC,
        publics: &[S::F],
        proof: &Proof<SC>,
    ) -> Result<(), VerifyError> {
        let expected = self.program.n_public;
        if publics.len() != expected {
            return Err(VerifyError::PublicLength {
                expected,
                got: publics.len(),
            });
        }
        if proof.degree_bits != [self.degree_bits(config)] {
            return Err(VerifyError::Shape);
        }
        Ok(())
    }
}

/// A circuit with its prover data under one configuration, computed once
/// ([`Circuit::setup`]) and reused by every proof and verification: the
/// circuit build and the preprocessed commitment are paid once, not per
/// proof. The verifier key is the `common` part of that data. With a
/// non-hiding configuration it is derived from the circuit and the
/// configuration alone (handover 6): a fresh [`Circuit::setup`] gives the
/// same key. **Under a hiding configuration it is not**: the preprocessed
/// commitment carries the prover's random salts, so this key is the
/// prover's, and a verifier using it trusts the prover's setup. That is
/// acceptable for tests only (the ZK smoke configuration), until plan 2c
/// commits the preprocessed trace without salts (R2).
pub struct Prepared<S: AirSuite, SC: CircuitConfig<S>> {
    circuit: Circuit<S>,
    config: SC,
    data: ProverData<SC>,
}

impl<S: AirSuite, SC: CircuitConfig<S>> Prepared<S, SC> {
    /// `circuit` under `config`, with its prover data.
    pub fn new(circuit: Circuit<S>, config: SC) -> Result<Self, ProveError> {
        let data = circuit.setup(&config)?;
        Ok(Self {
            circuit,
            config,
            data,
        })
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        &self.circuit
    }

    /// The configuration.
    pub fn config(&self) -> &SC {
        &self.config
    }

    /// The verifier key: the preprocessed commitment and the packed lookups.
    pub fn key(&self) -> &CommonData<SC> {
        &self.data.common
    }

    /// The prover data ([`Circuit::setup`]): the verifier key and the
    /// preprocessed trace's commitment data.
    pub fn data(&self) -> &ProverData<SC> {
        &self.data
    }

    /// [`Circuit::prove_with`] with the prepared data.
    pub fn prove(&self, publics: &[S::F], witness: &[S::F]) -> Result<Proof<SC>, ProveError> {
        self.circuit
            .prove_with(&self.config, &self.data, publics, witness)
    }

    /// [`Circuit::verify_with`] with the prepared key.
    pub fn verify(&self, publics: &[S::F], proof: &Proof<SC>) -> Result<(), VerifyError> {
        self.circuit
            .verify_with(&self.config, &self.data.common, publics, proof)
    }
}

#[cfg(feature = "test-config")]
pub use test_configs::{
    GlZkSmokeConfig, KbZkSmokeConfig, TestConfigSuite, ZkSmokeSuite, test_config, zk_smoke_config,
};

/// The test configurations (feature `test-config`).
#[cfg(feature = "test-config")]
mod test_configs {
    use p3_challenger::DuplexChallenger;
    use p3_commit::ExtensionMmcs;
    use p3_dft::Radix2DitParallel;
    use p3_field::BasedVectorSpace;
    use p3_fri::{FriParameters, HidingFriPcs};
    use p3_merkle_tree::MerkleTreeHidingMmcs;
    use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
    use p3_uni_stark::StarkConfig;
    use pq_air::AirSuite;
    use pq_air::config::{
        GlChallenge, GlConfig, KbChallenge, KbConfig, LOG_BLOWUP, NUM_QUERIES, QUERY_POW_BITS,
        SuitePermutation, test_config_gl, test_config_kb,
    };
    use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
    use rand::SeedableRng;
    use rand::rngs::StdRng;

    /// A suite with a Keccak test configuration.
    pub trait TestConfigSuite: AirSuite {
        /// [`GlConfig`] or [`KbConfig`].
        type TestConfig;
        /// The configuration.
        fn test_config() -> Self::TestConfig;
    }

    /// The Keccak test configuration of `S` (`pq_air::config`): non-ZK,
    /// tests only.
    pub fn test_config<S: TestConfigSuite>() -> S::TestConfig {
        S::test_config()
    }

    /// A suite with a zero-knowledge smoke configuration.
    pub trait ZkSmokeSuite: AirSuite {
        /// [`GlZkSmokeConfig`] or [`KbZkSmokeConfig`] of the suite.
        type ZkConfig;
        /// The configuration.
        fn zk_smoke_config() -> Self::ZkConfig;
    }

    /// The zero-knowledge smoke configuration of `S`: Plonky3's hiding FRI
    /// PCS, fixed seeds, tests only (module documentation).
    pub fn zk_smoke_config<S: ZkSmokeSuite>() -> S::ZkConfig {
        S::zk_smoke_config()
    }

    /// Hiding Merkle trees over the suite field: the suite sponge and
    /// compression of `pq_air::config`, `D` salt elements per leaf.
    type HidingMmcs<S, const W: usize, const RATE: usize, const D: usize> = MerkleTreeHidingMmcs<
        <S as Suite>::F,
        <S as Suite>::F,
        PaddingFreeSponge<SuitePermutation<S>, W, RATE, D>,
        TruncatedPermutation<SuitePermutation<S>, 2, D, W>,
        StdRng,
        2,
        D,
        D,
    >;

    /// The zero-knowledge smoke configuration type of suite `S`.
    pub type ZkSmokeConfig<S, EF, const W: usize, const RATE: usize, const D: usize> = StarkConfig<
        HidingFriPcs<
            <S as Suite>::F,
            Radix2DitParallel<<S as Suite>::F>,
            HidingMmcs<S, W, RATE, D>,
            ExtensionMmcs<<S as Suite>::F, EF, HidingMmcs<S, W, RATE, D>>,
            StdRng,
        >,
        EF,
        DuplexChallenger<<S as Suite>::F, SuitePermutation<S>, W, RATE>,
    >;
    /// A Goldilocks suite's smoke configuration.
    pub type GlZkSmokeConfig<S> = ZkSmokeConfig<S, GlChallenge, 12, 8, 4>;
    /// A KoalaBear suite's smoke configuration.
    pub type KbZkSmokeConfig<S> = ZkSmokeConfig<S, KbChallenge, 24, 15, 9>;

    /// The smoke configuration of `$suite` (concrete types: the hiding
    /// MMCS bounds are per field).
    macro_rules! zk_config {
        ($suite:ty, $ef:ty, $w:literal, $rate:literal, $d:literal) => {{
            let perm = SuitePermutation::<$suite>::new();
            let mmcs = HidingMmcs::<$suite, $w, $rate, $d>::new(
                PaddingFreeSponge::new(perm),
                TruncatedPermutation::new(perm),
                0,
                StdRng::seed_from_u64(1),
            );
            let fri = FriParameters {
                log_blowup: LOG_BLOWUP,
                log_final_poly_len: 0,
                max_log_arity: 1,
                num_queries: NUM_QUERIES,
                batch_proof_of_work_bits: 0,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: QUERY_POW_BITS,
                mmcs: ExtensionMmcs::new(mmcs.clone()),
            };
            // One random codeword per extension coordinate, the minimum.
            let pcs = HidingFriPcs::new::<$ef>(
                Radix2DitParallel::default(),
                mmcs,
                fri,
                <$ef as BasedVectorSpace<<$suite as Suite>::F>>::DIMENSION,
                StdRng::seed_from_u64(2),
            );
            StarkConfig::new(pcs, DuplexChallenger::new(perm))
        }};
    }

    macro_rules! configs {
        ($suite:ty, $test:expr, $test_ty:ty, $zk_ty:ty, $ef:ty, $w:literal, $rate:literal, $d:literal) => {
            impl TestConfigSuite for $suite {
                type TestConfig = $test_ty;
                fn test_config() -> Self::TestConfig {
                    $test
                }
            }
            impl ZkSmokeSuite for $suite {
                type ZkConfig = $zk_ty;
                fn zk_smoke_config() -> Self::ZkConfig {
                    zk_config!($suite, $ef, $w, $rate, $d)
                }
            }
        };
    }

    configs!(
        GlP2,
        test_config_gl(),
        GlConfig,
        GlZkSmokeConfig<GlP2>,
        GlChallenge,
        12,
        8,
        4
    );
    configs!(
        GlRpo,
        test_config_gl(),
        GlConfig,
        GlZkSmokeConfig<GlRpo>,
        GlChallenge,
        12,
        8,
        4
    );
    configs!(
        KbP2,
        test_config_kb(),
        KbConfig,
        KbZkSmokeConfig<KbP2>,
        KbChallenge,
        24,
        15,
        9
    );
    configs!(
        KbRpo,
        test_config_kb(),
        KbConfig,
        KbZkSmokeConfig<KbRpo>,
        KbChallenge,
        24,
        15,
        9
    );
}
