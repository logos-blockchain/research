//! Prover A's zero-knowledge configuration ([`ZkConfig`]): Plonky3's hiding
//! FRI PCS over hiding Merkle trees of the spec §1.5 proof hash, a
//! transcript with the O6 binding pre-absorbed, public salts for the
//! verifier key's preprocessed commitment (R2) and hedged randomness for
//! every proof (spec §1.5 *RNG hedge*).
//!
//! - Every challenger is built by [`ZkConfig::challenger`], with the
//!   configuration's binding observed: the prover's, the verifier's and the
//!   retry loop's replay alike.
//! - The verifier key ([`ZkConfig::setup_key`]) is the circuit's prover data
//!   under a key configuration (crate-private: it proves with public
//!   randomness), whose generators
//!   come from a public root: the hedge stream of the statement ID and the
//!   suite name (`[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
//!   bytes_to_elems(suite)`). The preprocessed commitment's salts are thus
//!   a function of the statement, the suite and the configuration alone, and
//!   a verifier rebuilds the key from them ([`ZkConfig::verify`]). The
//!   preprocessed columns hold no secret, and these salts hide nothing.
//! - Every proof attempt builds a fresh configuration whose generators come
//!   from the attempt's root ([`ProofRng::attempt_root`]): the hiding
//!   MMCS's `from_rng(root)` (the FRI MMCS forked from it by Plonky3 when it
//!   is cloned), then the PCS's `from_rng(root)`.
//! - [`ZkConfig::prove_with`] runs the replay-and-retry loop of
//!   [`crate::retry`].

use core::marker::PhantomData;

use p3_batch_stark::{CommonData, ProverData};
use p3_commit::{ExtensionMmcs, HidingMmcs};
use p3_dft::Radix2DitParallel;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
};
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_uni_stark::StarkConfig;
use pq_air::AirSuite;
use pq_air::config::{LOG_BLOWUP, NUM_QUERIES, QUERY_POW_BITS};
use pq_circuit::{Circuit, CircuitConfig, Proof, ProveError, VerifyError};
use pq_primitives::{Suite, bytes_to_elems};
use rand::SeedableRng;

use crate::proof_hash::check_shape;
use crate::retry::{self, Challenges, ReplayConfig};
use crate::rng::{ProofRng, os_entropy};
use crate::{ProofChallenger, ProofCompression, ProofLeafHasher};

/// Salt elements per leaf of a hiding Merkle tree (D4, review Z3): 3 on
/// Goldilocks (192 bits), 5 on KoalaBear (154.9 bits).
pub const fn salt_elems<S: Suite>() -> usize {
    if S::F::ORDER_U64 > u32::MAX as u64 {
        3
    } else {
        5
    }
}

/// The parameters of a zero-knowledge configuration, the values of the
/// configuration list of spec §2.6 O6 but for the extension degree and the
/// salt length (fixed by the types).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkParams {
    /// `log2` of the FRI blowup.
    pub log_blowup: usize,
    /// FRI queries.
    pub num_queries: usize,
    /// Proof-of-work bits before the lookup challenges.
    pub lookup_pow_bits: usize,
    /// Proof-of-work bits before the out-of-domain point.
    pub ood_pow_bits: usize,
    /// Proof-of-work bits before the FRI batching challenge.
    pub batch_pow_bits: usize,
    /// Proof-of-work bits before each FRI folding challenge.
    pub commit_pow_bits: usize,
    /// Proof-of-work bits before the FRI queries.
    pub query_pow_bits: usize,
    /// Random codewords of the hiding PCS (at least the extension degree).
    pub num_random_codewords: usize,
    /// `log2` of the FRI folding arity (Plonky3's `max_log_arity`).
    pub max_log_arity: usize,
    /// `log2` of the FRI final-polynomial length.
    pub log_final_poly_len: usize,
    /// The Merkle cap height.
    pub cap_height: usize,
}

impl ZkParams {
    /// The like-for-like baseline (review §4.8) of `pq_air::config`:
    /// `ρ = 1/8`, 38 queries, 16 bits of query grinding and none elsewhere,
    /// binary folding to a constant, one random codeword per extension
    /// coordinate (the minimum), the root as the cap. No security level is
    /// claimed.
    pub const fn baseline(extension_degree: usize) -> Self {
        Self {
            log_blowup: LOG_BLOWUP,
            num_queries: NUM_QUERIES,
            lookup_pow_bits: 0,
            ood_pow_bits: 0,
            batch_pow_bits: 0,
            commit_pow_bits: 0,
            query_pow_bits: QUERY_POW_BITS,
            num_random_codewords: extension_degree,
            max_log_arity: 1,
            log_final_poly_len: 0,
            cap_height: 0,
        }
    }
}

type Packing<S> = <<S as Suite>::F as Field>::Packing;

/// The hiding Merkle trees: the §1.5 leaf hash and node compression over
/// the field's packing (SIMD on targets with vector features), `SALT` salt
/// elements per leaf drawn from a [`ProofRng`].
pub type ZkMmcs<S, const W: usize, const D: usize, const SALT: usize> = MerkleTreeHidingMmcs<
    Packing<S>,
    Packing<S>,
    ProofLeafHasher<S, W, D>,
    ProofCompression<S, W, D>,
    ProofRng<S>,
    2,
    D,
    SALT,
>;

/// The FRI layers' trees: the hiding trees over the extension.
pub type ZkFriMmcs<S, EF, const W: usize, const D: usize, const SALT: usize> =
    ExtensionMmcs<<S as Suite>::F, EF, ZkMmcs<S, W, D, SALT>>;

/// Plonky3's hiding FRI PCS over [`ZkMmcs`].
pub type ZkPcs<S, EF, const W: usize, const D: usize, const SALT: usize> = HidingFriPcs<
    <S as Suite>::F,
    Radix2DitParallel<<S as Suite>::F>,
    ZkMmcs<S, W, D, SALT>,
    ZkFriMmcs<S, EF, W, D, SALT>,
    ProofRng<S>,
>;

/// The Plonky3 configuration of one proof attempt, or of the verifier key.
pub type ZkStarkConfig<S, EF, const W: usize, const D: usize, const SALT: usize> =
    StarkConfig<ZkPcs<S, EF, W, D, SALT>, EF, ProofChallenger<S, W, D>>;

/// A zero-knowledge proof.
pub type ZkProof<S, EF, const W: usize, const D: usize, const SALT: usize> =
    Proof<ZkStarkConfig<S, EF, W, D, SALT>>;

/// The prover data of a circuit under a zero-knowledge configuration; its
/// `common` part is the verifier key.
pub type ZkKey<S, EF, const W: usize, const D: usize, const SALT: usize> =
    ProverData<ZkStarkConfig<S, EF, W, D, SALT>>;

/// A Goldilocks suite's zero-knowledge configuration: width 12, digest 4,
/// 3 salt elements; `EF` GL³ or GL⁵.
pub type GlZkConfig<S, EF> = ZkConfig<S, EF, 12, 4, 3>;
/// A KoalaBear suite's zero-knowledge configuration: width 24, digest 9,
/// 5 salt elements; `EF` KB⁵ or KB⁸.
pub type KbZkConfig<S, EF> = ZkConfig<S, EF, 24, 9, 5>;

/// Why no zero-knowledge proof was produced.
#[derive(Debug)]
pub enum ZkProveError {
    /// The circuit refused the input, or Plonky3's prover failed.
    Prove(ProveError),
    /// The operating system gave no entropy.
    Entropy(String),
    /// The replay of an attempt's proof failed (a prover bug).
    Replay(String),
    /// Plonky3's prover panicked, other than on `ζ` in the LDE coset
    /// ([`retry::LDE_COSET_PANIC`]): its message; not retried.
    Panic(String),
    /// Every attempt drew a rejected challenge or hit Plonky3's panic on `ζ`
    /// in the LDE coset ([`retry::LDE_COSET_PANIC`]).
    TooManyRetries {
        /// The attempts made.
        attempts: usize,
    },
}

/// Prover A's zero-knowledge configuration of suite `S` with challenges in
/// `EF` (module documentation). `W`, `D` are the suite's width and digest
/// length and `SALT` its salt length ([`salt_elems`]), checked when it is
/// built; use [`GlZkConfig`] or [`KbZkConfig`].
pub struct ZkConfig<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> {
    statement_id: Vec<u8>,
    binding: Vec<S::F>,
    params: ZkParams,
    /// One DFT for every configuration built: clones share its twiddles.
    dft: Radix2DitParallel<S::F>,
    _ef: PhantomData<fn() -> EF>,
}

impl<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    EF: BasedVectorSpace<S::F>,
{
    /// The extension degree of the challenges.
    pub const EXTENSION_DEGREE: usize = EF::DIMENSION;
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: Suite,
    EF: BasedVectorSpace<S::F>,
    Radix2DitParallel<S::F>: Default,
{
    /// The configuration of statement `statement_id` with the transcript
    /// binding `binding` (spec §2.6 O6, items 1–5: also the start of every
    /// hedge input) and the parameters `params`.
    ///
    /// # Panics
    ///
    /// If `W`, `D` are not the suite's width and digest length or `SALT`
    /// not its salt length (at compile time), or if `params` has fewer
    /// random codewords than the extension degree.
    pub fn new(statement_id: &[u8], binding: Vec<S::F>, params: ZkParams) -> Self {
        const {
            check_shape::<S, W, D>();
            assert!(
                SALT == salt_elems::<S>(),
                "SALT must be the suite's salt length"
            );
        };
        assert!(
            params.num_random_codewords >= EF::DIMENSION,
            "at least one random codeword per extension coordinate"
        );
        Self {
            statement_id: statement_id.to_vec(),
            binding,
            params,
            dft: Radix2DitParallel::default(),
            _ef: PhantomData,
        }
    }
}

impl<S: Suite, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT> {
    /// The statement ID.
    pub fn statement_id(&self) -> &[u8] {
        &self.statement_id
    }

    /// The transcript binding.
    pub fn binding(&self) -> &[S::F] {
        &self.binding
    }

    /// The parameters.
    pub fn params(&self) -> &ZkParams {
        &self.params
    }

    /// The transcript with the binding observed: the one constructor of
    /// every challenger of this configuration (prover, verifier, replay).
    pub fn challenger(&self) -> ProofChallenger<S, W, D> {
        ProofChallenger::new(&self.binding)
    }

    /// The hiding Merkle trees, salts drawn from `rng`.
    pub(crate) fn mmcs(&self, rng: ProofRng<S>) -> ZkMmcs<S, W, D, SALT> {
        ZkMmcs::new(
            ProofLeafHasher::new(),
            ProofCompression::new(),
            self.params.cap_height,
            rng,
        )
    }

    /// The FRI parameters, layers committed with `mmcs`.
    pub(crate) fn fri_params<M>(&self, mmcs: M) -> FriParameters<M> {
        let p = &self.params;
        FriParameters {
            log_blowup: p.log_blowup,
            log_final_poly_len: p.log_final_poly_len,
            max_log_arity: p.max_log_arity,
            num_queries: p.num_queries,
            batch_proof_of_work_bits: p.batch_pow_bits,
            commit_proof_of_work_bits: p.commit_pow_bits,
            query_proof_of_work_bits: p.query_pow_bits,
            mmcs,
        }
    }

    /// The public root of the verifier key's generators (R2): the hedge
    /// stream of `[|id|] ‖ bytes_to_elems(id) ‖ [|suite|] ‖
    /// bytes_to_elems(suite)`, the statement ID and the suite name as the
    /// binding encodes them (spec §2.6 O6, items 1–2).
    pub(crate) fn key_root(&self) -> ProofRng<S> {
        let mut input = Vec::new();
        for bytes in [&self.statement_id[..], S::NAME.as_bytes()] {
            input.push(S::F::from_usize(bytes.len()));
            input.extend(bytes_to_elems::<S::F>(bytes));
        }
        ProofRng::hedge(&input)
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: Suite,
    EF: BasedVectorSpace<S::F> + Clone + Send + Sync,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
{
    /// The Plonky3 configuration whose generators fork from `root`, in the
    /// order of spec §1.5: the hiding MMCS's `from_rng(root)`, the FRI
    /// MMCS's forked from it (Plonky3's clone), the PCS's `from_rng(root)`.
    pub(crate) fn stark_config(&self, root: &mut ProofRng<S>) -> ZkStarkConfig<S, EF, W, D, SALT> {
        let mmcs = self.mmcs(ProofRng::from_rng(root));
        let fri = self.fri_params(ExtensionMmcs::new(mmcs.clone()));
        let pcs = HidingFriPcs::new::<EF>(
            self.dft.clone(),
            mmcs,
            fri,
            self.params.num_random_codewords,
            ProofRng::from_rng(root),
        );
        StarkConfig::new(pcs, self.challenger())
            .with_lookup_proof_of_work_bits(self.params.lookup_pow_bits)
            .with_ood_proof_of_work_bits(self.params.ood_pow_bits)
    }

    /// A fresh configuration of the verifier key: its generators come from
    /// the public root (statement ID and suite: module documentation), so
    /// [`Circuit::setup`] under it gives the verifier key, and
    /// [`Circuit::verify`] under it rebuilds the key before verifying. The
    /// verifier draws nothing from them. Crate-private: a proof made under
    /// it would draw all its randomness from the public root and hide
    /// nothing.
    pub(crate) fn key_config(&self) -> ZkStarkConfig<S, EF, W, D, SALT> {
        self.stark_config(&mut self.key_root())
    }
}

impl<S, EF, const W: usize, const D: usize, const SALT: usize> ZkConfig<S, EF, W, D, SALT>
where
    S: AirSuite<F: TwoAdicField>,
    EF: ExtensionField<S::F>,
    ZkMmcs<S, W, D, SALT>: HidingMmcs<S::F> + Clone,
    ZkFriMmcs<S, EF, W, D, SALT>: HidingMmcs<EF>,
    ZkStarkConfig<S, EF, W, D, SALT>: CircuitConfig<S> + ReplayConfig<S, EF, W, D, SALT>,
{
    /// The circuit's prover data with the public preprocessed salts (R2);
    /// its `common` part is the verifier key, the same on every call.
    pub fn setup_key(&self, circuit: &Circuit<S>) -> Result<ZkKey<S, EF, W, D, SALT>, ProveError> {
        circuit.setup(&self.key_config())
    }

    /// [`Self::prove_with`] with a key set up afresh.
    pub fn prove(
        &self,
        circuit: &Circuit<S>,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<ZkProof<S, EF, W, D, SALT>, ZkProveError> {
        let key = self.setup_key(circuit).map_err(ZkProveError::Prove)?;
        self.prove_with(circuit, &key, publics, witness)
    }

    /// A zero-knowledge proof that `publics` are the public values of a
    /// witness of `circuit`: the trace checked ([`Circuit::check`]), then
    /// proven with fresh hedged randomness (operating-system entropy) until
    /// the proof's challenges are good ([`Challenges::is_good`]: `α` in no
    /// proper subfield, `ζ` in neither the trace domain nor the LDE coset),
    /// at most [`retry::MAX_ATTEMPTS`] attempts. The hedge absorbs `witness`
    /// as given: the circuit's witness vector (spec §1.5, item 4).
    pub fn prove_with(
        &self,
        circuit: &Circuit<S>,
        key: &ZkKey<S, EF, W, D, SALT>,
        publics: &[S::F],
        witness: &[S::F],
    ) -> Result<ZkProof<S, EF, W, D, SALT>, ZkProveError> {
        retry::prove_until_good(
            self,
            circuit,
            key,
            publics,
            witness,
            os_entropy,
            Challenges::is_good,
        )
        .map(|(proof, _)| proof)
    }

    /// Verifies `proof` against `circuit` and `publics` with a verifier key
    /// rebuilt from the circuit and this configuration (statement, suite,
    /// parameters). Malformed input is an `Err`, never a panic; a proof of
    /// the non-ZK degree is [`VerifyError::ZkMismatch`].
    pub fn verify(
        &self,
        circuit: &Circuit<S>,
        publics: &[S::F],
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        circuit.verify(&self.key_config(), publics, proof)
    }

    /// [`Self::verify`] with the verifier key `key` (the `common` part of
    /// [`Self::setup_key`]).
    pub fn verify_with(
        &self,
        circuit: &Circuit<S>,
        key: &CommonData<ZkStarkConfig<S, EF, W, D, SALT>>,
        publics: &[S::F],
        proof: &ZkProof<S, EF, W, D, SALT>,
    ) -> Result<(), VerifyError> {
        circuit.verify_with(&self.key_config(), key, publics, proof)
    }
}
