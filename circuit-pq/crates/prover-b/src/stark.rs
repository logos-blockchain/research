//! Prover B's STARK layer (spec §12.6): a DEEP-ALI STARK over the
//! `pq-circuit` AIR, zero knowledge after Haböck–Al Kindi (ePrint
//! 2024/1037), with the low-degree test of the DEEP polynomial left to an
//! [`Iopp`].
//!
//! - [`BParams`], [`PowSites`]: the parameters every candidate shares.
//! - [`configure`]: every configuration-time check (fail closed: the
//!   extension, the blowup, the proof-of-work cap, the domains, the leakage budget, the
//!   salt rule D4, LogUp's multiplicities, the IOPP's own), and the derived
//!   sizes ([`Dims`]).
//! - [`Prepared`]: a statement circuit under one configuration, its
//!   program compiled and its preprocessed tree committed once; it proves
//!   (with the restart loop of §12.6) and verifies.
//!
//! The protocol order, the masks and the proof layout are §12.6's; this
//! module follows its numbered steps (`step n` in comments).

use core::fmt;
use core::marker::PhantomData;
use std::borrow::Cow;

use p3_field::{
    ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
    batch_multiplicative_inverse,
};
use p3_koala_bear::KoalaBear;
#[cfg(feature = "test-config")]
use p3_matrix::Matrix;
use pq_air::AirSuite;
use pq_circuit::{Circuit, Trace, WitnessError};
use pq_primitives::{Digest, Suite};
use pq_prover::{BulkRng, ByteInputsError, ProofRng, StatementId, circuit_digest, os_entropy};

use crate::arith::program::RowView;
use crate::arith::quotient::{self, Alphas, Ldes};
use crate::arith::{LogUpLayout, Program, logup};
use crate::binding::{BConfig, Batching, binding};
use crate::domain::Coset;
use crate::encode::{DecodeError, Reader, Writer};
use crate::field::{self, BExt};
use crate::iopp::Iopp;
use crate::mat::flatten_ext;
use crate::merkle::{self, Cap, MerkleError, MultiOpening, Tree};
use crate::transcript::{KB_MAX_INDEX_BITS, Op};
use crate::zk::retry::{MAX_ATTEMPTS, zeta_ok};
use crate::zk::rng::{Forks, salts};
use crate::zk::{self, Masks, masks, randomizer};
use crate::{ConfigError, Mat, Transcript, ntt};

pub use crate::zk::retry::Restart;

// ---------------------------------------------------------------------------
// Parameters.

/// The proof-of-work bits of each grinding site, in transcript order (spec
/// §12.2): `commit` applies to every commit round of the IOPP. B's own type
/// (B does not depend on `pq-security`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct PowSites {
    /// Before the LogUp challenges.
    pub lookup: usize,
    /// Before `ζ`.
    pub ood: usize,
    /// Before the DEEP coefficients.
    pub batch: usize,
    /// Before each folding challenge of the IOPP.
    pub commit: usize,
    /// Before the IOPP's queries.
    pub query: usize,
}

impl PowSites {
    /// The sites with their names, in transcript order.
    pub fn sites(&self) -> [(&'static str, usize); 5] {
        [
            ("lookup", self.lookup),
            ("ood", self.ood),
            ("batch", self.batch),
            ("commit", self.commit),
            ("query", self.query),
        ]
    }
}

/// The parameters every candidate shares (spec §12.2, item 3).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BParams {
    /// `log2` of the blowup `|K| / T`.
    pub log_blowup: usize,
    /// The number of queries.
    pub num_queries: usize,
    /// The proof-of-work bits per site.
    pub pow: PowSites,
    /// How the random linear combinations draw their coefficients.
    pub batching: Batching,
    /// The Merkle cap height `c`.
    pub cap_height: usize,
    /// `SALT_ELEMS` of every private tree's leaves.
    pub salt_elems: usize,
}

/// The sizes a configuration derives (spec §12.6), checked by
/// [`configure`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dims {
    /// `log2 |H|`.
    pub log_n: usize,
    /// `log2 T`, `T = 2·|H|` the tested degree (`log_degree`).
    pub log_t: usize,
    /// `log2 |K|`, the LDE coset.
    pub log_lde: usize,
    /// `log2` of the prover's quotient domain (`≥ K_q + |H|`, `≥ T`).
    pub log_q: usize,
    /// `log2` of the domain the prover evaluates the traces on, the larger of
    /// the quotient domain and `K` (both are prefixes of it, stored order).
    pub log_eval: usize,
    /// The input leaf arity `a`.
    pub arity: usize,
    /// `n_D`, the IOPP's revealed functionals.
    pub revealed: usize,
    /// `h_w`, the trace mask's coefficients.
    pub trace_mask: usize,
    /// `h_q`, a quotient mask's coefficients.
    pub quotient_mask: usize,
    /// `D`, the largest constraint degree.
    pub degree: usize,
    /// `K_q`, a bound on the quotient's coefficients.
    pub quotient_coeffs: usize,
    /// `k̂ = T − h_q`, a chunk's span.
    pub chunk: usize,
    /// `d`, the number of quotient chunks.
    pub chunks: usize,
    /// Every salted leaf of one proof (D4).
    pub private_leaves: u64,
    /// `c' = min(c, log2(|K|/a))`, the caps' height.
    pub cap_height: usize,
}

impl Dims {
    /// `|H|`.
    pub fn n(&self) -> usize {
        1 << self.log_n
    }

    /// `T`.
    pub fn t(&self) -> usize {
        1 << self.log_t
    }

    /// `|K|`.
    pub fn lde(&self) -> usize {
        1 << self.log_lde
    }

    /// `log2` of the input trees' leaf count, `|K|/a`.
    pub fn log_leaves(&self) -> usize {
        self.log_lde - self.arity.trailing_zeros() as usize
    }
}

/// `⌈log2 x⌉`, `x ≥ 1`.
fn ceil_log2(x: usize) -> usize {
    x.next_power_of_two().trailing_zeros() as usize
}

/// Every configuration-time check of spec §12.6 for `program` (with its
/// LogUp `layout`) under `params` and the IOPP `I` with `iopp`, and the
/// sizes they derive. Fails closed: whatever B would not prove with zero
/// knowledge and 128-bit salts is refused here.
///
/// `pq_security::prover_b`'s `Instance::dims` mirrors this function (the budget,
/// `K_q`, the chunks, the salt count and the refusal order) so that the
/// calculator refuses what B refuses; a change here changes it there too.
///
/// # Errors
///
/// A [`ConfigError`] for the first rule that fails.
pub fn configure<S, EF, I>(
    program: &Program<S::F>,
    layout: &LogUpLayout,
    params: &BParams,
    iopp: &I::Params,
) -> Result<Dims, ConfigError>
where
    S: Suite,
    S::F: TwoAdicField,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    field::permitted::<S::F, EF>()?;
    if params.log_blowup == 0 {
        // |K| > T (spec §12.6).
        return Err(ConfigError::Parameter { what: "log_blowup" });
    }
    if params.num_queries == 0 {
        return Err(ConfigError::Parameter {
            what: "num_queries",
        });
    }
    if params.salt_elems == 0 {
        return Err(ConfigError::Parameter { what: "salt_elems" });
    }
    let max = zk::max_pow_bits::<S::F>();
    for (site, bits) in params.pow.sites() {
        if bits > max {
            return Err(ConfigError::PowCap { site, bits, max });
        }
    }
    let two_adicity = S::F::TWO_ADICITY;
    let n = program.height();
    let log_n = n.trailing_zeros() as usize;
    let log_t = log_n + 1;
    let log_lde = log_t + params.log_blowup;
    if log_lde > two_adicity {
        return Err(ConfigError::Domain {
            what: "LDE coset",
            log_size: log_lde,
            max: two_adicity,
        });
    }
    let arity = I::input_leaf_arity(iopp);
    if !arity.is_power_of_two() || arity > 1 << log_lde {
        return Err(ConfigError::Parameter {
            what: "input leaf arity",
        });
    }
    let log_leaves = log_lde - arity.trailing_zeros() as usize;
    if S::F::ORDER_U64 == KoalaBear::ORDER_U64 && log_leaves > KB_MAX_INDEX_BITS {
        return Err(ConfigError::Domain {
            what: "query indices",
            log_size: log_leaves,
            max: KB_MAX_INDEX_BITS,
        });
    }
    I::check(params, iopp, log_t, log_lde)?;

    // The leakage budget (HAK §4.1 eqs. (9), (10)).
    let revealed = I::revealed_functionals(params, iopp, log_t);
    let k = EF::DIMENSION;
    let m = Masks::new(k, revealed).ok_or(ConfigError::LeakageBudget {
        polynomial: "trace",
        needed: usize::MAX,
        available: n,
    })?;
    m.check(n)?;

    // The quotient: K_q coefficients at most, d chunks of span k̂.
    let degree = quotient::quotient_degree(program, layout);
    let quotient_coeffs = (degree * (n + m.trace - 1)).saturating_sub(n - 1).max(1);
    // The quotient domain: at least `K_q + |H|` points, so that the
    // prover's check of the coefficients beyond `K_q` is complete. If the
    // interpolant `q̃` of `N/Z_H` on the domain has fewer than `K_q`
    // coefficients, `N − q̃·Z_H` (degree `< K_q + |H|`, `deg N ≤ K_q + |H| −
    // 1`) vanishes on more points than its degree: `N = q̃·Z_H` and the trace
    // satisfies the constraints. A domain of only `K_q` points (`K_q` a
    // power of two) would check no coefficient. The quotient, and so the
    // proof, does not depend on the domain.
    let log_q = ceil_log2(quotient_coeffs + n).max(log_t);
    if log_q > two_adicity {
        return Err(ConfigError::Domain {
            what: "quotient domain",
            log_size: log_q,
            max: two_adicity,
        });
    }
    let t = 1usize << log_t;
    let chunk = t - m.quotient;
    let chunks = quotient_coeffs.div_ceil(chunk);

    // D4: every salted leaf of one proof.
    let input_trees = 2 + usize::from(layout.num_columns() > 0);
    let mut private_leaves = (input_trees as u64) << log_leaves;
    for leaves in I::tree_leaves(params, iopp, log_t) {
        private_leaves = private_leaves.saturating_add(leaves as u64);
    }
    zk::salt_rule::<S::F>(params.salt_elems, private_leaves)?;

    // LogUp's multiplicities stay below p over the whole trace.
    let weight: u64 = program
        .interactions()
        .iter()
        .map(|i| u64::from(i.count_weight))
        .sum();
    if weight
        .checked_mul(n as u64)
        .is_none_or(|w| w >= S::F::ORDER_U64)
    {
        return Err(ConfigError::LogUpWeight { height: n, weight });
    }

    Ok(Dims {
        log_n,
        log_t,
        log_lde,
        log_q,
        log_eval: log_q.max(log_lde),
        arity,
        revealed,
        trace_mask: m.trace,
        quotient_mask: m.quotient,
        degree,
        quotient_coeffs,
        chunk,
        chunks,
        private_leaves,
        cap_height: params.cap_height.min(log_leaves),
    })
}

// ---------------------------------------------------------------------------
// Errors.

/// Why the prover returns no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The public values do not have the circuit's count.
    Publics { expected: usize, got: usize },
    /// Byte inputs of another count or length than the statement's.
    ByteInputs(ByteInputsError),
    /// The witness does not fit the circuit.
    Witness(WitnessError),
    /// No operating-system entropy.
    Entropy(String),
    /// The trace does not satisfy the AIR: its quotient is not a polynomial
    /// of the expected degree. Nothing is proven.
    Unsatisfied,
    /// Every one of the `attempts` attempts restarted (spec §12.6).
    TooManyRetries { attempts: usize },
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Witness(e) => write!(f, "witness: {e:?}"),
            Self::Entropy(e) => write!(f, "{e}"),
            Self::Unsatisfied => write!(f, "the trace does not satisfy the AIR"),
            Self::TooManyRetries { attempts } => {
                write!(f, "every one of {attempts} attempts restarted")
            }
        }
    }
}

impl std::error::Error for ProveError {}

/// Why a proof is rejected. A malformed proof is an `Err`, never a panic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// The public values do not have the circuit's count.
    Publics { expected: usize, got: usize },
    /// Byte inputs of another count or length than the statement's.
    ByteInputs(ByteInputsError),
    /// The bytes are not a proof's encoding (§12.4).
    Decode(DecodeError),
    /// A proof-of-work witness fails at the named site.
    Pow(&'static str),
    /// `ζ` is in `H′` or in the LDE coset.
    Zeta,
    /// The constraints do not hold at `ζ`.
    Constraints,
    /// A multi-opening of the named input tree is rejected.
    Merkle(&'static str, MerkleError),
    /// The IOPP asked for the input values other than once.
    Input(&'static str),
    /// The IOPP rejects.
    Iopp(&'static str),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Publics { expected, got } => {
                write!(f, "{got} public values, the circuit has {expected}")
            }
            Self::ByteInputs(e) => write!(f, "byte inputs: {e:?}"),
            Self::Decode(e) => write!(f, "decoding: {e}"),
            Self::Pow(site) => write!(f, "proof of work at the {site} site"),
            Self::Zeta => write!(f, "out-of-domain point in H′ or the LDE coset"),
            Self::Constraints => write!(f, "the constraints do not hold at ζ"),
            Self::Merkle(tree, e) => write!(f, "{tree} tree: {e}"),
            Self::Input(why) => write!(f, "input openings: {why}"),
            Self::Iopp(why) => write!(f, "IOPP: {why}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<DecodeError> for VerifyError {
    fn from(e: DecodeError) -> Self {
        Self::Decode(e)
    }
}

// ---------------------------------------------------------------------------
// Test hooks and the attempt record.

/// Restarts forced on the first attempts (test entry points only, feature
/// `test-config`): with `bad_zeta = n`, `ζ` is replaced by a point of `H′`
/// or of the LDE coset on attempts `0 … n − 1`; with `logup_zero = n`, `α_L`
/// by the value that zeroes the first interaction's fingerprint on row 0.
/// The forced value goes through the real checks.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Hooks {
    pub bad_zeta: usize,
    pub logup_zero: usize,
}

/// What the prover did (test entry points only): its attempts, the
/// restarts and the rejected `ζ`, the released `ζ`, the heads of its masks
/// (`trace_mask`: `r`'s first coefficients over the main columns;
/// `quotient_mask`: `t_0`'s) and of the committed coefficients they must
/// equal (`ŵ`'s coefficients from `X^{|H|}` on; `q̂_0`'s from `X^{k̂}` on),
/// of the randomizer, the opened positions (sorted) and (feature `log`)
/// its transcript operations.
#[doc(hidden)]
#[derive(Clone, Debug, Default)]
pub struct Record<F, EF> {
    pub attempts: usize,
    pub restarts: Vec<Restart>,
    pub rejected_zetas: Vec<EF>,
    pub zeta: EF,
    pub trace_mask: Vec<F>,
    pub trace_mask_applied: Vec<F>,
    pub quotient_mask: Vec<F>,
    pub quotient_mask_applied: Vec<F>,
    pub randomizer: Vec<EF>,
    pub positions: Vec<usize>,
    pub log: Vec<Op>,
}

/// A proof's bytes and what the prover did.
#[doc(hidden)]
pub type Proved<F, EF> = (Vec<u8>, Record<F, EF>);

/// The parts of a decoded proof (test entry points only).
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct Parts<S: Suite, EF, P> {
    /// Round 1's, the LogUp trace's (if any) and the quotient's caps.
    pub caps: Vec<Cap<S>>,
    /// The values at `ζ`, then at `ζ·g` (spec §12.6, step 10).
    pub zeta_values: Vec<EF>,
    /// The main columns' values at `ζ`.
    pub main_at_zeta: Vec<EF>,
    pub prep: Option<MultiOpening<S>>,
    pub round1: MultiOpening<S>,
    pub aux: Option<MultiOpening<S>>,
    pub quotient: MultiOpening<S>,
    /// The IOPP's proof.
    pub iopp: P,
}

// ---------------------------------------------------------------------------
// The proof.

/// A decoded proof (spec §12.6, the proof layout).
struct Proof<S: Suite, EF, P> {
    round1_cap: Cap<S>,
    lookup_pow: S::F,
    aux_cap: Option<Cap<S>>,
    quotient_cap: Cap<S>,
    ood_pow: S::F,
    /// Step 10's values: at `ζ`, then at `ζ·g`.
    values: Vec<EF>,
    batch_pow: S::F,
    iopp: P,
    prep_open: Option<MultiOpening<S>>,
    round1_open: MultiOpening<S>,
    aux_open: Option<MultiOpening<S>>,
    quotient_open: MultiOpening<S>,
}

/// The preprocessed key: the columns' coefficients, their evaluations on
/// the evaluation domain (stored order) and their unsalted tree on `K`.
struct PrepKey<S: Suite> {
    coeffs: Mat<S::F>,
    evals: Mat<S::F>,
    tree: Tree<S>,
}

/// The first `rows` rows of `m` (the coset of that size, stored order).
fn prefix<T: Clone + Send + Sync>(m: &Mat<T>, rows: usize) -> Cow<'_, Mat<T>> {
    if m.width == 0 || m.values.len() == rows * m.width {
        Cow::Borrowed(m)
    } else {
        Cow::Owned(Mat::new(m.values[..rows * m.width].to_vec(), m.width))
    }
}

/// The reversal of the low `bits` bits of `x`.
fn reverse_bits(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// `Σ_i e_i·v_i`: an extension polynomial's value from its `k` base
/// coordinates' values `v_i ∈ EF` at an extension point.
fn combine_ext<F: Field, EF: ExtensionField<F>>(values: &[EF]) -> EF {
    values
        .iter()
        .enumerate()
        .map(|(i, &v)| EF::ith_basis_element(i).expect("a basis element") * v)
        .sum()
}

/// Each column's polynomial (coefficient matrix, row `j` the coefficients
/// of `X^j`) at the extension point `z`.
fn eval_columns<F: Field, EF: ExtensionField<F>>(coeffs: &Mat<F>, z: EF) -> Vec<EF> {
    let w = coeffs.width;
    if w == 0 {
        return Vec::new();
    }
    const BLOCK: usize = 1 << 10;
    let block = |(b, chunk): (usize, &[F])| -> Vec<EF> {
        let mut acc = vec![EF::ZERO; w];
        let mut power = z.exp_u64((b * BLOCK) as u64);
        for row in chunk.chunks_exact(w) {
            for (a, &c) in acc.iter_mut().zip(row) {
                *a += power * c;
            }
            power *= z;
        }
        acc
    };
    let add = |mut a: Vec<EF>, b: Vec<EF>| {
        for (x, y) in a.iter_mut().zip(b) {
            *x += y;
        }
        a
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        coeffs
            .values
            .par_chunks(BLOCK * w)
            .enumerate()
            .map(block)
            .reduce(|| vec![EF::ZERO; w], add)
    }
    #[cfg(not(feature = "parallel"))]
    coeffs
        .values
        .chunks(BLOCK * w)
        .enumerate()
        .map(block)
        .fold(vec![EF::ZERO; w], add)
}

/// A periodic column (period `p` dividing `n`) at the point `x`: the
/// polynomial `f(X^{n/p})`, `f` interpolating the column on the subgroup of
/// order `p` (barycentric form; `x^n ≠ 1`).
fn periodic_at<F: TwoAdicField, EF: ExtensionField<F>>(column: &[F], n: usize, x: EF) -> EF {
    let p = column.len();
    let log_p = p.trailing_zeros() as usize;
    let y = x.exp_power_of_2((n / p).trailing_zeros() as usize);
    let omega = F::two_adic_generator(log_p);
    let denominators: Vec<EF> = omega.powers().take(p).map(|w| y - w).collect();
    let inverses = batch_multiplicative_inverse(&denominators);
    let sum: EF = column
        .iter()
        .zip(omega.powers())
        .zip(&inverses)
        .map(|((&c, w), &inv)| inv * (c * w))
        .sum();
    sum * (y.exp_power_of_2(log_p) - EF::ONE) * F::from_usize(p).inverse()
}

/// The DEEP combination of spec §12.6, step 12, at the points of `K`: the
/// weights of every committed base column in the `ζ` group (dense) and in
/// the `ζ·g` group (sparse), and the groups' constants `Σ γ_j·v_j`.
struct Deep<EF> {
    /// Per input tree (preprocessed, main, LogUp, quotient): one weight per
    /// base column.
    zeta: [Vec<EF>; 4],
    /// Per input tree: `(column, weight)`.
    next: [Vec<(usize, EF)>; 4],
    v_zeta: EF,
    v_next: EF,
    zeta_point: EF,
    next_point: EF,
}

impl<EF: Field> Deep<EF> {
    /// `f(x)`, from the rows of the four input trees at `x` (main without
    /// the randomizer) and the randomizer's `k` columns there.
    fn at<F: Field>(&self, rows: [&[F]; 4], randomizer: &[F], x: F) -> EF
    where
        EF: ExtensionField<F>,
    {
        let (z, n) = self.sums(rows);
        (z - self.v_zeta) * (EF::from(x) - self.zeta_point).inverse()
            + (n - self.v_next) * (EF::from(x) - self.next_point).inverse()
            + field::combine_basis::<F, EF>(randomizer)
    }

    /// The two groups' `Σ_c w_c·col_c(x)`.
    fn sums<F: Field>(&self, rows: [&[F]; 4]) -> (EF, EF)
    where
        EF: ExtensionField<F>,
    {
        let mut z = EF::ZERO;
        let mut n = EF::ZERO;
        for ((zeta, next), row) in self.zeta.iter().zip(&self.next).zip(rows) {
            for (&w, &v) in zeta.iter().zip(row) {
                z += w * v;
            }
            for &(c, w) in next {
                n += w * row[c];
            }
        }
        (z, n)
    }
}

// ---------------------------------------------------------------------------
// The prepared statement.

/// A statement circuit under one configuration (spec §12.6): its program
/// and LogUp layout compiled, its configuration checked ([`configure`]),
/// its preprocessed tree committed (unsalted) and its circuit digest
/// computed, once.
pub struct Prepared<S: AirSuite, EF, I: Iopp<S, EF>>
where
    EF: BExt<S::F>,
{
    id: StatementId,
    circuit: Held<S>,
    params: BParams,
    iopp: I::Params,
    program: Program<S::F>,
    layout: LogUpLayout,
    dims: Dims,
    config: BConfig,
    digest: Digest<S::F>,
    bulk: BulkRng,
    prep: Option<PrepKey<S>>,
    /// The periodic columns on the quotient domain (stored order).
    periodic: Vec<Vec<S::F>>,
    _types: PhantomData<fn() -> (EF, I)>,
}

/// The circuit a [`Prepared`] holds: its own, or (test entry points,
/// feature `test-config`) one shared with the caller, such as a case of the
/// circuit's mutation inventory.
enum Held<S: AirSuite> {
    Owned(Box<Circuit<S>>),
    #[cfg(feature = "test-config")]
    Shared(std::sync::Arc<dyn AsRef<Circuit<S>> + Send + Sync>),
}

impl<S: AirSuite> Held<S> {
    fn get(&self) -> &Circuit<S> {
        match self {
            Self::Owned(c) => c,
            #[cfg(feature = "test-config")]
            Self::Shared(c) => (**c).as_ref(),
        }
    }
}

/// Why an attempt stops.
enum Stop {
    Restart(Restart),
    Unsatisfied,
}

/// The inputs shared by every attempt of one proof.
struct Inputs<'a, F> {
    publics: &'a [F],
    /// The hedge's witness (§12.5).
    witness: &'a [F],
    binding: &'a [F],
    /// The main trace (`|H|` rows, natural order).
    main: &'a Mat<F>,
    /// Its columns' coefficients.
    main_coeffs: &'a Mat<F>,
    /// Whether the prover checks the quotient's degree (and refuses an
    /// unsatisfied trace).
    check: bool,
}

impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// `circuit` under `params` and the IOPP's `iopp` for the statement
    /// `id`: compiles the program, checks the configuration ([`configure`],
    /// fail closed) and commits the preprocessed tree.
    ///
    /// # Errors
    ///
    /// A [`ConfigError`] for a refused configuration.
    pub fn new(
        id: StatementId,
        circuit: Circuit<S>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        Self::new_held(id, Held::Owned(Box::new(circuit)), params, iopp)
    }

    /// [`Self::new`] for the circuit `circuit` holds.
    fn new_held(
        id: StatementId,
        circuit: Held<S>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        let program = Program::compile(circuit.get().air());
        let layout = LogUpLayout::new(&program);
        let dims = configure::<S, EF, I>(&program, &layout, &params, &iopp)?;
        let iopp_params = I::config_elems(&iopp)
            .iter()
            .map(|x| x.as_canonical_u64() as usize)
            .collect();
        let config = BConfig {
            candidate: I::candidate(),
            k: EF::DIMENSION,
            log_blowup: params.log_blowup,
            num_queries: params.num_queries,
            pow_lookup: params.pow.lookup,
            pow_ood: params.pow.ood,
            pow_batch: params.pow.batch,
            pow_commit: params.pow.commit,
            pow_query: params.pow.query,
            batching: params.batching,
            salt_elems: params.salt_elems,
            cap_height: params.cap_height,
            iopp_params,
        };
        if config.values().iter().any(|&v| v as u64 >= S::F::ORDER_U64) {
            return Err(ConfigError::Parameter {
                what: "a configuration value not below p",
            });
        }
        let digest = circuit_digest(circuit.get());
        let shift = ntt::default_shift::<S::F>();
        let prep = (program.prep().width > 0).then(|| {
            let coeffs = ntt::coeffs_from_evals(program.prep().clone());
            let evals = ntt::evals_on_coset(coeffs.clone(), dims.log_eval - dims.log_n, shift);
            let on_k = prefix(&evals, dims.lde());
            let (_, tree) =
                merkle::commit::<S>(&[&on_k], None, params.cap_height, Some(dims.arity));
            PrepKey {
                coeffs,
                evals,
                tree,
            }
        });
        let periodic = quotient::periodic_on(&program, &Coset::new(dims.log_q, shift));
        Ok(Self {
            id,
            circuit,
            params,
            iopp,
            program,
            layout,
            dims,
            config,
            digest,
            bulk: BulkRng::default_for::<S>(),
            prep,
            periodic,
            _types: PhantomData,
        })
    }

    /// This prepared statement proving with the bulk generator `bulk` (spec
    /// §12.5: a prover setting, not bound).
    pub fn with_bulk_rng(mut self, bulk: BulkRng) -> Self {
        self.bulk = bulk;
        self
    }

    /// The statement ID.
    pub fn id(&self) -> StatementId {
        self.id
    }

    /// The circuit.
    pub fn circuit(&self) -> &Circuit<S> {
        self.circuit.get()
    }

    /// The shared parameters.
    pub fn params(&self) -> &BParams {
        &self.params
    }

    /// The IOPP's parameters.
    pub fn iopp_params(&self) -> &I::Params {
        &self.iopp
    }

    /// The compiled program.
    pub fn program(&self) -> &Program<S::F> {
        &self.program
    }

    /// The LogUp layout.
    pub fn layout(&self) -> &LogUpLayout {
        &self.layout
    }

    /// The derived sizes.
    pub fn dims(&self) -> &Dims {
        &self.dims
    }

    /// The configuration list of the binding (§12.2, item 3).
    pub fn config(&self) -> &BConfig {
        &self.config
    }

    /// The circuit digest (§12.2, item 4).
    pub fn digest(&self) -> &Digest<S::F> {
        &self.digest
    }

    /// The preprocessed cap, if the AIR has preprocessed columns.
    pub fn prep_cap(&self) -> Option<&Cap<S>> {
        self.prep.as_ref().map(|p| p.tree.cap())
    }

    /// Whether the AIR has bus interactions (a LogUp trace).
    fn has_bus(&self) -> bool {
        self.layout.num_columns() > 0
    }

    /// The number of constraints, the AIR's and LogUp's.
    pub fn num_constraints(&self) -> usize {
        quotient::num_constraints(&self.program, &self.layout)
    }

    /// The openings of step 10: `(at ζ, at ζ·g)` counts.
    pub fn num_openings(&self) -> (usize, usize) {
        let p = &self.program;
        let zeta = p.prep().width + p.main_width() + self.layout.num_columns() + self.dims.chunks;
        let next = p.next_prep().len() + p.next_main().len() + usize::from(self.has_bus());
        (zeta, next)
    }

    /// The binding of the statement with `byte_inputs`.
    fn binding(&self, byte_inputs: &[&[u8]]) -> Result<Vec<S::F>, ByteInputsError> {
        binding::<S>(self.id, &self.config, &self.digest.0, byte_inputs)
    }

    /// A proof of `witness` for `publics` and `byte_inputs`, with
    /// operating-system entropy for every attempt (spec §12.5).
    ///
    /// # Errors
    ///
    /// A [`ProveError`]; a witness that does not satisfy the AIR is
    /// [`ProveError::Unsatisfied`], never a proof.
    pub fn prove(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
    ) -> Result<Vec<u8>, ProveError> {
        phase!(Witness);
        let trace = self.trace(publics, witness)?;
        self.prove_inner(
            publics,
            witness,
            &trace,
            byte_inputs,
            &mut |_| os_entropy().map_err(ProveError::Entropy),
            &Hooks::default(),
            true,
        )
        .map(|(proof, _)| proof)
    }

    /// The main trace of `witness`.
    fn trace(&self, publics: &[S::F], witness: &[S::F]) -> Result<Trace<S::F>, ProveError> {
        if publics.len() != self.circuit().num_public() {
            return Err(ProveError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        self.circuit()
            .trace(publics, witness)
            .map_err(ProveError::Witness)
    }

    /// The restart loop (spec §12.6): attempts `0 … MAX_ATTEMPTS − 1`, each
    /// with `entropy(attempt)`.
    #[allow(clippy::too_many_arguments)]
    fn prove_inner(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        trace: &Trace<S::F>,
        byte_inputs: &[&[u8]],
        entropy: &mut dyn FnMut(usize) -> Result<[u8; 32], ProveError>,
        hooks: &Hooks,
        check: bool,
    ) -> Result<Proved<S::F, EF>, ProveError> {
        phase!(Other);
        let binding = self.binding(byte_inputs).map_err(ProveError::ByteInputs)?;
        let main = &trace.main;
        phase!(TraceLde);
        let main_coeffs = ntt::coeffs_from_evals(main.clone());
        let inputs = Inputs {
            publics,
            witness,
            binding: &binding,
            main,
            main_coeffs: &main_coeffs,
            check,
        };
        let mut record = Record::default();
        for attempt in 0..MAX_ATTEMPTS {
            let e = entropy(attempt)?;
            record.attempts = attempt + 1;
            match self.attempt(&inputs, attempt, &e, hooks, &mut record) {
                Ok(proof) => return Ok((proof, record)),
                Err(Stop::Restart(r)) => record.restarts.push(r),
                Err(Stop::Unsatisfied) => return Err(ProveError::Unsatisfied),
            }
        }
        Err(ProveError::TooManyRetries {
            attempts: MAX_ATTEMPTS,
        })
    }

    /// One attempt: spec §12.6, steps 1–14.
    fn attempt(
        &self,
        inputs: &Inputs<'_, S::F>,
        attempt: usize,
        entropy: &[u8; 32],
        hooks: &Hooks,
        record: &mut Record<S::F, EF>,
    ) -> Result<Vec<u8>, Stop> {
        let d = &self.dims;
        let p = &self.params;
        let program = &self.program;
        let k = EF::DIMENSION;
        let (n, t, lde) = (d.n(), d.t(), d.lde());
        let shift = ntt::default_shift::<S::F>();
        let w = program.main_width();
        let a = Some(d.arity);
        let leaves = 1usize << d.log_leaves();
        let eval_blowup = d.log_eval - d.log_t;

        phase!(Randomness);
        let mut root = ProofRng::<S>::attempt_root(
            inputs.binding,
            attempt as u64,
            inputs.publics,
            inputs.witness,
            entropy,
        );
        let mut forks = Forks::new(&mut root, self.bulk);

        // Step 1.
        phase!(Other);
        let mut transcript = Transcript::<S>::new(inputs.binding);
        phase!(TraceLde);

        // Step 2: the masked main trace and the randomizer, one tree.
        let r = masks::draw_trace(&mut forks.trace, d.trace_mask, w);
        record.trace_mask = r.values.iter().take(16).copied().collect();
        let mut main_coeffs = inputs.main_coeffs.clone();
        main_coeffs.values.resize(t * w, S::F::ZERO);
        masks::mask_trace(&mut main_coeffs, n, &r);
        record.trace_mask_applied = main_coeffs.values[n * w..]
            .iter()
            .take(16)
            .copied()
            .collect();
        let main_eval = ntt::evals_on_coset(main_coeffs.clone(), eval_blowup, shift);
        let rand_values = randomizer::draw(&mut forks.randomizer, t, k);
        record.randomizer = rand_values
            .values
            .chunks_exact(k)
            .take(4)
            .map(randomizer::value::<S::F, EF>)
            .collect();
        let rand_lde = randomizer::lde(rand_values, p.log_blowup, shift);
        let main_k = prefix(&main_eval, lde);
        let salts1 = salts(&mut forks.input_salts, leaves, p.salt_elems);
        phase!(Merkle);
        let (cap1, tree1) =
            merkle::commit::<S>(&[&main_k, &rand_lde], Some(&salts1), p.cap_height, a);

        // Step 3.
        phase!(Other);
        transcript.observe_slice(inputs.publics);
        if let Some(prep) = &self.prep {
            observe_cap(&mut transcript, prep.tree.cap());
        }
        observe_cap(&mut transcript, &cap1);

        // Step 4.
        let lookup_pow = transcript.grind(p.pow.lookup);
        let mut challenges = (EF::ZERO, EF::ZERO);
        // Step 5: the LogUp trace.
        let mut aux_parts = None;
        if self.has_bus() {
            let alpha: EF = transcript.sample_ext();
            let beta: EF = transcript.sample_ext();
            let alpha = if attempt < hooks.logup_zero {
                logup::zeroing_alpha(program, inputs.main, inputs.publics, (0, 0), beta)
            } else {
                alpha
            };
            challenges = (alpha, beta);
            phase!(LogUp);
            let aux = logup::aux_trace(
                program,
                &self.layout,
                inputs.main,
                inputs.publics,
                challenges,
            )
            .map_err(|_| Stop::Restart(Restart::LogUpZero))?;
            let flat = flatten_ext::<S::F, EF>(&aux);
            let kw = flat.width;
            let mut coeffs = ntt::coeffs_from_evals(flat);
            coeffs.values.resize(t * kw, S::F::ZERO);
            let r = masks::draw_trace(&mut forks.trace, d.trace_mask, kw);
            masks::mask_trace(&mut coeffs, n, &r);
            let eval = ntt::evals_on_coset(coeffs.clone(), eval_blowup, shift);
            let on_k = prefix(&eval, lde);
            let s = salts(&mut forks.input_salts, leaves, p.salt_elems);
            phase!(Merkle);
            let (cap, tree) = merkle::commit::<S>(&[&on_k], Some(&s), p.cap_height, a);
            phase!(Other);
            observe_cap(&mut transcript, &cap);
            aux_parts = Some((coeffs, eval, cap, tree));
        }

        // Step 6.
        let alphas = match p.batching {
            Batching::Powers => Alphas::Powers(transcript.sample_ext()),
            Batching::Independent => Alphas::Independent(
                (0..self.num_constraints())
                    .map(|_| transcript.sample_ext())
                    .collect(),
            ),
        };

        // Step 7: the quotient, its masked chunks.
        phase!(Quotient);
        let q = 1usize << d.log_q;
        let domain = Coset::new(d.log_q, shift);
        let prep_q = self.prep.as_ref().map(|pk| prefix(&pk.evals, q));
        let empty = Mat::new(Vec::new(), 0);
        let aux_q: Mat<EF> = match &aux_parts {
            Some((_, eval, _, _)) => {
                let flat = prefix(eval, q);
                Mat::new(
                    flat.values
                        .chunks_exact(k)
                        .map(field::combine_basis::<S::F, EF>)
                        .collect(),
                    flat.width / k,
                )
            }
            None => Mat::new(Vec::new(), 0),
        };
        let main_q = prefix(&main_eval, q);
        let ldes = Ldes {
            domain,
            main: &main_q,
            prep: prep_q.as_deref().unwrap_or(&empty),
            aux: &aux_q,
            periodic: &self.periodic,
        };
        let mut values = quotient::numerator(
            program,
            &self.layout,
            &ldes,
            inputs.publics,
            challenges,
            &alphas,
        );
        divide_by_vanishing(&mut values, &domain, d.log_n);
        let flat: Vec<S::F> = values
            .iter()
            .flat_map(|v| v.as_basis_coefficients_slice().to_vec())
            .collect();
        let q_coeffs = ntt::coeffs_from_coset_evals(Mat::new(flat, k), shift);
        if inputs.check
            && q_coeffs.values[d.quotient_coeffs * k..]
                .iter()
                .any(|c| !c.is_zero())
        {
            return Err(Stop::Unsatisfied);
        }
        let t_masks = masks::draw_quotient(&mut forks.quotient, d.chunks, d.quotient_mask, k);
        record.quotient_mask = t_masks
            .first()
            .map(|m| m.values.iter().take(16).copied().collect())
            .unwrap_or_default();
        let chunk_coeffs = masks::split_quotient(&q_coeffs, d.chunk, d.chunks, &t_masks, t);
        record.quotient_mask_applied = (d.chunk..t)
            .flat_map(|row| {
                let at = row * chunk_coeffs.width;
                chunk_coeffs.values[at..at + k].to_vec()
            })
            .take(record.quotient_mask.len())
            .collect();
        let chunk_lde = ntt::evals_on_coset(chunk_coeffs.clone(), p.log_blowup, shift);
        let sq = salts(&mut forks.input_salts, leaves, p.salt_elems);
        phase!(Merkle);
        let (cap_q, tree_q) = merkle::commit::<S>(&[&chunk_lde], Some(&sq), p.cap_height, a);
        phase!(Other);
        observe_cap(&mut transcript, &cap_q);

        // Step 8.
        let ood_pow = transcript.grind(p.pow.ood);
        let mut zeta: EF = transcript.sample_ext();
        if attempt < hooks.bad_zeta {
            zeta = if attempt.is_multiple_of(2) {
                EF::from(S::F::two_adic_generator(d.log_t).exp_u64(attempt as u64 + 1))
            } else {
                EF::from(shift * S::F::two_adic_generator(d.log_lde).exp_u64(attempt as u64))
            };
        }
        // Step 9.
        if !zeta_ok(zeta, d.log_t, d.log_lde, shift) {
            record.rejected_zetas.push(zeta);
            return Err(Stop::Restart(Restart::Zeta));
        }
        record.zeta = zeta;
        let g = S::F::two_adic_generator(d.log_n);
        let zeta_next = zeta * g;

        // Step 10: the openings.
        phase!(Ood);
        let prep_z = self
            .prep
            .as_ref()
            .map(|pk| eval_columns(&pk.coeffs, zeta))
            .unwrap_or_default();
        let main_z = eval_columns(&main_coeffs, zeta);
        let (aux_z, aux_zn) = match &aux_parts {
            Some((coeffs, ..)) => (
                eval_columns(coeffs, zeta)
                    .chunks_exact(k)
                    .map(combine_ext::<S::F, EF>)
                    .collect(),
                eval_columns(coeffs, zeta_next)
                    .chunks_exact(k)
                    .map(combine_ext::<S::F, EF>)
                    .collect(),
            ),
            None => (Vec::new(), Vec::new()),
        };
        let chunks_z: Vec<EF> = eval_columns(&chunk_coeffs, zeta)
            .chunks_exact(k)
            .map(combine_ext::<S::F, EF>)
            .collect();
        let prep_zn = self
            .prep
            .as_ref()
            .filter(|_| !program.next_prep().is_empty())
            .map(|pk| eval_columns(&pk.coeffs, zeta_next))
            .unwrap_or_default();
        let main_zn = if program.next_main().is_empty() {
            Vec::new()
        } else {
            eval_columns(&main_coeffs, zeta_next)
        };
        let mut opened: Vec<EF> = Vec::new();
        opened.extend(&prep_z);
        opened.extend(&main_z);
        opened.extend(&aux_z);
        opened.extend(&chunks_z);
        opened.extend(program.next_prep().iter().map(|&c| prep_zn[c]));
        opened.extend(program.next_main().iter().map(|&c| main_zn[c]));
        if self.has_bus() {
            opened.push(aux_zn[self.layout.accumulator()]);
        }
        phase!(Other);
        for v in &opened {
            transcript.observe_ext(v);
        }

        // Step 11.
        let batch_pow = transcript.grind(p.pow.batch);
        phase!(Deep);
        let gammas = self.gammas(&mut transcript, opened.len());
        let deep = self.deep(&gammas, &opened, zeta, zeta_next);

        // Step 12: f on K, stored order.
        let prep_k = self.prep.as_ref().map(|pk| prefix(&pk.evals, lde));
        let aux_k = aux_parts.as_ref().map(|(_, eval, ..)| prefix(eval, lde));
        let f = self.deep_codeword(
            &deep,
            [
                prep_k.as_deref(),
                Some(&*main_k),
                aux_k.as_deref(),
                Some(&chunk_lde),
            ],
            &rand_lde,
        );

        // Step 13.
        phase!(Fri);
        let (iopp_proof, positions) = I::prove(
            p,
            &self.iopp,
            &f,
            d.log_t,
            &mut transcript,
            &mut forks.iopp_salts,
        );

        // Step 14.
        phase!(Openings);
        let mut sorted = positions;
        sorted.sort_unstable();
        sorted.dedup();
        record.positions.clone_from(&sorted);
        let proof = Proof::<S, EF, I::Proof> {
            round1_cap: cap1,
            lookup_pow,
            aux_cap: aux_parts.as_ref().map(|(_, _, cap, _)| cap.clone()),
            quotient_cap: cap_q,
            ood_pow,
            values: opened,
            batch_pow,
            iopp: iopp_proof,
            prep_open: self.prep.as_ref().map(|pk| pk.tree.open(&sorted)),
            round1_open: tree1.open(&sorted),
            aux_open: aux_parts.as_ref().map(|(.., tree)| tree.open(&sorted)),
            quotient_open: tree_q.open(&sorted),
        };
        #[cfg(feature = "log")]
        {
            record.log = transcript.log().to_vec();
        }
        Ok(self.encode(&proof))
    }

    /// The DEEP coefficients of step 11: `γ^j`, or one challenge per opening.
    fn gammas(&self, transcript: &mut Transcript<S>, count: usize) -> Vec<EF> {
        match self.params.batching {
            Batching::Powers => {
                let gamma: EF = transcript.sample_ext();
                gamma.powers().take(count).collect()
            }
            Batching::Independent => (0..count).map(|_| transcript.sample_ext()).collect(),
        }
    }

    /// The DEEP weights (step 12) for the coefficients `gammas` of the
    /// openings `opened` (step 10's order).
    fn deep(&self, gammas: &[EF], opened: &[EF], zeta: EF, zeta_next: EF) -> Deep<EF> {
        let k = EF::DIMENSION;
        let program = &self.program;
        let (pw, mw) = (program.prep().width, program.main_width());
        let (aw, dq) = (self.layout.num_columns(), self.dims.chunks);
        let basis: Vec<EF> = (0..k)
            .map(|i| EF::ith_basis_element(i).expect("a basis element"))
            .collect();
        let ext = |g: &[EF]| -> Vec<EF> {
            g.iter()
                .flat_map(|&g| basis.iter().map(move |&e| g * e))
                .collect()
        };
        let mut j = 0;
        let mut take = |count: usize| {
            let s = &gammas[j..j + count];
            j += count;
            s
        };
        let zeta_w = [
            take(pw).to_vec(),
            take(mw).to_vec(),
            ext(take(aw)),
            ext(take(dq)),
        ];
        let mut next: [Vec<(usize, EF)>; 4] = Default::default();
        next[0] = program
            .next_prep()
            .iter()
            .zip(take(program.next_prep().len()))
            .map(|(&c, &g)| (c, g))
            .collect();
        next[1] = program
            .next_main()
            .iter()
            .zip(take(program.next_main().len()))
            .map(|(&c, &g)| (c, g))
            .collect();
        if aw > 0 {
            let g = take(1)[0];
            let acc = self.layout.accumulator();
            next[2] = (0..k).map(|i| (acc * k + i, g * basis[i])).collect();
        }
        let (n_zeta, _) = self.num_openings();
        let dot = |g: &[EF], v: &[EF]| g.iter().zip(v).map(|(&g, &v)| g * v).sum::<EF>();
        Deep {
            zeta: zeta_w,
            next,
            v_zeta: dot(&gammas[..n_zeta], &opened[..n_zeta]),
            v_next: dot(&gammas[n_zeta..], &opened[n_zeta..]),
            zeta_point: zeta,
            next_point: zeta_next,
        }
    }

    /// `f` at every point of `K` (stored order), from the input matrices on
    /// `K` (preprocessed, main, LogUp, quotient; `None` if absent) and the
    /// randomizer's columns.
    fn deep_codeword(
        &self,
        deep: &Deep<EF>,
        mats: [Option<&Mat<S::F>>; 4],
        rand: &Mat<S::F>,
    ) -> Vec<EF> {
        let d = &self.dims;
        let lde = d.lde();
        let shift = ntt::default_shift::<S::F>();
        let points: Vec<S::F> = {
            let natural = Coset::new(d.log_lde, shift).elements();
            (0..lde)
                .map(|r| natural[reverse_bits(r, d.log_lde)])
                .collect()
        };
        let den_z: Vec<EF> = points
            .iter()
            .map(|&x| EF::from(x) - deep.zeta_point)
            .collect();
        let den_n: Vec<EF> = points
            .iter()
            .map(|&x| EF::from(x) - deep.next_point)
            .collect();
        let inv_z = batch_multiplicative_inverse(&den_z);
        let inv_n = batch_multiplicative_inverse(&den_n);
        fn row<F>(m: Option<&Mat<F>>, r: usize) -> &[F] {
            match m {
                Some(m) if m.width > 0 => &m.values[r * m.width..(r + 1) * m.width],
                _ => &[],
            }
        }
        let k = EF::DIMENSION;
        let value = |r: usize| -> EF {
            let rows = [
                row(mats[0], r),
                row(mats[1], r),
                row(mats[2], r),
                row(mats[3], r),
            ];
            let (z, n) = deep.sums(rows);
            (z - deep.v_zeta) * inv_z[r]
                + (n - deep.v_next) * inv_n[r]
                + field::combine_basis::<S::F, EF>(&rand.values[r * k..(r + 1) * k])
        };
        #[cfg(feature = "parallel")]
        {
            use rayon::prelude::*;
            (0..lde).into_par_iter().map(value).collect()
        }
        #[cfg(not(feature = "parallel"))]
        (0..lde).map(value).collect()
    }

    /// The proof's bytes (spec §12.6, the proof layout; §12.4).
    fn encode(&self, proof: &Proof<S, EF, I::Proof>) -> Vec<u8> {
        let mut w = Writer::<S>::new();
        write_cap(&mut w, &proof.round1_cap);
        w.elem(proof.lookup_pow);
        if let Some(cap) = &proof.aux_cap {
            write_cap(&mut w, cap);
        }
        write_cap(&mut w, &proof.quotient_cap);
        w.elem(proof.ood_pow);
        for v in &proof.values {
            w.ext(v);
        }
        w.elem(proof.batch_pow);
        I::encode(&proof.iopp, &mut w);
        for o in [
            proof.prep_open.as_ref(),
            Some(&proof.round1_open),
            proof.aux_open.as_ref(),
            Some(&proof.quotient_open),
        ]
        .into_iter()
        .flatten()
        {
            w.opening(o);
        }
        w.finish()
    }

    /// The input trees' base widths per row: preprocessed, round 1 (main,
    /// randomizer), LogUp, quotient.
    fn widths(&self) -> [Vec<usize>; 4] {
        let k = EF::DIMENSION;
        [
            vec![self.program.prep().width],
            vec![self.program.main_width(), k],
            vec![k * self.layout.num_columns()],
            vec![k * self.dims.chunks],
        ]
    }

    /// Decodes a whole proof (§12.4: before any transcript permutation).
    fn decode(&self, bytes: &[u8]) -> Result<Proof<S, EF, I::Proof>, DecodeError> {
        let d = &self.dims;
        let mut r = Reader::<S>::new(bytes);
        let cap_len = 1usize << d.cap_height;
        let read_cap = |r: &mut Reader<'_, S>| -> Result<Cap<S>, DecodeError> {
            (0..cap_len).map(|_| r.digest()).collect()
        };
        let round1_cap = read_cap(&mut r)?;
        let lookup_pow = r.elem()?;
        let aux_cap = if self.has_bus() {
            Some(read_cap(&mut r)?)
        } else {
            None
        };
        let quotient_cap = read_cap(&mut r)?;
        let ood_pow = r.elem()?;
        let (nz, nn) = self.num_openings();
        let values = (0..nz + nn)
            .map(|_| r.ext::<EF>())
            .collect::<Result<_, _>>()?;
        let batch_pow = r.elem()?;
        let iopp = I::decode(&self.params, &self.iopp, d.log_t, &mut r)?;
        let widths = self.widths();
        let max_leaves = self.params.num_queries;
        let max_siblings = max_leaves * (d.log_leaves() - d.cap_height);
        let mut opening = |t: usize, salt: usize| {
            let len = d.arity * widths[t].iter().sum::<usize>();
            r.opening(len, salt, max_leaves, max_siblings)
        };
        let salt = self.params.salt_elems;
        let prep_open = match &self.prep {
            Some(_) => Some(opening(0, 0)?),
            None => None,
        };
        let round1_open = opening(1, salt)?;
        let aux_open = if self.has_bus() {
            Some(opening(2, salt)?)
        } else {
            None
        };
        let quotient_open = opening(3, salt)?;
        r.finish()?;
        Ok(Proof {
            round1_cap,
            lookup_pow,
            aux_cap,
            quotient_cap,
            ood_pow,
            values,
            batch_pow,
            iopp,
            prep_open,
            round1_open,
            aux_open,
            quotient_open,
        })
    }

    /// Verifies `proof` for `publics` and `byte_inputs`.
    ///
    /// # Errors
    ///
    /// A [`VerifyError`] for a rejected proof; never a panic.
    pub fn verify(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> Result<(), VerifyError> {
        self.verify_with_log(publics, byte_inputs, proof, &mut Vec::new())
    }

    /// [`Self::verify`], the transcript's operations appended to `log`
    /// (feature `log`; nothing otherwise).
    fn verify_with_log(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
        log: &mut Vec<Op>,
    ) -> Result<(), VerifyError> {
        if publics.len() != self.circuit().num_public() {
            return Err(VerifyError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        let binding = self.binding(byte_inputs).map_err(VerifyError::ByteInputs)?;
        let proof = self.decode(proof)?;
        let mut transcript = Transcript::<S>::new(&binding);
        let result = self.verify_transcript(publics, &proof, &mut transcript);
        #[cfg(feature = "log")]
        log.extend_from_slice(transcript.log());
        #[cfg(not(feature = "log"))]
        let _ = log;
        result
    }

    /// The verifier's steps 3–14 on a decoded proof.
    fn verify_transcript(
        &self,
        publics: &[S::F],
        proof: &Proof<S, EF, I::Proof>,
        transcript: &mut Transcript<S>,
    ) -> Result<(), VerifyError> {
        let d = &self.dims;
        let p = &self.params;
        let program = &self.program;
        let shift = ntt::default_shift::<S::F>();

        // Step 3.
        transcript.observe_slice(publics);
        if let Some(prep) = &self.prep {
            observe_cap(transcript, prep.tree.cap());
        }
        observe_cap(transcript, &proof.round1_cap);
        // Step 4.
        if !transcript.check_pow(p.pow.lookup, proof.lookup_pow) {
            return Err(VerifyError::Pow("lookup"));
        }
        let mut challenges = (EF::ZERO, EF::ZERO);
        if self.has_bus() {
            let alpha: EF = transcript.sample_ext();
            let beta: EF = transcript.sample_ext();
            challenges = (alpha, beta);
        }
        // Step 5.
        if let Some(cap) = &proof.aux_cap {
            observe_cap(transcript, cap);
        }
        // Step 6.
        let alphas = match p.batching {
            Batching::Powers => Alphas::Powers(transcript.sample_ext()),
            Batching::Independent => Alphas::Independent(
                (0..self.num_constraints())
                    .map(|_| transcript.sample_ext())
                    .collect(),
            ),
        };
        // Step 7.
        observe_cap(transcript, &proof.quotient_cap);
        // Steps 8–9.
        if !transcript.check_pow(p.pow.ood, proof.ood_pow) {
            return Err(VerifyError::Pow("ood"));
        }
        let zeta: EF = transcript.sample_ext();
        if !zeta_ok(zeta, d.log_t, d.log_lde, shift) {
            return Err(VerifyError::Zeta);
        }
        let g = S::F::two_adic_generator(d.log_n);
        let zeta_next = zeta * g;
        // Step 10.
        for v in &proof.values {
            transcript.observe_ext(v);
        }
        self.check_constraints(publics, &proof.values, zeta, challenges, &alphas)?;
        // Step 11.
        if !transcript.check_pow(p.pow.batch, proof.batch_pow) {
            return Err(VerifyError::Pow("batch"));
        }
        let gammas = self.gammas(transcript, proof.values.len());
        let deep = self.deep(&gammas, &proof.values, zeta, zeta_next);

        // Steps 13–14: the IOPP, with the input openings.
        let widths = self.widths();
        let mut called = false;
        let mut input = |positions: &[usize]| -> Result<Vec<EF>, VerifyError> {
            if called {
                return Err(VerifyError::Input("asked twice"));
            }
            called = true;
            let mut sorted = positions.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            let height = d.lde();
            let arity = Some(d.arity);
            let salt = p.salt_elems;
            let check = |name, cap: &Cap<S>, o: &MultiOpening<S>, ws: &[usize], s| {
                merkle::verify_opening::<S>(cap, height, arity, &sorted, o, ws, s)
                    .map_err(|e| VerifyError::Merkle(name, e))
            };
            if let (Some(prep), Some(o)) = (&self.prep, &proof.prep_open) {
                check("preprocessed", prep.tree.cap(), o, &widths[0], 0)?;
            }
            check(
                "round-1",
                &proof.round1_cap,
                &proof.round1_open,
                &widths[1],
                salt,
            )?;
            if let (Some(cap), Some(o)) = (&proof.aux_cap, &proof.aux_open) {
                check("LogUp", cap, o, &widths[2], salt)?;
            }
            check(
                "quotient",
                &proof.quotient_cap,
                &proof.quotient_open,
                &widths[3],
                salt,
            )?;
            let wd = [
                widths[0][0],
                widths[1][0] + widths[1][1],
                widths[2][0],
                widths[3][0],
            ];
            let log_a = d.arity.trailing_zeros() as usize;
            let stride = d.lde() / d.arity;
            let mut out = Vec::with_capacity(positions.len() * d.arity);
            for &j in positions {
                let leaf = sorted.binary_search(&j).expect("an opened position");
                fn rows<S: Suite>(
                    o: Option<&MultiOpening<S>>,
                    leaf: usize,
                    width: usize,
                    u: usize,
                ) -> &[S::F] {
                    o.map_or(&[][..], |o| &o.rows[leaf][u * width..(u + 1) * width])
                }
                for u in 0..d.arity {
                    let i = j + reverse_bits(u, log_a) * stride;
                    let x = shift * S::F::two_adic_generator(d.log_lde).exp_u64(i as u64);
                    let r1 = rows(Some(&proof.round1_open), leaf, wd[1], u);
                    let (main, rand) = r1.split_at(program.main_width());
                    let rows4 = [
                        rows(proof.prep_open.as_ref(), leaf, wd[0], u),
                        main,
                        rows(proof.aux_open.as_ref(), leaf, wd[2], u),
                        rows(Some(&proof.quotient_open), leaf, wd[3], u),
                    ];
                    out.push(deep.at(rows4, rand, x));
                }
            }
            Ok(out)
        };
        I::verify(p, &self.iopp, &proof.iopp, d.log_t, transcript, &mut input)?;
        if !called {
            return Err(VerifyError::Input("never asked"));
        }
        Ok(())
    }

    /// The constraints at `ζ` (spec §12.6, *The quotient*): `Σ_c a_c·C_c(ζ)
    /// = Z_H(ζ)·Σ_i ζ^{i·k̂}·q̂_i(ζ)`, from step 10's values.
    fn check_constraints(
        &self,
        publics: &[S::F],
        values: &[EF],
        zeta: EF,
        challenges: (EF, EF),
        alphas: &Alphas<EF>,
    ) -> Result<(), VerifyError> {
        let program = &self.program;
        let d = &self.dims;
        let (pw, mw, aw) = (
            program.prep().width,
            program.main_width(),
            self.layout.num_columns(),
        );
        let mut it = values.iter().copied();
        let mut take = |n: usize| -> Vec<EF> { (&mut it).take(n).collect() };
        let prep = take(pw);
        let main = take(mw);
        let aux = take(aw);
        let chunks = take(d.chunks);
        let mut prep_next = vec![EF::ZERO; pw];
        for (&c, v) in program
            .next_prep()
            .iter()
            .zip(take(program.next_prep().len()))
        {
            prep_next[c] = v;
        }
        let mut main_next = vec![EF::ZERO; mw];
        for (&c, v) in program
            .next_main()
            .iter()
            .zip(take(program.next_main().len()))
        {
            main_next[c] = v;
        }
        let acc_next = if aw > 0 { take(1)[0] } else { EF::ZERO };
        let n = d.n();
        let periodic: Vec<EF> = program
            .periodic()
            .iter()
            .map(|c| periodic_at(c, n, zeta))
            .collect();
        let h = Coset::<S::F>::subgroup(d.log_n);
        let row = RowView {
            main: &main,
            next: &main_next,
            prep: &prep,
            prep_next: &prep_next,
            periodic: &periodic,
            publics,
            first: h.first_row_selector_at(zeta),
            last: h.last_row_selector_at(zeta),
            transition: zeta - h.generator().inverse(),
        };
        let coefficients = alphas.coefficients(self.num_constraints());
        let lhs = quotient::combine_at(
            program,
            &self.layout,
            &row,
            &aux,
            acc_next,
            challenges,
            &coefficients,
        );
        let step = zeta.exp_u64(d.chunk as u64);
        let q = chunks.iter().rev().fold(EF::ZERO, |acc, &c| acc * step + c);
        if lhs == h.vanishing_at(zeta) * q {
            Ok(())
        } else {
            Err(VerifyError::Constraints)
        }
    }
}

/// Divides `values` (on the quotient `domain`, stored order) by `Z_H(x) =
/// x^{|H|} − 1`, `|H| = 2^log_n`.
fn divide_by_vanishing<F: TwoAdicField, EF: ExtensionField<F>>(
    values: &mut [EF],
    domain: &Coset<F>,
    log_n: usize,
) {
    // x^{|H|} for natural index i is s^{|H|}·ω_{Q/|H|}^i: Q/|H| values.
    let log_q = domain.log_n();
    let log_m = log_q - log_n;
    let s_n = domain.shift().exp_power_of_2(log_n);
    let z: Vec<F> = F::two_adic_generator(log_m)
        .shifted_powers(s_n)
        .take(1 << log_m)
        .map(|x| x - F::ONE)
        .collect();
    let inv = batch_multiplicative_inverse(&z);
    let mask = (1usize << log_m) - 1;
    for (r, v) in values.iter_mut().enumerate() {
        *v *= inv[reverse_bits(r, log_q) & mask];
    }
}

/// Observes a cap: its digests in order.
fn observe_cap<S: Suite>(t: &mut Transcript<S>, cap: &Cap<S>) {
    for digest in cap {
        t.observe_digest(digest);
    }
}

/// Writes a cap: its digests in order, no length (§12.4).
fn write_cap<S: Suite>(w: &mut Writer<S>, cap: &Cap<S>) {
    for digest in cap {
        w.digest(digest);
    }
}

// ---------------------------------------------------------------------------
// Test entry points (feature `test-config`).

#[cfg(feature = "test-config")]
impl<S, EF, I> Prepared<S, EF, I>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    I: Iopp<S, EF>,
{
    /// [`Self::new`] for a circuit shared with the caller (a case of the
    /// circuit's mutation inventory holds its circuit so).
    ///
    /// # Errors
    ///
    /// A [`ConfigError`] for a refused configuration.
    #[doc(hidden)]
    pub fn new_shared(
        id: StatementId,
        circuit: std::sync::Arc<dyn AsRef<Circuit<S>> + Send + Sync>,
        params: BParams,
        iopp: I::Params,
    ) -> Result<Self, ConfigError> {
        Self::new_held(id, Held::Shared(circuit), params, iopp)
    }

    /// [`Self::prove`] with the entropy `entropy` on every attempt.
    #[doc(hidden)]
    pub fn prove_with_entropy(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
    ) -> Result<Vec<u8>, ProveError> {
        self.prove_with_hooks(publics, witness, byte_inputs, entropy, &Hooks::default())
            .map(|(proof, _)| proof)
    }

    /// [`Self::prove_with_entropy`] with forced restarts ([`Hooks`]),
    /// returning what the prover did ([`Record`]).
    #[doc(hidden)]
    pub fn prove_with_hooks(
        &self,
        publics: &[S::F],
        witness: &[S::F],
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
        hooks: &Hooks,
    ) -> Result<Proved<S::F, EF>, ProveError> {
        let trace = self.trace(publics, witness)?;
        self.prove_inner(
            publics,
            witness,
            &trace,
            byte_inputs,
            &mut |_| Ok(entropy),
            hooks,
            true,
        )
    }

    /// A proof of the given main trace (a mutated one, for the A/B
    /// cross-check), without the prover's own check of the quotient: what
    /// it emits for a trace that does not satisfy the AIR, the verifier
    /// rejects. The hedge's witness is the trace's cells.
    #[doc(hidden)]
    pub fn prove_trace(
        &self,
        publics: &[S::F],
        trace: &Trace<S::F>,
        byte_inputs: &[&[u8]],
        entropy: [u8; 32],
    ) -> Result<Vec<u8>, ProveError> {
        if publics.len() != self.circuit().num_public() {
            return Err(ProveError::Publics {
                expected: self.circuit().num_public(),
                got: publics.len(),
            });
        }
        assert_eq!(trace.main.width, self.program.main_width(), "trace width");
        assert_eq!(trace.main.height(), self.dims.n(), "trace height");
        self.prove_inner(
            publics,
            &trace.main.values,
            trace,
            byte_inputs,
            &mut |_| Ok(entropy),
            &Hooks::default(),
            false,
        )
        .map(|(proof, _)| proof)
    }

    /// [`Self::verify`], with the verifier's transcript operations (feature
    /// `log`; empty otherwise).
    #[doc(hidden)]
    pub fn verify_logged(
        &self,
        publics: &[S::F],
        byte_inputs: &[&[u8]],
        proof: &[u8],
    ) -> (Result<(), VerifyError>, Vec<Op>) {
        let mut log = Vec::new();
        let r = self.verify_with_log(publics, byte_inputs, proof, &mut log);
        (r, log)
    }

    /// The parts of a proof's encoding.
    #[doc(hidden)]
    pub fn parts(&self, proof: &[u8]) -> Result<Parts<S, EF, I::Proof>, DecodeError> {
        let p = self.decode(proof)?;
        let mut caps = vec![p.round1_cap];
        caps.extend(p.aux_cap);
        caps.push(p.quotient_cap);
        let start = self.program.prep().width;
        let main_at_zeta = p.values[start..start + self.program.main_width()].to_vec();
        Ok(Parts {
            caps,
            zeta_values: p.values,
            main_at_zeta,
            prep: p.prep_open,
            round1: p.round1_open,
            aux: p.aux_open,
            quotient: p.quotient_open,
            iopp: p.iopp,
        })
    }
}
