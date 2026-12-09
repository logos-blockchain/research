//! Soundness, grinding, quantum and zero-knowledge calculator of prover A
//! (Plonky3's batch STARK with the hiding FRI PCS, unpatched, in zero
//! knowledge).
//!
//! Every figure comes from the configuration and the instance shape: no bit
//! count is entered by hand.
//!
//! - **Soundness** ([`assess`]): three regimes ([`Regime`]), each the minimum
//!   over labelled round-by-round terms `−log2 ε_r + g_r` (security review §4,
//!   S6): constraint combination (ALI, no grinding site), DEEP (`ood`), the
//!   opening batch (`batch`), each FRI fold round (`commit`), the queries
//!   (`query`), LogUp (`lookup`), and the hash term. The term formulas are
//!   Plonky3's own (`p3-security` at the pinned revision); this crate adds
//!   what it lacks (security review §6C):
//!   - `log2 |F|` is floored ([`Extension::modulus_bits`]: GL² is 127);
//!   - the hash term is derived from the proof-hash configuration
//!     ([`HashConfig`]), never taken as an input;
//!   - the multi-height penalty `log2(a/(a−1))` on the fold term when the FRI
//!     inputs have several heights (security review S9);
//!   - batching with the powers of one challenge, as Plonky3 batches both the
//!     constraints and the openings (S10): the formulas charge `C` and `N − 1`;
//!   - the ZK-randomized shape: the committed height `2h`, the doubled
//!     quotient chunks and the random codewords in the batch (S11);
//!   - the LogUp term charged `×L` in the proven Johnson regime, like ALI and
//!     DEEP;
//!   - the quantum estimate ([`quantum`]) and the zero-knowledge terms ([`zk`]).
//! - **Tuning** ([`tune`]): the fewest queries, then the least grinding work,
//!   that reach 128 bits in a regime, confirmed by [`assess`], or
//!   [`Tuned::Infeasible`].
//! - **Size** ([`size::size`]): the expected bytes of a serialized proof.
//!
//! The calculator fails closed: a configuration below 128 bits is reported as
//! failing whatever the margin (no bit count is rounded up), and an unknown
//! field or extension, a hash configuration without a derivable hash term or
//! an unbuildable FRI shape is an [`Error`].

pub mod hash;
mod instance;
pub mod quantum;
pub mod regimes;
pub mod size;
pub mod zk;

pub use hash::{HashConfig, HashTerm};
pub use instance::{Columns, Instance, LogUp};
pub use p3_security::logup::LOGUP_LABEL;
pub use p3_security::report::{
    ALI_LABEL, BATCH_LABEL, COLLISION_LABEL, DEEP_LABEL, LDT_COMMIT_LABEL, LDT_QUERY_LABEL,
};
pub use quantum::QUANTUM_LABEL;
pub use regimes::{Report, Term, TuneTarget, Tuned, assess, tune};
pub use zk::{ZkShape, ZkTerms};

use p3_security::fri::FriRegime;
use p3_security::grinding::{GrindingBudget, GrindingMismatch, GrindingSites, RecordedGrind};
use pq_prover::ZkParams;

/// The classical security level every configuration must reach.
pub const TARGET_BITS: f64 = 128.0;

/// Why the calculator gives no figure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// A base field other than Goldilocks and KoalaBear.
    UnknownField {
        /// Its order.
        order: u64,
    },
    /// An extension Plonky3 does not provide at the pinned revision for this
    /// field.
    UnknownExtension {
        /// The base field.
        field: BaseField,
        /// The degree asked for.
        degree: usize,
    },
    /// The hash configuration gives no hash term (the reason).
    NoHashTerm(&'static str),
    /// The FRI shape or the instance cannot be proven as given (the reason).
    InvalidShape(String),
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnknownField { order } => write!(f, "unknown base field of order {order}"),
            Self::UnknownExtension { field, degree } => {
                write!(f, "no degree-{degree} extension of {field:?} in Plonky3")
            }
            Self::NoHashTerm(why) => write!(f, "no hash term: {why}"),
            Self::InvalidShape(why) => write!(f, "invalid shape: {why}"),
        }
    }
}

impl std::error::Error for Error {}

/// The base fields of the suites.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BaseField {
    /// `p = 2^64 − 2^32 + 1`.
    Goldilocks,
    /// `p = 2^31 − 2^24 + 1`.
    KoalaBear,
}

impl BaseField {
    /// The order `p`.
    pub const fn order(self) -> u64 {
        match self {
            Self::Goldilocks => 0xFFFF_FFFF_0000_0001,
            Self::KoalaBear => 0x7F00_0001,
        }
    }

    /// The field of order `order`.
    pub const fn from_order(order: u64) -> Result<Self, Error> {
        match order {
            0xFFFF_FFFF_0000_0001 => Ok(Self::Goldilocks),
            0x7F00_0001 => Ok(Self::KoalaBear),
            _ => Err(Error::UnknownField { order }),
        }
    }

    /// `log2 p`, exact.
    pub fn log2_order(self) -> f64 {
        (self.order() as f64).log2()
    }

    /// Bytes of one element in a serialized proof (Plonky3's fixed-width
    /// binary encoding: 8 on Goldilocks, 4 on KoalaBear).
    pub const fn element_bytes(self) -> usize {
        match self {
            Self::Goldilocks => 8,
            Self::KoalaBear => 4,
        }
    }

    /// The largest proof-of-work difficulty the challenger supports: one base
    /// element as the witness and `2^g < p` (63 on Goldilocks, 30 on
    /// KoalaBear).
    pub const fn max_pow_bits(self) -> usize {
        match self {
            Self::Goldilocks => 63,
            Self::KoalaBear => 30,
        }
    }
}

/// The challenge field: an extension of degree `degree` of `field`, one of
/// those Plonky3 provides at the pinned revision (GL², GL³, GL⁵, KB⁴, KB⁵,
/// KB⁸). GL² and KB⁴ exist only to fail (security review §4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Extension {
    /// The base field.
    pub field: BaseField,
    /// The degree over it.
    pub degree: usize,
}

impl Extension {
    /// Goldilocks², below 128 bits.
    pub const GL2: Self = Self::known(BaseField::Goldilocks, 2);
    /// Goldilocks³ (trinomial).
    pub const GL3: Self = Self::known(BaseField::Goldilocks, 3);
    /// Goldilocks⁵.
    pub const GL5: Self = Self::known(BaseField::Goldilocks, 5);
    /// KoalaBear⁴, below 128 bits.
    pub const KB4: Self = Self::known(BaseField::KoalaBear, 4);
    /// KoalaBear⁵ (trinomial).
    pub const KB5: Self = Self::known(BaseField::KoalaBear, 5);
    /// KoalaBear⁸.
    pub const KB8: Self = Self::known(BaseField::KoalaBear, 8);

    const fn known(field: BaseField, degree: usize) -> Self {
        Self { field, degree }
    }

    /// The degree-`degree` extension of `field`, if Plonky3 provides it.
    pub const fn new(field: BaseField, degree: usize) -> Result<Self, Error> {
        match (field, degree) {
            (BaseField::Goldilocks, 2 | 3 | 5) | (BaseField::KoalaBear, 4 | 5 | 8) => {
                Ok(Self { field, degree })
            }
            _ => Err(Error::UnknownExtension { field, degree }),
        }
    }

    /// The degree-`degree` extension of the base field of order `order` (for
    /// a challenge type: `PrimeField64::ORDER_U64` of its base field and its
    /// `BasedVectorSpace::DIMENSION`).
    pub fn of(order: u64, degree: usize) -> Result<Self, Error> {
        Self::new(BaseField::from_order(order)?, degree)
    }

    /// `log2 |F|`, exact.
    pub fn exact_bits(self) -> f64 {
        self.degree as f64 * self.field.log2_order()
    }

    /// `⌊log2 |F|⌋`, the field size every soundness term uses (GL² is 127,
    /// not 128).
    pub fn modulus_bits(self) -> usize {
        self.exact_bits().floor() as usize
    }

    /// The degree of the largest proper subfield over the base field: the
    /// largest proper divisor of the degree (1 for a prime degree).
    pub fn largest_proper_subfield(self) -> usize {
        (1..self.degree)
            .rev()
            .find(|d| self.degree.is_multiple_of(*d))
            .unwrap_or(1)
    }

    /// Bytes of one element in a serialized proof.
    pub const fn element_bytes(self) -> usize {
        self.degree * self.field.element_bytes()
    }
}

/// Proof-of-work bits at every grinding site of a batch-STARK proof
/// (security review §4.4). There is no site before the constraint challenge.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Grinding {
    /// Before the lookup challenges.
    pub lookup: usize,
    /// Before the out-of-domain point (DEEP).
    pub ood: usize,
    /// Before the opening-batch challenge.
    pub batch: usize,
    /// Before each FRI folding challenge (paid once per round).
    pub commit_per_round: usize,
    /// Before the FRI queries.
    pub query: usize,
}

impl Grinding {
    /// No grinding at any site.
    pub const NONE: Self = Self {
        lookup: 0,
        ood: 0,
        batch: 0,
        commit_per_round: 0,
        query: 0,
    };

    /// The largest difficulty of any site.
    pub fn max(self) -> usize {
        [
            self.lookup,
            self.ood,
            self.batch,
            self.commit_per_round,
            self.query,
        ]
        .into_iter()
        .max()
        .unwrap_or(0)
    }

    /// The honest prover's expected proof of work, in permutations: `2^g` per
    /// site with `g > 0`, the commit site once per fold round, the lookup site
    /// only when the instance has lookups.
    pub fn work(self, fold_rounds: usize, has_lookups: bool) -> f64 {
        let site = |g: usize| if g == 0 { 0.0 } else { (g as f64).exp2() };
        (if has_lookups { site(self.lookup) } else { 0.0 })
            + site(self.ood)
            + site(self.batch)
            + fold_rounds as f64 * site(self.commit_per_round)
            + site(self.query)
    }
}

impl Grinding {
    /// The difficulty `p3-security` credits at every site
    /// ([`GrindingBudget`]): the batch STARK's out-of-domain, batch and lookup
    /// sites, and FRI's commit (each round) and query sites.
    pub const fn budget(self) -> GrindingBudget {
        GrindingBudget::from_sites(&GrindingSites {
            out_of_domain: self.ood,
            batch_combination: self.batch,
            lookup_challenge: self.lookup,
        })
        .with_fri(&FriRegime {
            log_blowup: 0,
            num_queries: 0,
            log_final_poly_len: 0,
            max_log_arity: 0,
            commit_pow_bits: self.commit_per_round,
            query_pow_bits: self.query,
        })
    }

    /// Checks the difficulties prover A's transcripts demand (`recorded`,
    /// read from the batch STARK's, the FRI PCS's and FRI's interaction
    /// patterns) against the ones this report credits
    /// (`GrindingBudget::check`, security review S6).
    ///
    /// # Errors
    ///
    /// The first site where they disagree.
    pub fn check_transcript(self, recorded: &[RecordedGrind]) -> Result<(), GrindingMismatch> {
        self.budget().check(&TRANSCRIPT_PROTOCOLS, recorded)
    }
}

/// The transcripts of a prover-A proof, as they name themselves in their
/// seeds: the batch STARK, the FRI PCS it delegates the openings to, and FRI.
pub const TRANSCRIPT_PROTOCOLS: [&str; 3] = ["p3-batch-stark", "p3-fri-pcs", "p3-fri"];

/// The FRI shape of a configuration: what of Plonky3's `FriParameters` and
/// the Merkle cap the soundness and the size depend on, with every grinding
/// site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FriShape {
    /// `log2` of the blowup (`ρ = 2^−log_blowup`).
    pub log_blowup: usize,
    /// FRI queries.
    pub num_queries: usize,
    /// `log2` of the folding arity (Plonky3's `max_log_arity`; a round may
    /// fold by less to stop at the final polynomial).
    pub log_folding_factor: usize,
    /// `log2` of the final polynomial's length.
    pub log_final_poly_len: usize,
    /// Merkle cap height (clamped to each tree's height, as Plonky3 does).
    pub cap_height: usize,
    /// Proof-of-work bits per site.
    pub grinding: Grinding,
}

impl From<&ZkParams> for FriShape {
    fn from(p: &ZkParams) -> Self {
        Self {
            log_blowup: p.log_blowup,
            num_queries: p.num_queries,
            log_folding_factor: p.max_log_arity,
            log_final_poly_len: p.log_final_poly_len,
            cap_height: p.cap_height,
            grinding: Grinding {
                lookup: p.lookup_pow_bits,
                ood: p.ood_pow_bits,
                batch: p.batch_pow_bits,
                commit_per_round: p.commit_pow_bits,
                query: p.query_pow_bits,
            },
        }
    }
}

impl FriShape {
    /// The log-arity of every fold round, as Plonky3's FRI prover schedules
    /// them for one input of height `2^log_lde` (`p3_fri::fold_schedule`):
    /// down to `log_blowup + log_final_poly_len`, at most the folding arity
    /// per round.
    pub fn fold_schedule(&self, log_lde: usize) -> Vec<usize> {
        p3_fri::fold_schedule(
            &[log_lde],
            self.log_blowup + self.log_final_poly_len,
            self.log_folding_factor,
        )
    }

    /// Plonky3's preconditions on the shape for an instance whose committed
    /// height is `2^log_trace`, and the field's proof-of-work cap.
    pub(crate) fn validate(&self, log_trace: usize, field: BaseField) -> Result<(), Error> {
        let fail = |why: String| Err(Error::InvalidShape(why));
        if self.log_blowup == 0 {
            return fail("log_blowup must be at least 1".into());
        }
        if self.num_queries == 0 {
            return fail("at least one query".into());
        }
        if self.log_folding_factor == 0 {
            return fail("the folding arity must be at least 2".into());
        }
        if self.log_final_poly_len > 0 && log_trace <= self.log_final_poly_len {
            return fail(format!(
                "the committed height 2^{log_trace} must exceed the final polynomial 2^{}",
                self.log_final_poly_len
            ));
        }
        if self.grinding.max() > field.max_pow_bits() {
            return fail(format!(
                "{} grinding bits exceed {field:?}'s proof-of-work cap of {}",
                self.grinding.max(),
                field.max_pow_bits()
            ));
        }
        Ok(())
    }
}

/// The regimes of a report (security review §4.3, ruling D5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Regime {
    /// Proven, unique decoding (BCIKS20 only, peer-reviewed).
    ProvenUdr,
    /// Proven, Johnson bound at multiplicity `m` (DKT26, BCHKS25: preprints).
    ProvenJb,
    /// The random-words heuristic (DG25 §1.5): a heuristic, not a proof.
    Conjectured,
}

impl Regime {
    /// The three regimes, in report order.
    pub const ALL: [Self; 3] = [Self::ProvenUdr, Self::ProvenJb, Self::Conjectured];

    /// The label printed with a figure.
    pub const fn label(self) -> &'static str {
        match self {
            Self::ProvenUdr => "proven-UDR (BCIKS20 unique decoding)",
            Self::ProvenJb => {
                "proven-JB (DKT26 Thm 5.12, ePrint 2026/2056, preprint revised 2026-11-03; \
                 BCHKS25, ePrint 2025/2055, preprint)"
            }
            Self::Conjectured => {
                "conjectured (random-words heuristic, DG25 §1.5; no known attack, not a proof)"
            }
        }
    }
}
