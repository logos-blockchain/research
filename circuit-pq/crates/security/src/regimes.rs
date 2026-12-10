//! The three soundness regimes ([`assess`]) and the parameter search
//! ([`tune`]).
//!
//! Each regime is the minimum over labelled terms, every term `−log2 ε_r + g_r`
//! with the grinding `g_r` sited immediately before its challenge (security
//! review S6: grinding on one site does not help another), then the hash term.
//! The term formulas are `p3-security`'s at the pinned revision; the fold and
//! query phases are kept as two terms (their minimum is Plonky3's
//! low-degree-test term) so that each carries its own site.
//!
//! - **Proven-UDR**: list size 1; batch `(N − 1)·n/|F|`; fold
//!   `(a − 1)(n + 1)/|F|`; query `((1 + ρ⁺)/2)^q`.
//! - **Proven-JB** at multiplicity `m`: list size `L = (m + ½)/√ρ` on ALI, DEEP
//!   and LogUp; batch `(N − 1)·8n(m + ½)³/(3ρ⁻)/|F|`; fold DKT26's curve count;
//!   query `((1 + 1/2m)·√ρ)^q`. The report takes the `m ∈ [3, LDR_M_CAP]` of
//!   the best composite, as Plonky3's `proven_security_report` does.
//! - **Conjectured** (random words): list size 1; batch and fold at the
//!   unique-decoding counts; query `ρ + ρ·log2(e/ρ)/log2|F|` per query.
//!
//! The fold term loses `log2(a/(a − 1))` when the FRI inputs have several
//! heights (security review S9); the batch STARK commits every matrix of one
//! instance at one height, so the circuits pay nothing.

use p3_security::air::composition_error;
use p3_security::assumption::SecurityAssumption;
use p3_security::deep::deep_ali_error;
use p3_security::fri::{
    FriRegime, commit_phase_error_ldr_m, commit_phase_error_udr, conjectured_commit_phase_error,
    conjectured_error, query_phase_error,
};
use p3_security::logup::LOGUP_LABEL;
use p3_security::logup::{LogUpAir, fingerprint_error};
use p3_security::proximity::{
    LDR_M_CAP, alpha_ldr_m, alpha_udr, compute_upper_m, gamma_ldr_m, list_size_ldr_m,
};
use p3_security::report::{
    ALI_LABEL, BATCH_LABEL, COLLISION_LABEL, DEEP_LABEL, LDT_COMMIT_LABEL, LDT_QUERY_LABEL,
};
use p3_security::shape::{InstanceShape, StarkAirParams};

use crate::hash::{HashConfig, HashTerm};
use crate::zk::{self, ZkShape, ZkTerms};
use crate::{Error, Extension, FriShape, Grinding, Instance, Regime, TARGET_BITS, quantum};

/// Label of the proven-JB regime's only term when no multiplicity `m` is
/// admissible for the instance.
pub const NO_ADMISSIBLE_M_LABEL: &str = "no-admissible-m";

/// One labelled term of a regime.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Term {
    /// `p3-security`'s label (`air-composition`, `deep-ali`,
    /// `batch-combination`, `ldt-commit-phase`, `ldt-query-phase`,
    /// `logup-fingerprint`, `commitment-collision`).
    pub label: &'static str,
    /// `−log2 ε + g`, the grinding included.
    pub bits: f64,
    /// The grinding bits included in `bits`.
    pub grinding: usize,
}

/// The assessment of one configuration in one regime.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    /// The regime.
    pub regime: Regime,
    /// Attained bits: the minimum over [`Self::terms`], the hash term included.
    pub bits: f64,
    /// The label of the binding term.
    pub binding_term: &'static str,
    /// Every term.
    pub terms: Vec<Term>,
    /// The Johnson multiplicity `m` the report is evaluated at (proven-JB
    /// only).
    pub m: Option<usize>,
    /// The grinding bits per site of the configuration.
    pub per_site: Grinding,
    /// The quantum estimate ([`quantum::QUANTUM_LABEL`]); reported, not
    /// binding.
    pub quantum_bits: f64,
    /// The zero-knowledge terms (the same in every regime).
    pub zk: ZkTerms,
    /// `bits ≥ 128`, never rounded.
    pub passes_128: bool,
}

impl Report {
    /// The minimum over the terms other than the hash term.
    pub fn algebraic_bits(&self) -> f64 {
        self.terms
            .iter()
            .filter(|t| t.label != COLLISION_LABEL)
            .map(|t| t.bits)
            .fold(f64::INFINITY, f64::min)
    }

    fn new(
        regime: Regime,
        terms: Vec<Term>,
        m: Option<usize>,
        per_site: Grinding,
        hash: &HashTerm,
        zk: &ZkTerms,
    ) -> Self {
        let mut terms = terms;
        let quantum_bits = quantum::quantum_bits(terms.iter().map(|t| t.bits), hash);
        terms.push(Term {
            label: COLLISION_LABEL,
            bits: hash.bits,
            grinding: 0,
        });
        let binding = terms
            .iter()
            .copied()
            .reduce(|a, b| if b.bits < a.bits { b } else { a })
            .expect("the hash term at least");
        Self {
            regime,
            bits: binding.bits,
            binding_term: binding.label,
            terms,
            m,
            per_site,
            quantum_bits,
            zk: zk.clone(),
            passes_128: binding.bits >= TARGET_BITS,
        }
    }
}

/// One instance and FRI shape in `p3-security`'s types.
#[derive(Clone)]
struct Ctx {
    air: StarkAirParams,
    shape: InstanceShape,
    fri: FriRegime,
    grinding: Grinding,
    logup: Option<LogUpAir>,
    /// The S9 multi-height penalty on the fold term, in bits.
    s9: f64,
}

impl Ctx {
    fn new(instance: &Instance, fri: &FriShape, ext: Extension, zk: &ZkShape) -> Self {
        let s9 = if instance.multi_height() {
            let a = (fri.log_folding_factor as f64).exp2();
            (a / (a - 1.0)).log2()
        } else {
            0.0
        };
        Self {
            air: StarkAirParams {
                num_constraints: instance.n_constraints,
                max_constraint_degree: instance.degree,
                num_quotient_chunks: instance.quotient_chunks,
                max_combo: instance.opening_points,
            },
            shape: InstanceShape {
                log_trace_length: instance.log_trace,
                modulus_bits: ext.modulus_bits(),
                // Unused by the terms below: the hash term is our own.
                collision_resistance: 0,
                num_batched_functions: instance.n_batched(ext.degree, zk.num_random_codewords),
            },
            fri: FriRegime {
                log_blowup: fri.log_blowup,
                num_queries: fri.num_queries,
                log_final_poly_len: fri.log_final_poly_len,
                max_log_arity: fri.log_folding_factor,
                commit_pow_bits: fri.grinding.commit_per_round,
                query_pow_bits: fri.grinding.query,
            },
            grinding: fri.grinding,
            logup: instance.lookups.map(|l| LogUpAir {
                num_interactions: l.interactions,
                num_interactions_per_proof: 0,
                max_message_width: l.max_message_width,
            }),
            s9,
        }
    }

    /// The admissible Johnson multiplicities, as Plonky3's `ldr_candidates`.
    fn jb_candidates(&self) -> core::ops::RangeInclusive<usize> {
        let upper = compute_upper_m(1usize << self.shape.log_trace_length, self.air.max_combo)
            .min(LDR_M_CAP);
        3..=upper
    }

    /// Whether the low-degree test's precondition fails (Plonky3's
    /// `proven_error_udr` / `proven_error_ldr_m` then give 0 bits).
    fn ldt_degenerate(&self, agreement: f64) -> bool {
        let lt = self.shape.log_trace_length;
        if self.fri.log_blowup == 0 || lt == 0 || self.shape.modulus_bits == 0 {
            return true;
        }
        let lde = ((lt + self.fri.log_blowup) as f64).exp2();
        let k = (lt as f64).exp2();
        k + self.air.max_combo as f64 >= agreement * lde
    }

    /// The round terms of `regime` (at multiplicity `m` for proven-JB).
    fn terms(&self, regime: Regime, m: Option<usize>) -> Vec<Term> {
        let g = self.grinding;
        let lt = self.shape.log_trace_length;
        let lb = self.fri.log_blowup;
        let bits = self.shape.modulus_bits;
        let n = self.shape.num_batched_functions;
        let list = match (regime, m) {
            (Regime::ProvenJb, Some(m)) => list_size_ldr_m(lb, m),
            _ => 1.0,
        };
        let mut terms = vec![
            Term {
                label: ALI_LABEL,
                bits: composition_error(self.air.num_constraints, list, bits).bits(),
                grinding: 0,
            },
            Term {
                label: DEEP_LABEL,
                bits: deep_ali_error(&self.air, &self.shape, list).bits() + g.ood as f64,
                grinding: g.ood,
            },
        ];
        if n >= 2 {
            let batch = match (regime, m) {
                (Regime::ProvenJb, Some(m)) => {
                    SecurityAssumption::prox_gaps_error_jb_at_m(lt, lb, bits, n, m)
                }
                _ => SecurityAssumption::UniqueDecoding.prox_gaps_error(lt, lb, bits, n),
            };
            terms.push(Term {
                label: BATCH_LABEL,
                bits: batch.max(0.0) + g.batch as f64,
                grinding: g.batch,
            });
        }
        let (commit, query) = match (regime, m) {
            (Regime::Conjectured, _) => (
                conjectured_commit_phase_error(&self.fri, &self.shape).map(|b| b.bits()),
                conjectured_error(&self.fri, &self.shape).bits(),
            ),
            (Regime::ProvenUdr, _) => {
                let alpha = alpha_udr(lt, lb, self.air.max_combo);
                if self.ldt_degenerate(alpha) {
                    (Some(0.0), 0.0)
                } else {
                    (
                        commit_phase_error_udr(&self.fri, &self.shape).map(|b| b.bits()),
                        query_phase_error(alpha, self.fri.num_queries, self.fri.query_pow_bits)
                            .bits(),
                    )
                }
            }
            (Regime::ProvenJb, m) => {
                let m = m.expect("proven-JB terms at a multiplicity");
                let alpha = alpha_ldr_m(lb, m);
                let gamma = gamma_ldr_m(lb, m);
                if alpha >= 1.0 || gamma <= 0.0 || self.ldt_degenerate(1.0 - gamma) {
                    (Some(0.0), 0.0)
                } else {
                    (
                        commit_phase_error_ldr_m(&self.fri, &self.shape, m).map(|b| b.bits()),
                        query_phase_error(alpha, self.fri.num_queries, self.fri.query_pow_bits)
                            .bits(),
                    )
                }
            }
        };
        if let Some(commit) = commit {
            terms.push(Term {
                label: LDT_COMMIT_LABEL,
                bits: (commit - self.s9).max(0.0),
                grinding: g.commit_per_round,
            });
        }
        terms.push(Term {
            label: LDT_QUERY_LABEL,
            bits: query,
            grinding: g.query,
        });
        if let Some(logup) = &self.logup {
            let fingerprint = fingerprint_error(logup, &self.shape).bits() - list.log2();
            terms.push(Term {
                label: LOGUP_LABEL,
                bits: fingerprint.max(0.0) + g.lookup as f64,
                grinding: g.lookup,
            });
        }
        terms
    }
}

fn min_bits(terms: &[Term]) -> f64 {
    terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min)
}

/// Assesses one configuration: a [`Report`] per regime, in
/// [`Regime::ALL`]'s order.
///
/// `instance` is the ZK-randomized shape, `fri` the FRI shape and every
/// grinding site, `ext` the challenge field, `hash` the proof-hash
/// configuration (the hash term is derived from it), `zk` the salts, random
/// codewords and whether the prover rejects the bad `α`, `ζ`.
///
/// # Errors
///
/// [`Error::NoHashTerm`] when the hash configuration has none (or is over
/// another field than `ext`), [`Error::InvalidShape`] for a FRI shape Plonky3
/// refuses or grinding above the field's proof-of-work cap.
pub fn assess(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<Vec<Report>, Error> {
    let (hash_term, zk_terms) = validate(instance, fri, ext, hash, zk)?;
    let ctx = Ctx::new(instance, fri, ext, zk);
    Ok(Regime::ALL
        .into_iter()
        .map(|regime| match regime {
            Regime::ProvenJb => {
                let best = ctx
                    .jb_candidates()
                    .map(|m| (m, ctx.terms(regime, Some(m))))
                    .reduce(|a, b| {
                        if min_bits(&b.1) >= min_bits(&a.1) {
                            b
                        } else {
                            a
                        }
                    });
                match best {
                    Some((m, terms)) => {
                        Report::new(regime, terms, Some(m), fri.grinding, &hash_term, &zk_terms)
                    }
                    None => Report::new(
                        regime,
                        vec![Term {
                            label: NO_ADMISSIBLE_M_LABEL,
                            bits: 0.0,
                            grinding: 0,
                        }],
                        None,
                        fri.grinding,
                        &hash_term,
                        &zk_terms,
                    ),
                }
            }
            _ => Report::new(
                regime,
                ctx.terms(regime, None),
                None,
                fri.grinding,
                &hash_term,
                &zk_terms,
            ),
        })
        .collect())
}

/// The checks every figure of `pq-security` runs first ([`assess`] and
/// [`crate::size`] alike): the hash term, the hash over the extension's
/// field, the instance, the FRI shape, the ZK shape (salts, random
/// codewords). Returns the hash and ZK terms.
pub(crate) fn validate(
    instance: &Instance,
    fri: &FriShape,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<(HashTerm, ZkTerms), Error> {
    let hash_term = hash.hash_term()?;
    if hash.field != ext.field {
        return Err(Error::NoHashTerm(
            "the hash configuration is over another field",
        ));
    }
    validate_instance(instance)?;
    fri.validate(instance.log_trace, ext.field)?;
    let zk_terms = zk::terms(instance, fri, ext, zk)?;
    Ok((hash_term, zk_terms))
}

fn validate_instance(instance: &Instance) -> Result<(), Error> {
    let fail = |why: &str| Err(Error::InvalidShape(why.into()));
    if instance.n_constraints == 0 || instance.degree == 0 {
        return fail("an instance without constraints");
    }
    if !instance.quotient_chunks.is_power_of_two() {
        return fail("the quotient chunk count must be a power of two");
    }
    if instance.opening_points == 0 || instance.heights.is_empty() {
        return fail("an instance without opening points or heights");
    }
    if instance.log_trace >= 48 {
        return fail("trace height beyond the calculator's range");
    }
    Ok(())
}

/// What [`tune`] searches over: the regime and the FRI shape but the queries
/// and the grinding, the query proof of work (an axis, security review S6)
/// and the largest grinding any other site may take.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TuneTarget {
    /// The regime that must reach 128 bits.
    pub regime: Regime,
    /// `log2` of the blowup.
    pub log_blowup: usize,
    /// `log2` of the folding arity.
    pub log_folding_factor: usize,
    /// `log2` of the final polynomial's length.
    pub log_final_poly_len: usize,
    /// Merkle cap height.
    pub cap_height: usize,
    /// Query proof-of-work bits.
    pub query_pow: usize,
    /// The most grinding bits any other site may take (also capped by the
    /// field's proof-of-work limit).
    pub max_grinding: usize,
}

/// The outcome of [`tune`].
#[derive(Clone, Debug, PartialEq)]
pub enum Tuned {
    /// The fewest queries, then the least proof-of-work, reaching 128 bits in
    /// the target regime; `report` is [`assess`]'s for it.
    Feasible {
        /// The configuration.
        fri: FriShape,
        /// Its report in the target regime.
        report: Box<Report>,
    },
    /// No query count and grinding within the cap reaches 128 bits.
    Infeasible {
        /// Why.
        reason: String,
    },
}

/// The fewest queries reaching 128 bits in `target.regime`, then the least
/// honest proof-of-work work ([`Grinding::work`]), with every site other than
/// the queries ground to its minimum (security review §4.4, S6); confirmed by
/// [`assess`].
///
/// In proven-JB every admissible multiplicity `m ∈ [3, LDR_M_CAP]` is tried.
/// This is one query below security review §4.3's proven-JB column for GL³ /
/// GL⁵ / KB⁸ (75 instead of 76 at ρ = 1/8, query PoW 16): the review's driver
/// reused the `m` of the g = 0 minimum at every g.
///
/// # Errors
///
/// As [`assess`].
pub fn tune(
    instance: &Instance,
    target: &TuneTarget,
    ext: Extension,
    hash: &HashConfig,
    zk: &ZkShape,
) -> Result<Tuned, Error> {
    let hash_term = hash.hash_term()?;
    let mut fri = FriShape {
        log_blowup: target.log_blowup,
        num_queries: 1,
        log_folding_factor: target.log_folding_factor,
        log_final_poly_len: target.log_final_poly_len,
        cap_height: target.cap_height,
        grinding: Grinding {
            query: target.query_pow,
            ..Grinding::NONE
        },
    };
    // Validates everything once, before searching.
    assess(instance, &fri, ext, hash, zk)?;
    let infeasible = |reason: String| Ok(Tuned::Infeasible { reason });
    if hash_term.bits < TARGET_BITS {
        return infeasible(format!(
            "the hash term is {:.2} bits ({})",
            hash_term.bits, hash_term.binding
        ));
    }
    let cap = target.max_grinding.min(ext.field.max_pow_bits());
    let ctx = Ctx::new(instance, &fri, ext, zk);
    let rounds = fri.fold_schedule(instance.log_trace + fri.log_blowup).len();
    let candidates: Vec<Option<usize>> = match target.regime {
        Regime::ProvenJb => ctx.jb_candidates().map(Some).collect(),
        _ => vec![None],
    };
    if candidates.is_empty() {
        return infeasible("no admissible Johnson multiplicity".into());
    }
    let mut best: Option<(usize, f64, Grinding)> = None;
    let mut last_reason = String::new();
    for m in candidates {
        match tune_at(&ctx, target, m, cap) {
            Ok((queries, grinding)) => {
                let work = grinding.work(rounds, instance.lookups.is_some());
                let better = best
                    .as_ref()
                    .is_none_or(|&(q, w, _)| queries < q || (queries == q && work < w));
                if better {
                    best = Some((queries, work, grinding));
                }
            }
            Err(reason) => last_reason = reason,
        }
    }
    let Some((queries, _, grinding)) = best else {
        return infeasible(last_reason);
    };
    fri.num_queries = queries;
    fri.grinding = grinding;
    let report = assess(instance, &fri, ext, hash, zk)?
        .into_iter()
        .find(|r| r.regime == target.regime)
        .expect("a report per regime");
    if !report.passes_128 {
        return infeasible(format!(
            "the tuned configuration does not confirm: {:.4} bits ({})",
            report.bits, report.binding_term
        ));
    }
    Ok(Tuned::Feasible {
        fri,
        report: Box::new(report),
    })
}

/// The fewest queries and the least grinding per site at multiplicity `m`.
fn tune_at(
    ctx: &Ctx,
    target: &TuneTarget,
    m: Option<usize>,
    cap: usize,
) -> Result<(usize, Grinding), String> {
    let need = |bits: f64, label: &str| -> Result<usize, String> {
        let short = TARGET_BITS - bits;
        if short <= 0.0 {
            return Ok(0);
        }
        let g = short.ceil() as usize;
        if g > cap {
            Err(format!("{label} needs {g} bits of grinding, above {cap}"))
        } else {
            Ok(g)
        }
    };
    let mut grinding = Grinding {
        query: target.query_pow,
        ..Grinding::NONE
    };
    for t in ctx.terms(target.regime, m) {
        match t.label {
            ALI_LABEL if t.bits < TARGET_BITS => {
                return Err(format!(
                    "the constraint combination has {:.2} bits and no grinding site",
                    t.bits
                ));
            }
            DEEP_LABEL => grinding.ood = need(t.bits, t.label)?,
            BATCH_LABEL => grinding.batch = need(t.bits, t.label)?,
            LDT_COMMIT_LABEL => grinding.commit_per_round = need(t.bits, t.label)?,
            LOGUP_LABEL => grinding.lookup = need(t.bits, t.label)?,
            _ => {}
        }
    }
    // Bits per query: the query term at one query, less its grinding.
    let per_query = ctx
        .terms(target.regime, m)
        .iter()
        .find(|t| t.label == LDT_QUERY_LABEL)
        .map_or(0.0, |t| t.bits - target.query_pow as f64);
    if per_query <= 0.0 {
        return Err("the queries add no soundness".into());
    }
    let mut queries =
        (((TARGET_BITS - target.query_pow as f64) / per_query).ceil() as usize).max(1);
    // Never short of 128 by a rounding error of the division.
    let query_bits = |q: usize| -> f64 {
        let mut c = ctx.clone();
        c.fri.num_queries = q;
        c.terms(target.regime, m)
            .iter()
            .find(|t| t.label == LDT_QUERY_LABEL)
            .map_or(0.0, |t| t.bits)
    };
    while query_bits(queries) < TARGET_BITS {
        queries += 1;
    }
    Ok((queries, grinding))
}
