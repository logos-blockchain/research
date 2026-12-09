//! The calculator against the security review's parameter targets (§4.2–§4.6),
//! Plonky3's own composite reports, and the zero-knowledge target D4.
//!
//! The reference instance of review §4.1: trace 2^16, 512 batched codewords,
//! 1024 constraints, degree 3 (8 quotient chunks with ZK), two opening points,
//! one committed height, FRI arity 2.

use p3_field::PrimeField64;
use p3_security::fri::FriRegime;
use p3_security::grinding::GrindingSites;
use p3_security::report::COLLISION_LABEL;
use p3_security::shape::{InstanceShape, StarkAirParams};
use p3_security::stark::{conjectured_security_report, proven_security_report};
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::retry::MAX_ATTEMPTS;
use pq_prover::{ZkParams, salt_elems};
use pq_security::{
    ALI_LABEL, BaseField, Columns, Error, Extension, FriShape, Grinding, HashConfig, Instance,
    QUANTUM_LABEL, Regime, Report, TuneTarget, Tuned, ZkShape, assess, quantum, tune, zk,
};

const EXTENSIONS: [Extension; 4] = [
    Extension::GL3,
    Extension::GL5,
    Extension::KB5,
    Extension::KB8,
];

/// Two bit counts equal up to floating-point rounding.
fn close(a: f64, b: f64) -> bool {
    (a - b).abs() < 1e-9
}

/// Review §4.1's reference instance at trace `2^log_trace`.
fn reference(log_trace: usize) -> Instance {
    Instance {
        log_trace,
        n_constraints: 1024,
        degree: 3,
        quotient_chunks: 8,
        opening_points: 2,
        heights: vec![log_trace],
        lookups: None,
        columns: Columns::Batched(512),
    }
}

/// The design hash configuration of a field.
fn design_hash(ext: Extension) -> HashConfig {
    match ext.field {
        BaseField::Goldilocks => HashConfig::of_suite::<GlP2>(),
        BaseField::KoalaBear => HashConfig::of_suite::<KbP2>(),
    }
}

fn zk_shape(ext: Extension) -> ZkShape {
    ZkShape {
        salt_elems: match ext.field {
            BaseField::Goldilocks => 3,
            BaseField::KoalaBear => 5,
        },
        num_random_codewords: ext.degree,
        retry_mitigated: true,
    }
}

fn fri(log_blowup: usize, num_queries: usize, grinding: Grinding) -> FriShape {
    FriShape {
        log_blowup,
        num_queries,
        log_folding_factor: 1,
        log_final_poly_len: 0,
        cap_height: 0,
        grinding,
    }
}

fn query_only(query: usize) -> Grinding {
    Grinding {
        query,
        ..Grinding::NONE
    }
}

fn report(reports: &[Report], regime: Regime) -> &Report {
    reports
        .iter()
        .find(|r| r.regime == regime)
        .expect("one report per regime")
}

fn target(regime: Regime, log_blowup: usize, query_pow: usize, max_grinding: usize) -> TuneTarget {
    TuneTarget {
        regime,
        log_blowup,
        log_folding_factor: 1,
        log_final_poly_len: 0,
        cap_height: 0,
        query_pow,
        max_grinding,
    }
}

fn tuned(instance: &Instance, t: TuneTarget, ext: Extension) -> (FriShape, Report) {
    match tune(instance, &t, ext, &design_hash(ext), &zk_shape(ext)).expect("tune") {
        Tuned::Feasible { fri, report } => (fri, *report),
        Tuned::Infeasible { reason } => panic!("{ext:?} {t:?} infeasible: {reason}"),
    }
}

// ---------------------------------------------------------------------------
// Review §4.3: queries per blowup.

/// ρ = 1/8, query PoW 16 at trace 2^16: conjectured 38, proven-UDR 135,
/// proven-JB 75 (GL³ / GL⁵ / KB⁸) and 80 (KB⁵, with batch 16 and commit 7).
///
/// The review prints 76 for GL³ / GL⁵ / KB⁸: its driver kept the smallest `m`
/// reaching the g = 0 minimum (m = 62) and reused it at g = 16. The true
/// minimum over every admissible `m` is one query lower (Plonky3's composite:
/// 128.45 bits at 75 queries, m = 1000); 76 passes as well.
#[test]
fn queries_at_rho_one_eighth() {
    let inst = reference(16);
    for ext in EXTENSIONS {
        let (f, r) = tuned(&inst, target(Regime::Conjectured, 3, 16, 16), ext);
        assert_eq!(f.num_queries, 38, "{ext:?} conjectured");
        assert!(r.passes_128);
        let (f, r) = tuned(&inst, target(Regime::ProvenUdr, 3, 16, 16), ext);
        assert_eq!(f.num_queries, 135, "{ext:?} UDR");
        assert!(r.passes_128);
    }
    for ext in [Extension::GL3, Extension::GL5, Extension::KB8] {
        let (f, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), ext);
        assert_eq!(f.num_queries, 75, "{ext:?} JB");
        assert_eq!(f.grinding, query_only(16), "{ext:?}: no other grinding");
        assert!(r.passes_128 && r.m.is_some());
        // The review's 76 passes too, and 74 does not.
        for (q, passes) in [(76, true), (74, false)] {
            let rs = assess(
                &inst,
                &fri(3, q, query_only(16)),
                ext,
                &design_hash(ext),
                &zk_shape(ext),
            )
            .expect("assess");
            assert_eq!(
                report(&rs, Regime::ProvenJb).passes_128,
                passes,
                "{ext:?} JB at {q}"
            );
        }
    }
    let (f, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), Extension::KB5);
    assert_eq!(f.num_queries, 80);
    assert_eq!(
        f.grinding,
        Grinding {
            batch: 16,
            commit_per_round: 7,
            query: 16,
            ..Grinding::NONE
        }
    );
    assert!(r.passes_128);
}

/// The rest of the §4.3 table, to ±1 query.
#[test]
fn queries_table_within_one() {
    let inst = reference(16);
    // (regime, query PoW, [ρ = 1/2, 1/4, 1/8, 1/16, 1/32]).
    let common: [(Regime, usize, [usize; 5]); 7] = [
        (Regime::Conjectured, 0, [131, 66, 44, 33, 26]),
        (Regime::Conjectured, 16, [115, 57, 38, 29, 23]),
        (Regime::Conjectured, 20, [111, 55, 37, 28, 22]),
        (Regime::Conjectured, 24, [107, 53, 36, 27, 22]),
        (Regime::ProvenUdr, 0, [309, 189, 155, 141, 134]),
        (Regime::ProvenUdr, 16, [270, 166, 135, 123, 118]),
        (Regime::ProvenUdr, 20, [261, 160, 131, 119, 114]),
    ];
    let jb: [(usize, [usize; 5]); 3] = [
        (0, [258, 129, 86, 65, 52]),
        (16, [226, 113, 76, 57, 46]),
        (20, [218, 109, 73, 55, 44]),
    ];
    let jb_kb5: [(usize, [usize; 5]); 3] = [
        (0, [274, 135, 91, 69, 57]),
        (16, [240, 118, 80, 61, 50]),
        (20, [231, 114, 77, 58, 48]),
    ];
    let check = |regime, g, row: [usize; 5], ext| {
        for (i, expected) in row.into_iter().enumerate() {
            let (f, _) = tuned(&inst, target(regime, i + 1, g, 16), ext);
            assert!(
                f.num_queries.abs_diff(expected) <= 1,
                "{ext:?} {regime:?} g={g} ρ=1/{}: {} vs {expected}",
                1 << (i + 1),
                f.num_queries
            );
        }
    };
    for ext in EXTENSIONS {
        for (regime, g, row) in common {
            check(regime, g, row, ext);
        }
    }
    for ext in [Extension::GL3, Extension::GL5, Extension::KB8] {
        for (g, row) in jb {
            check(Regime::ProvenJb, g, row, ext);
        }
    }
    for (g, row) in jb_kb5 {
        check(Regime::ProvenJb, g, row, Extension::KB5);
    }
}

// ---------------------------------------------------------------------------
// Review §4.5: the hash term, derived from the configuration.

#[test]
fn hash_terms() {
    // Birthday bound (log2 N + 1) / 2 on the digest and the capacities.
    let gl = HashConfig::of_suite::<GlP2>().hash_term().expect("GL");
    assert!(
        (gl.generic_bits - 128.5).abs() < 1e-6,
        "{}",
        gl.generic_bits
    );
    assert!(close(gl.bits, 128.0), "{}", gl.bits);
    assert_eq!(
        HashConfig::of_suite::<GlRpo>(),
        HashConfig::of_suite::<GlP2>()
    );
    let kb = HashConfig::of_suite::<KbP2>().hash_term().expect("KB");
    assert!(
        (kb.generic_bits - 139.949).abs() < 1e-3,
        "{}",
        kb.generic_bits
    );
    // The permutations' design level (128) caps the reported figure.
    assert!(close(kb.bits, 128.0), "{}", kb.bits);
    assert_eq!(
        HashConfig::of_suite::<KbRpo>(),
        HashConfig::of_suite::<KbP2>()
    );
    // Plonky3's KoalaBear example: digest 8, capacity 8, W = 2D.
    let p3 = HashConfig::plonky3_koalabear_example();
    let t = p3.hash_term().expect("p3 example");
    assert!((t.bits - 124.455).abs() < 1e-3, "{}", t.bits);
    assert!(t.bits < 128.0);
    let inst = reference(16);
    let reports = assess(
        &inst,
        &fri(3, 135, query_only(16)),
        Extension::KB8,
        &p3,
        &zk_shape(Extension::KB8),
    )
    .expect("assess");
    for r in &reports {
        assert!(!r.passes_128, "{:?}", r.regime);
        assert_eq!(r.binding_term, COLLISION_LABEL);
        assert!(close(r.bits, t.bits), "{} against {}", r.bits, t.bits);
    }
}

// ---------------------------------------------------------------------------
// Review §4.2: GL² and KB⁴ fail every regime on the ungrindable ALI term.

#[test]
fn small_extensions_fail_every_regime() {
    assert_eq!(Extension::GL2.modulus_bits(), 127);
    assert_eq!(Extension::KB4.modulus_bits(), 123);
    assert_eq!(Extension::GL3.modulus_bits(), 191);
    assert_eq!(Extension::KB5.modulus_bits(), 154);
    let inst = reference(16);
    // 30 bits on every grindable site (KoalaBear's cap).
    let g30 = Grinding {
        lookup: 30,
        ood: 30,
        batch: 30,
        commit_per_round: 30,
        query: 16,
    };
    for (ext, conjectured, proven) in [
        (Extension::GL2, 117.0, 113.33),
        (Extension::KB4, 113.0, 109.69),
    ] {
        let reports = assess(
            &inst,
            &fri(3, 76, g30),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        for r in &reports {
            assert!(!r.passes_128 && r.bits < 128.0, "{ext:?} {:?}", r.regime);
        }
        let c = report(&reports, Regime::Conjectured);
        assert_eq!(c.binding_term, ALI_LABEL);
        assert!((c.bits - conjectured).abs() < 1e-9, "{}", c.bits);
        let jb = report(&reports, Regime::ProvenJb);
        assert_eq!(jb.binding_term, ALI_LABEL);
        assert!((jb.bits - proven).abs() < 0.01, "{}", jb.bits);
        for regime in [Regime::Conjectured, Regime::ProvenUdr, Regime::ProvenJb] {
            let t = tune(
                &inst,
                &target(regime, 3, 16, 30),
                ext,
                &design_hash(ext),
                &zk_shape(ext),
            )
            .expect("tune");
            assert!(matches!(t, Tuned::Infeasible { .. }), "{ext:?} {regime:?}");
        }
    }
}

// ---------------------------------------------------------------------------
// Review §4.6: the quantum metric.

#[test]
fn quantum_example() {
    assert_eq!(
        QUANTUM_LABEL,
        "QROM-style estimate (CMS19 exponents, constants dropped; heuristic for \
         permutation-based hashing)"
    );
    // KB⁵, 112 algebraic + 16 grinding bits: 64, not the withdrawn 120.
    let kb = HashConfig::of_suite::<KbP2>().hash_term().expect("KB");
    let q = quantum::quantum_bits([112.0 + 16.0], &kb);
    assert!(close(q, 64.0), "{q}");
    // The hash terms do not bind: d/3 is 85.3 (GL) and 93.0 (KB).
    let gl = HashConfig::of_suite::<GlP2>().hash_term().expect("GL");
    assert!((gl.digest_bits / 3.0 - 85.33).abs() < 0.01);
    assert!((kb.digest_bits / 3.0 - 92.97).abs() < 0.01);
    // A 128-bit configuration is about 64 quantum bits.
    let inst = reference(16);
    let (_, r) = tuned(&inst, target(Regime::ProvenJb, 3, 16, 16), Extension::KB5);
    assert!(
        r.quantum_bits >= 64.0 && r.quantum_bits < 65.0,
        "{}",
        r.quantum_bits
    );
}

// ---------------------------------------------------------------------------
// Review §4.4: KB⁵ proven-JB, one configuration at two trace sizes.

#[test]
fn kb5_jb_is_not_rounded_up_at_2_20() {
    let g = Grinding {
        batch: 16,
        commit_per_round: 7,
        query: 16,
        ..Grinding::NONE
    };
    let ext = Extension::KB5;
    for (log_trace, expected, passes) in [(16, None, true), (20, Some(125.48), false)] {
        let reports = assess(
            &reference(log_trace),
            &fri(3, 80, g),
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("assess");
        let jb = report(&reports, Regime::ProvenJb);
        assert_eq!(jb.passes_128, passes, "2^{log_trace}: {}", jb.bits);
        assert!(jb.m.is_some(), "a proven-JB report states its m");
        if let Some(e) = expected {
            assert!((jb.bits - e).abs() < 0.005, "{}", jb.bits);
            assert!(jb.bits < 128.0);
        }
    }
    // Arity 16 at 2^16: 125.58 (review §4.4), the fold term charged at
    // `log2(a − 1)`.
    let arity16 = FriShape {
        log_folding_factor: 4,
        ..fri(3, 80, g)
    };
    let reports = assess(
        &reference(16),
        &arity16,
        ext,
        &design_hash(ext),
        &zk_shape(ext),
    )
    .expect("assess");
    let jb = report(&reports, Regime::ProvenJb);
    assert!((jb.bits - 125.58).abs() < 0.005, "{}", jb.bits);
    assert!(!jb.passes_128);
}

// ---------------------------------------------------------------------------
// Our own terms: the multi-height penalty (S9) and LogUp's list size.

fn term(r: &Report, label: &str) -> f64 {
    r.terms
        .iter()
        .find(|t| t.label == label)
        .unwrap_or_else(|| panic!("no {label} term"))
        .bits
}

#[test]
fn multi_height_penalty() {
    let ext = Extension::GL3;
    for (log_arity, penalty) in [(1, 1.0), (2, (4.0f64 / 3.0).log2())] {
        let f = FriShape {
            log_folding_factor: log_arity,
            ..fri(3, 76, query_only(16))
        };
        let one = assess(&reference(16), &f, ext, &design_hash(ext), &zk_shape(ext)).expect("one");
        let two = assess(
            &Instance {
                heights: vec![16, 15],
                ..reference(16)
            },
            &f,
            ext,
            &design_hash(ext),
            &zk_shape(ext),
        )
        .expect("two");
        for regime in Regime::ALL {
            let a = term(report(&one, regime), pq_security::LDT_COMMIT_LABEL);
            let b = term(report(&two, regime), pq_security::LDT_COMMIT_LABEL);
            assert!(
                (a - b - penalty).abs() < 1e-9,
                "{regime:?} arity 2^{log_arity}: {a} {b}"
            );
        }
    }
}

#[test]
fn logup_is_charged_the_list_size_in_jb() {
    let ext = Extension::KB5;
    let inst = Instance {
        lookups: Some(pq_security::LogUp {
            columns: 4,
            interactions: 81,
            max_message_width: 2,
        }),
        ..reference(14)
    };
    let f = fri(
        3,
        80,
        Grinding {
            lookup: 3,
            ..query_only(16)
        },
    );
    let reports = assess(&inst, &f, ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
    // N·(W + 2) = 81·2^14·4 denominators-times-width over a 154-bit field.
    let fingerprint = 154.0 - (81.0f64 * 16384.0 * 4.0).log2();
    let conj = term(
        report(&reports, Regime::Conjectured),
        pq_security::LOGUP_LABEL,
    );
    assert!((conj - fingerprint - 3.0).abs() < 1e-9, "{conj}");
    let jb = report(&reports, Regime::ProvenJb);
    let m = jb.m.expect("m") as f64;
    let list = (m + 0.5) * 8f64.sqrt();
    assert!((term(jb, pq_security::LOGUP_LABEL) - (fingerprint - list.log2() + 3.0)).abs() < 1e-9);
}

// ---------------------------------------------------------------------------
// Plonky3's own composites: the same bits on the reference instance.

#[test]
fn matches_plonky3_composites() {
    for log_trace in [10, 16, 20] {
        let inst = reference(log_trace);
        for ext in [
            Extension::GL3,
            Extension::KB5,
            Extension::KB8,
            Extension::GL2,
        ] {
            for (lb, q, g) in [
                (
                    3,
                    80,
                    Grinding {
                        batch: 16,
                        commit_per_round: 7,
                        query: 16,
                        ..Grinding::NONE
                    },
                ),
                (
                    1,
                    240,
                    Grinding {
                        ood: 3,
                        batch: 5,
                        query: 20,
                        ..Grinding::NONE
                    },
                ),
                (4, 40, query_only(16)),
            ] {
                let f = fri(lb, q, g);
                let reports =
                    assess(&inst, &f, ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
                let regime = FriRegime {
                    log_blowup: lb,
                    num_queries: q,
                    log_final_poly_len: 0,
                    max_log_arity: 1,
                    commit_pow_bits: g.commit_per_round,
                    query_pow_bits: g.query,
                };
                let air = StarkAirParams {
                    num_constraints: 1024,
                    max_constraint_degree: 3,
                    num_quotient_chunks: 8,
                    max_combo: 2,
                };
                let shape = InstanceShape {
                    log_trace_length: log_trace,
                    modulus_bits: ext.modulus_bits(),
                    collision_resistance: 10_000,
                    num_batched_functions: 512,
                };
                let sites = GrindingSites {
                    out_of_domain: g.ood,
                    batch_combination: g.batch,
                    lookup_challenge: 0,
                };
                let proven = proven_security_report(&regime, &air, &shape, &[], &sites);
                let conj = conjectured_security_report(&regime, &air, &shape, &[], &sites);
                let algebraic = |r: &Report| r.algebraic_bits();
                assert!(close(
                    algebraic(report(&reports, Regime::ProvenUdr)),
                    proven.udr.security_bits()
                ));
                assert!(close(
                    algebraic(report(&reports, Regime::ProvenJb)),
                    proven.ldr.as_ref().expect("ldr").security_bits()
                ));
                assert!(close(
                    algebraic(report(&reports, Regime::Conjectured)),
                    conj.security_bits()
                ));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// D4: salts s ≥ 128 + log2 L at the measured leaf count of a ZK PoL proof.

fn pol_instance<S: pq_air::AirSuite>() -> Instance {
    Instance::from_circuit(&pol_circuit::<S>(), true)
}

#[test]
fn salts_cover_the_leaf_count() {
    let baseline = |d| FriShape::from(&ZkParams::baseline(d));
    // Goldilocks: 3 elements pass (192 bits), 2 fail.
    let inst = pol_instance::<GlP2>();
    let f = baseline(3);
    assert_eq!(salt_elems::<GlP2>(), 3);
    let leaves = zk::log2_leaves(&inst, &f);
    assert!(leaves > 19.0 && leaves < 20.0, "{leaves}");
    for (salt, ok) in [(3, true), (2, false)] {
        let check = zk::salt_check(BaseField::Goldilocks, salt, leaves);
        assert_eq!(check.ok, ok, "GL {salt}: {check:?}");
    }
    // KoalaBear: 5 elements pass (154 bits), 4 fail.
    let inst = pol_instance::<KbP2>();
    let leaves = zk::log2_leaves(&inst, &baseline(5));
    assert_eq!(salt_elems::<KbP2>(), 5);
    for (salt, ok) in [(5, true), (4, false)] {
        let check = zk::salt_check(BaseField::KoalaBear, salt, leaves);
        assert_eq!(check.ok, ok, "KB {salt}: {check:?}");
    }
    // The terms of a whole assessment.
    let ext = Extension::KB5;
    let reports =
        assess(&inst, &baseline(5), ext, &design_hash(ext), &zk_shape(ext)).expect("assess");
    let z = &reports[0].zk;
    assert!(z.salts_ok && z.budget_ok && z.passes_128, "{z:?}");
    assert!((z.alpha_subfield - 4.0 * BaseField::KoalaBear.log2_order()).abs() < 1e-9);
    assert!(z.zeta_domain > 128.0, "{}", z.zeta_domain);
    // Z4 on the floored `log2 |EF|`: `⌊5·log2 p⌋ − log2(|H′| + |K|)`.
    let (lt, lb) = (inst.log_trace as f64, baseline(5).log_blowup as f64);
    let domains = (lt.exp2() + (lt + lb).exp2()).log2();
    assert!(close(z.zeta_domain + domains, ext.modulus_bits() as f64));
    assert!(z.retry_mitigated && z.hvzk.is_infinite());
    // The abort after MAX_ATTEMPTS rejected attempts: Pr[bad]^8, about
    // 2^-990, in the total; the total is the salt term at this precision.
    let bad = -((-z.alpha_subfield).exp2() + (-z.zeta_domain).exp2()).log2();
    assert!(close(z.abort, MAX_ATTEMPTS as f64 * bad), "{}", z.abort);
    assert!(z.abort > 990.0 && z.abort < 992.0, "{}", z.abort);
    assert!(close(z.total, z.salts), "{} against {}", z.total, z.salts);
    assert!(z.chacha12.contains("ChaCha12"));
    // Not mitigated by the retry, Z1 is in the statistical total and KB⁵ fails D4.
    let no_retry = ZkShape {
        retry_mitigated: false,
        ..zk_shape(ext)
    };
    let reports = assess(&inst, &baseline(5), ext, &design_hash(ext), &no_retry).expect("assess");
    assert!(!reports[0].zk.passes_128 && reports[0].zk.total < 128.0);
    assert!(reports[0].zk.abort.is_infinite());
}

// ---------------------------------------------------------------------------
// Fail closed: unknown fields and extensions, configurations without a hash term.

#[test]
fn unknown_inputs_are_errors() {
    assert!(matches!(
        Extension::new(BaseField::Goldilocks, 4),
        Err(Error::UnknownExtension { .. })
    ));
    assert!(matches!(
        Extension::new(BaseField::KoalaBear, 6),
        Err(Error::UnknownExtension { .. })
    ));
    assert_eq!(Extension::new(BaseField::KoalaBear, 5), Ok(Extension::KB5));
    assert!(matches!(
        BaseField::from_order(7),
        Err(Error::UnknownField { .. })
    ));
    assert_eq!(
        BaseField::from_order(<<KbP2 as Suite>::F as PrimeField64>::ORDER_U64),
        Ok(BaseField::KoalaBear)
    );
    let inst = reference(16);
    let ext = Extension::GL3;
    for broken in [
        HashConfig {
            sponge_capacity: 0,
            ..design_hash(ext)
        },
        HashConfig {
            digest: 0,
            ..design_hash(ext)
        },
        HashConfig {
            width: 6,
            ..design_hash(ext)
        },
    ] {
        assert!(
            matches!(broken.hash_term(), Err(Error::NoHashTerm(_))),
            "{broken:?}"
        );
        assert!(matches!(
            assess(
                &inst,
                &fri(3, 38, query_only(16)),
                ext,
                &broken,
                &zk_shape(ext)
            ),
            Err(Error::NoHashTerm(_))
        ));
    }
    // A grinding site above the field's proof-of-work cap is not buildable.
    let over = Grinding {
        batch: 31,
        query: 16,
        ..Grinding::NONE
    };
    let kb = Extension::KB5;
    assert!(matches!(
        assess(
            &inst,
            &fri(3, 80, over),
            kb,
            &design_hash(kb),
            &zk_shape(kb)
        ),
        Err(Error::InvalidShape(_))
    ));
}
