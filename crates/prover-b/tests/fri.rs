//! The FRI candidate of prover B (spec §12.7).
//!
//! On FRI alone, a word on the LDE coset handed to [`Fri`] as the STARK
//! layer hands it the DEEP polynomial:
//!
//! - `fri_accepts_low_degree`: a word of degree `< T` verifies, every
//!   schedule (arity 2, 4, 8, 16 × final length 1, 8, 32 × input coset
//!   leaves off and on);
//! - `fri_rejects_degree_plus_one`: a word of degree exactly `T` is
//!   rejected, every schedule;
//! - `fri_rejects_far_word`: a low-degree word with 10 % of its points
//!   replaced is rejected, every schedule;
//! - `fri_rejects_input_of_another_word`: a proof of one low-degree word
//!   against the input values of another is rejected at the first
//!   comparison with a committed layer (the final polynomial if there is
//!   none), every schedule;
//! - `fold_schedule_matches_spec_table`: the fold schedule is §12.7's table
//!   (the calculator uses the same function);
//! - `fri_trees_are_the_layers`: `tree_leaves` and `revealed_functionals`
//!   report the trees and the input points a proof really has;
//! - `fri_configuration_refused`: what §12.7 refuses, at configuration time.
//!
//! Through the STARK layer (spec §12.6), on the four suites:
//!
//! - `every_shape_proves`: arity × final length × cap height 0, 2 × input
//!   coset leaves off, on, on PoL (release; the hash smoke circuit in debug)
//!   on gl-p2 GL³ and kb-p2 KB⁵;
//! - `prover_and_verifier_logs_equal`: the prover's and the verifier's
//!   transcript operations are equal, every statement (release), both
//!   batchings, input coset leaves off and on;
//! - `fri_proof_bytes_pinned`: FNV-1a-64 of a fixed-entropy proof of the
//!   gate circuit per suite;
//! - `malformed_fri_proofs_rejected`: truncation, a trailing byte, a flipped
//!   bit anywhere: `Err`, never a panic.

mod common;

use common::{Instance, entropy, fnv1a64, fri, gate, hash, instances, params};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::{BulkRng, ProofRng};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::iopp::Iopp;
use pq_prover_b::iopp::fri::{Fri, FriParams, fold_schedule, layers};
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::{Batching, ConfigError, Mat, ProofShape, Transcript, ntt};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};

const BATCHINGS: [Batching; 2] = [Batching::Powers, Batching::Independent];

/// Every schedule of the tests: `(log_arity, log_final_len, coset leaves)`.
fn shapes() -> Vec<FriParams> {
    let mut out = Vec::new();
    for log_arity in [1, 2, 3, 4] {
        for log_final_len in [0, 3, 5] {
            for coset in [false, true] {
                out.push(fri(log_arity, log_final_len, coset));
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// FRI alone.

/// The reversal of the low `bits` bits of `x`.
fn rev(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

fn random_ext<F: PrimeField64, EF: BasedVectorSpace<F>>(rng: &mut StdRng) -> EF {
    EF::from_basis_coefficients_fn(|_| F::from_u64(rng.random_range(0..F::ORDER_U64)))
}

/// The word on the LDE coset of `2^log_lde` points (stored, bit-reversed
/// order) of the polynomial with the coefficients `coeffs`.
fn codeword<S: Suite, EF: BExt<S::F>>(coeffs: &[EF], log_lde: usize) -> Vec<EF>
where
    S::F: TwoAdicField + Ord,
{
    let k = EF::DIMENSION;
    let mut flat: Vec<S::F> = coeffs
        .iter()
        .flat_map(|c| c.as_basis_coefficients_slice().to_vec())
        .collect();
    flat.resize(k << log_lde, S::F::ZERO);
    let evals = ntt::evals_on_coset(Mat::new(flat, k), 0, ntt::default_shift::<S::F>());
    evals
        .values
        .chunks_exact(k)
        .map(|c| EF::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

/// FRI's proof of `word` (degree bound `2^log_degree`), then its
/// verification with the input values read from `word`; the input arity
/// and the positions are checked against the contract (§12.6).
fn prove_and_verify<S: Suite, EF: BExt<S::F>>(
    b: &BParams,
    p: &FriParams,
    word: &[EF],
    log_degree: usize,
) -> Result<(), VerifyError>
where
    S::F: TwoAdicField + Ord,
{
    let log_lde = word.len().trailing_zeros() as usize;
    let a = <Fri as Iopp<S, EF>>::input_leaf_arity(p);
    let leaves = word.len() / a;
    let binding = [S::F::from_u64(17), S::F::from_u64(4)];
    let mut salts = ProofRng::<S>::bulk_from_seed([9; 32], BulkRng::default_for::<S>());
    let mut tp = Transcript::<S>::new(&binding);
    let (proof, positions) =
        <Fri as Iopp<S, EF>>::prove(b, p, word, log_degree, &mut tp, &mut salts);
    assert_eq!(positions.len(), b.num_queries);
    assert!(positions.iter().all(|&j| j < leaves));
    // Encoding round trip.
    let mut w = pq_prover_b::encode::Writer::<S>::new();
    <Fri as Iopp<S, EF>>::encode(&proof, &mut w);
    let bytes = w.finish();
    let mut r = pq_prover_b::encode::Reader::<S>::new(&bytes);
    let decoded = <Fri as Iopp<S, EF>>::decode(b, p, log_degree, &mut r).expect("decode");
    r.finish().expect("no trailing bytes");
    let mut tv = Transcript::<S>::new(&binding);
    let mut input = |pos: &[usize]| -> Result<Vec<EF>, VerifyError> {
        assert_eq!(
            pos,
            &positions[..],
            "the verifier asks for the prover's positions"
        );
        let stride = word.len() / a;
        let log_a = a.trailing_zeros() as usize;
        Ok(pos
            .iter()
            .flat_map(|&j| (0..a).map(move |u| word[rev(j + rev(u, log_a) * stride, log_lde)]))
            .collect())
    };
    <Fri as Iopp<S, EF>>::verify(b, p, &decoded, log_degree, &mut tv, &mut input)
}

/// The FRI-alone parameters: blowup 2, 24 queries, small proof of work.
fn fri_params<S: Suite>() -> BParams {
    let mut b = params::<S>(Batching::Powers, 24);
    b.pow.commit = 1;
    b
}

const LOG_DEGREE: usize = 9;

fn accepts_low_degree<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let b = fri_params::<S>();
    let log_lde = LOG_DEGREE + b.log_blowup;
    let mut rng = StdRng::seed_from_u64(1);
    for p in shapes() {
        let coeffs: Vec<EF> = (0..1 << LOG_DEGREE)
            .map(|_| random_ext::<S::F, EF>(&mut rng))
            .collect();
        let word = codeword::<S, EF>(&coeffs, log_lde);
        prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE)
            .unwrap_or_else(|e| panic!("{} {p:?}: {e}", S::NAME));
    }
}

fn rejects_degree_plus_one<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let b = fri_params::<S>();
    let log_lde = LOG_DEGREE + b.log_blowup;
    let mut rng = StdRng::seed_from_u64(2);
    for p in shapes() {
        let mut coeffs: Vec<EF> = (0..=1 << LOG_DEGREE)
            .map(|_| random_ext::<S::F, EF>(&mut rng))
            .collect();
        coeffs[1 << LOG_DEGREE] = EF::ONE;
        let word = codeword::<S, EF>(&coeffs, log_lde);
        assert!(
            prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE).is_err(),
            "{} {p:?}: degree T accepted",
            S::NAME
        );
    }
}

fn rejects_far_word<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let b = fri_params::<S>();
    let log_lde = LOG_DEGREE + b.log_blowup;
    let mut rng = StdRng::seed_from_u64(3);
    for p in shapes() {
        let coeffs: Vec<EF> = (0..1 << LOG_DEGREE)
            .map(|_| random_ext::<S::F, EF>(&mut rng))
            .collect();
        let mut word = codeword::<S, EF>(&coeffs, log_lde);
        // 10 % of the points, distinct, replaced by random values.
        let n = word.len();
        let mut order: Vec<usize> = (0..n).collect();
        for i in 0..n / 10 {
            let j = rng.random_range(i..n);
            order.swap(i, j);
            word[order[i]] = random_ext::<S::F, EF>(&mut rng);
        }
        assert!(
            prove_and_verify::<S, EF>(&b, &p, &word, LOG_DEGREE).is_err(),
            "{} {p:?}: a word 10 % away accepted",
            S::NAME
        );
    }
}

/// A proof of one low-degree word checked against the input values of
/// another: the first layer (or, with input coset leaves, the first fold of
/// the input cosets) disagrees with the committed layers, every schedule.
fn rejects_other_input<S: Suite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let b = fri_params::<S>();
    let log_lde = LOG_DEGREE + b.log_blowup;
    let mut rng = StdRng::seed_from_u64(5);
    for p in shapes() {
        let word = |rng: &mut StdRng| {
            let coeffs: Vec<EF> = (0..1 << LOG_DEGREE)
                .map(|_| random_ext::<S::F, EF>(rng))
                .collect();
            codeword::<S, EF>(&coeffs, log_lde)
        };
        let (proven, other) = (word(&mut rng), word(&mut rng));
        let a = <Fri as Iopp<S, EF>>::input_leaf_arity(&p);
        let binding = [S::F::from_u64(3)];
        let mut salts = ProofRng::<S>::bulk_from_seed([2; 32], BulkRng::default_for::<S>());
        let mut tp = Transcript::<S>::new(&binding);
        let (proof, _) =
            <Fri as Iopp<S, EF>>::prove(&b, &p, &proven, LOG_DEGREE, &mut tp, &mut salts);
        let mut tv = Transcript::<S>::new(&binding);
        let stride = other.len() / a;
        let log_a = a.trailing_zeros() as usize;
        let other = &other;
        let mut input = |pos: &[usize]| -> Result<Vec<EF>, VerifyError> {
            Ok(pos
                .iter()
                .flat_map(|&j| (0..a).map(move |u| other[rev(j + rev(u, log_a) * stride, log_lde)]))
                .collect())
        };
        // Without a committed layer (one fold from coset leaves) the folded
        // input meets the final polynomial directly.
        let committed = layers(log_lde, LOG_DEGREE, &p).iter().any(|l| l.committed);
        let expected = if committed {
            "FRI layer value"
        } else {
            "FRI final polynomial"
        };
        assert_eq!(
            <Fri as Iopp<S, EF>>::verify(&b, &p, &proof, LOG_DEGREE, &mut tv, &mut input),
            Err(VerifyError::Iopp(expected)),
            "{} {p:?}: input values of another word",
            S::NAME
        );
    }
}

/// Spec §12.7's table: `(log_degree, log_arity, log_final_len)` → the
/// log-arity of each fold.
#[test]
fn fold_schedule_matches_spec_table() {
    type Row = ((usize, usize, usize), &'static [usize]);
    let table: &[Row] = &[
        ((10, 1, 0), &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
        ((10, 2, 0), &[2, 2, 2, 2, 2]),
        ((10, 3, 0), &[3, 3, 3, 1]),
        ((10, 4, 0), &[4, 4, 2]),
        ((10, 3, 3), &[3, 3, 1]),
        ((10, 4, 5), &[4, 1]),
        ((13, 3, 5), &[3, 3, 2]),
        ((14, 4, 0), &[4, 4, 4, 2]),
        ((14, 4, 3), &[4, 4, 3]),
        ((16, 3, 5), &[3, 3, 3, 2]),
        ((6, 4, 5), &[1]),
        ((5, 1, 5), &[]),
    ];
    for &((log_degree, log_arity, log_final_len), expected) in table {
        assert_eq!(
            fold_schedule(log_degree, log_arity, log_final_len),
            expected,
            "log_degree {log_degree}, log_arity {log_arity}, log_final_len {log_final_len}"
        );
    }
}

/// `tree_leaves` lists one tree per committed layer, of `N_i / a_i` leaves,
/// and `revealed_functionals` is `num_queries · a`.
#[test]
fn fri_trees_are_the_layers() {
    type S = GlP2;
    type EF = Gl3;
    let b = fri_params::<S>();
    // log_degree 10, blowup 2: |K| = 2^11.
    for (p, expected, arity) in [
        // Folds 3, 3, 3, 1: layers on 2^11, 2^8, 2^5, 2^2, leaves of 8, 8, 8, 2.
        (fri(3, 0, false), vec![1 << 8, 1 << 5, 1 << 2, 1 << 1], 1),
        // The first layer is read from the input trees.
        (fri(3, 0, true), vec![1 << 5, 1 << 2, 1 << 1], 8),
        // Folds 4, 1: layers on 2^11 and 2^7, leaves of 16 and 2.
        (fri(4, 5, false), vec![1 << 7, 1 << 6], 1),
        (fri(4, 5, true), vec![1 << 6], 16),
    ] {
        assert_eq!(
            <Fri as Iopp<S, EF>>::tree_leaves(&b, &p, 10),
            expected,
            "{p:?}"
        );
        assert_eq!(<Fri as Iopp<S, EF>>::input_leaf_arity(&p), arity);
        assert_eq!(
            <Fri as Iopp<S, EF>>::revealed_functionals(&b, &p, 10),
            b.num_queries * arity
        );
        let l = layers(10 + b.log_blowup, 10, &p);
        assert_eq!(
            l.iter()
                .filter(|l| l.committed)
                .map(|l| 1usize << (l.log_height - l.log_arity))
                .collect::<Vec<_>>(),
            expected
        );
    }
    // A proof has one cap, one witness per fold and one opening per tree.
    let mut rng = StdRng::seed_from_u64(4);
    for p in shapes() {
        let coeffs: Vec<EF> = (0..1 << LOG_DEGREE)
            .map(|_| random_ext::<<S as Suite>::F, EF>(&mut rng))
            .collect();
        let word = codeword::<S, EF>(&coeffs, LOG_DEGREE + b.log_blowup);
        let mut salts = ProofRng::<S>::bulk_from_seed([1; 32], BulkRng::default_for::<S>());
        let mut t = Transcript::<S>::new(&[]);
        let (proof, _) = <Fri as Iopp<S, EF>>::prove(&b, &p, &word, LOG_DEGREE, &mut t, &mut salts);
        let trees = <Fri as Iopp<S, EF>>::tree_leaves(&b, &p, LOG_DEGREE);
        let folds = fold_schedule(LOG_DEGREE, p.log_arity, p.log_final_len);
        assert_eq!(
            proof.rounds.iter().filter(|r| r.cap.is_some()).count(),
            trees.len(),
            "{p:?}"
        );
        assert_eq!(proof.openings.len(), trees.len(), "{p:?}");
        assert_eq!(proof.rounds.len(), folds.len(), "{p:?}");
        assert_eq!(proof.final_coeffs.len(), 1 << p.log_final_len, "{p:?}");
        for (o, &leaves) in proof.openings.iter().zip(&trees) {
            assert!(o.rows.len() <= b.num_queries && o.rows.len() <= leaves);
            assert_eq!(o.salts.len(), o.rows.len(), "every FRI layer is salted");
        }
    }
}

/// §12.7's refusals, and §12.6's `log_blowup ≥ 1`, at configuration time.
#[test]
fn fri_configuration_refused() {
    type S = GlP2;
    type EF = Gl3;
    let inst = gate::<S>(3);
    let new =
        |b: BParams, p: FriParams| Prepared::<S, EF, Fri>::new(inst.id, (inst.circuit)(), b, p);
    let b = params::<S>(Batching::Powers, 16);
    // The gate circuit: |H| = 256, T = 2^9.
    assert!(new(b.clone(), fri(1, 0, false)).is_ok());
    assert!(matches!(
        new(b.clone(), fri(0, 0, false)),
        Err(ConfigError::Iopp(_))
    ));
    // At least one fold.
    assert!(new(b.clone(), fri(1, 8, false)).is_ok());
    assert!(matches!(
        new(b.clone(), fri(1, 9, false)),
        Err(ConfigError::Iopp(_))
    ));
    // With input coset leaves the first fold is a full one (4 queries: 16
    // points each fit the masks).
    let few = params::<S>(Batching::Powers, 4);
    assert!(new(few.clone(), fri(4, 5, true)).is_ok());
    assert!(matches!(
        new(few.clone(), fri(4, 6, true)),
        Err(ConfigError::Iopp(_))
    ));
    assert!(new(few, fri(4, 6, false)).is_ok());
    // A fold arity above the tested degree, or one no shift can hold:
    // refused, not a panic.
    assert!(new(b.clone(), fri(9, 0, false)).is_ok());
    assert!(matches!(
        new(b.clone(), fri(10, 0, false)),
        Err(ConfigError::Iopp(_))
    ));
    assert!(new(b.clone(), fri(usize::MAX, 0, true)).is_err());
    assert!(new(b.clone(), fri(usize::MAX, 0, false)).is_err());
    // No blowup: |K| = T, refused (spec §12.6).
    let mut zero = b.clone();
    zero.log_blowup = 0;
    assert!(matches!(
        new(zero, fri(1, 0, false)),
        Err(ConfigError::Parameter { what: "log_blowup" })
    ));
    // The leakage budget counts a points per query: 16 queries of coset
    // leaves of 8 points need 2·(3 + 128) = 262 > 256 trace-mask
    // coefficients.
    assert!(matches!(
        new(b.clone(), fri(3, 0, true)),
        Err(ConfigError::LeakageBudget {
            needed: 262,
            available: 256,
            ..
        })
    ));
    assert!(new(b, fri(3, 0, false)).is_ok());
}

// ---------------------------------------------------------------------------
// Through the STARK layer.

fn prepare<S: AirSuite, EF: BExt<S::F>>(
    inst: &Instance<S>,
    b: BParams,
    p: FriParams,
) -> Prepared<S, EF, Fri>
where
    S::F: TwoAdicField + Ord,
{
    Prepared::new(inst.id, (inst.circuit)(), b, p)
        .unwrap_or_else(|e| panic!("{} {}: {e}", S::NAME, inst.name))
}

fn every_shape<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    // PoL in release; the hash smoke circuit (256 rows) in debug, with
    // fewer queries so that 16-point coset leaves fit its masks.
    let (inst, queries) = if cfg!(debug_assertions) {
        (hash::<S>(), 4)
    } else {
        let pol = common::statements::<S>().into_iter().nth(1).expect("PoL");
        assert_eq!(pol.name, "pol");
        (pol, 16)
    };
    let bytes = inst.byte_inputs();
    for p in shapes() {
        for cap in [0, 2] {
            let mut b = params::<S>(Batching::Independent, queries);
            b.cap_height = cap;
            b.pow.commit = 1;
            let prepared = prepare::<S, EF>(&inst, b.clone(), p);
            let shape = ProofShape::of(&prepared);
            let a = if p.input_coset_leaves {
                1 << p.log_arity
            } else {
                1
            };
            assert_eq!(shape.input_leaf_arity, a);
            assert_eq!(shape.revealed_functionals, queries * a);
            let proof = prepared
                .prove(&inst.publics, &inst.witness, &bytes)
                .unwrap_or_else(|e| panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name));
            prepared
                .verify(&inst.publics, &bytes, &proof)
                .unwrap_or_else(|e| panic!("{} {} {p:?} cap {cap}: {e}", S::NAME, inst.name));
            println!(
                "{} {} arity {} final {} coset {} cap {cap}: {} bytes",
                S::NAME,
                inst.name,
                1 << p.log_arity,
                1 << p.log_final_len,
                p.input_coset_leaves,
                proof.len()
            );
        }
    }
}

fn logs_equal<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    for inst in instances::<S>() {
        for batching in BATCHINGS {
            for p in [fri(2, 3, false), fri(3, 2, true)] {
                let mut b = params::<S>(batching, 8);
                b.pow.commit = 2;
                let prepared = prepare::<S, EF>(&inst, b, p);
                let bytes = inst.byte_inputs();
                let (proof, record) = prepared
                    .prove_with_hooks(
                        &inst.publics,
                        &inst.witness,
                        &bytes,
                        entropy(3),
                        &Default::default(),
                    )
                    .expect("prove");
                let (result, log) = prepared.verify_logged(&inst.publics, &bytes, &proof);
                result.unwrap_or_else(|e| panic!("{} {} {p:?}: {e}", S::NAME, inst.name));
                assert!(!log.is_empty());
                assert_eq!(
                    record.log,
                    log,
                    "{} {} {batching:?} {p:?}: prover and verifier transcripts differ",
                    S::NAME,
                    inst.name
                );
            }
        }
    }
}

/// The pinned configuration: binary folds to a final polynomial of 4
/// coefficients, input coset leaves, cap height 2.
fn pinned_prepared<S: AirSuite, EF: BExt<S::F>>() -> (Instance<S>, Prepared<S, EF, Fri>)
where
    S::F: TwoAdicField + Ord,
{
    let inst = gate::<S>(3);
    let mut b = params::<S>(Batching::Powers, 16);
    b.pow.commit = 1;
    let prepared = prepare::<S, EF>(&inst, b, fri(1, 2, true));
    (inst, prepared)
}

fn pinned<S: AirSuite, EF: BExt<S::F>>(expected: u64)
where
    S::F: TwoAdicField + Ord,
{
    let (inst, prepared) = pinned_prepared::<S, EF>();
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(42))
        .expect("prove");
    prepared.verify(&inst.publics, &[], &proof).expect("verify");
    let got = fnv1a64(&proof);
    assert_eq!(
        got,
        expected,
        "{}: proof bytes changed: {got:#018x} ({} bytes)",
        S::NAME,
        proof.len()
    );
}

fn malformed<S: AirSuite, EF: BExt<S::F>>()
where
    S::F: TwoAdicField + Ord,
{
    let (inst, prepared) = pinned_prepared::<S, EF>();
    let proof = prepared
        .prove_with_entropy(&inst.publics, &inst.witness, &[], entropy(5))
        .expect("prove");
    let verify = |p: &[u8]| prepared.verify(&inst.publics, &[], p);
    verify(&proof).expect("honest");
    assert!(matches!(verify(&[]), Err(VerifyError::Decode(_))));
    assert!(matches!(
        verify(&proof[..proof.len() - 1]),
        Err(VerifyError::Decode(_))
    ));
    let mut longer = proof.clone();
    longer.push(0);
    assert!(matches!(verify(&longer), Err(VerifyError::Decode(_))));
    let step = (proof.len() / 211).max(1);
    for i in (0..proof.len()).step_by(step) {
        let mut p = proof.clone();
        p[i] ^= 0x04;
        assert!(verify(&p).is_err(), "{}: flip at {i} accepted", S::NAME);
    }
}

macro_rules! suite {
    ($m:ident, $s:ty, $ef:ty, $pin:expr) => {
        mod $m {
            use super::*;

            #[test]
            fn fri_accepts_low_degree() {
                accepts_low_degree::<$s, $ef>();
            }

            #[test]
            fn fri_rejects_degree_plus_one() {
                rejects_degree_plus_one::<$s, $ef>();
            }

            #[test]
            fn fri_rejects_far_word() {
                rejects_far_word::<$s, $ef>();
            }

            #[test]
            fn fri_rejects_input_of_another_word() {
                rejects_other_input::<$s, $ef>();
            }

            #[test]
            fn prover_and_verifier_logs_equal() {
                logs_equal::<$s, $ef>();
            }

            #[test]
            fn fri_proof_bytes_pinned() {
                pinned::<$s, $ef>($pin);
            }

            #[test]
            fn malformed_fri_proofs_rejected() {
                malformed::<$s, $ef>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, 0x3aae_d596_2dec_2b55);
suite!(gl_rpo, GlRpo, Gl3, 0x22c7_e66e_7c6e_3161);
suite!(kb_p2, KbP2, Kb5, 0x1b21_ec93_8847_3f42);
suite!(kb_rpo, KbRpo, Kb5, 0x9a98_cac9_455b_412d);

#[test]
fn every_shape_proves_gl_p2() {
    every_shape::<GlP2, Gl3>();
}

#[test]
fn every_shape_proves_kb_p2() {
    every_shape::<KbP2, Kb5>();
}
