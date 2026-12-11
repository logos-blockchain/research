//! The A/B cross-check (design §Verification): prover A (`pq-prover`, and
//! the circuit it proves) and prover B (`pq-prover-b`) accept the same
//! witnesses and reject the same mutations, on the four suites.
//!
//! - `honest_vectors_agree_and_proofs_not_interchangeable`: the committed
//!   test vectors (`vectors/<suite>`: ZKTransfer, PoL, PoQ in its three
//!   roles) prove and verify under A's and B's zero-knowledge provers, with
//!   the vectors' outputs; an A proof (its `postcard` bytes) given to B's
//!   verifier, and a B proof given to A's (decoded as A's proof), are
//!   rejected, never with a panic (spec §2.6 N6).
//! - `inventory_verdicts_agree`: the circuit's mutation inventory
//!   (`pq_circuit::mutations::inventory`: Link, Hold, byte-range, the
//!   single-wire sweeps, the statement negatives, with their honest
//!   controls). A's verdict is the circuit's own check (`Circuit::check`,
//!   which A's prover runs before proving and whose constraints and buses
//!   A's verifier enforces), and on every case but the sweep cells A's
//!   trace path too: Plonky3's proof of the trace under the Keccak test
//!   configuration, unchecked (`Circuit::prove_trace`), then A's verifier.
//!   B's verdict is its verifier on B's proof of the same trace, unchecked
//!   (`Prepared::prove_trace`). The verdicts must be equal on every case,
//!   accepted ones included (a sweep cell off the bus may be changed
//!   honestly). In the statements' sweeps A's check runs on every cell and
//!   B proves every cell the check accepts and one rejected cell in 32;
//!   debug builds run Link, Hold, byte-range and the path circuit's sweep
//!   only.
//! - `inventory_verdicts_agree_full_sweep` (ignored, release): the same
//!   with every sweep cell.

use std::collections::HashMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_circuit::mutations::{Case, inventory};
use pq_circuit::{TestConfigSuite, test_config};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::statements::{ZkPol, ZkPoq, ZkTransfer};
use pq_prover::{StatementId, ZkParams};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::stark::{BParams, PowSites, Prepared};
use pq_prover_b::{BPol, BPoq, BTransfer, Batching, Fri};
use pq_statements::vectors::read_vectors;
use rayon::prelude::*;

/// The statement ID B proves inventory traces under: none of the
/// statements' (a case's circuit may be a test circuit), no byte input.
const CROSS: StatementId = StatementId::new("logos-pq/test/cross/v1", &[]);

/// B's configuration of the cross-check: blowup 2, 8 queries, no proof of
/// work, binary folds to 8 coefficients, the root as the cap. Not a secure
/// configuration: a trace that does not satisfy the AIR is rejected at the
/// out-of-domain check, whatever the queries.
fn b_params<S: Suite>() -> (BParams, FriParams) {
    (
        BParams {
            log_blowup: 1,
            num_queries: 8,
            pow: PowSites::default(),
            batching: Batching::Powers,
            cap_height: 0,
            salt_elems: pq_prover_b::zk::salt_elems::<S::F>(),
        },
        FriParams {
            log_arity: 1,
            log_final_len: 3,
            input_coset_leaves: false,
        },
    )
}

/// Fixed entropy number `i`.
fn entropy(i: u64) -> [u8; 32] {
    let mut e = [0u8; 32];
    e[..8].copy_from_slice(&i.to_le_bytes());
    e
}

fn vectors_dir<S: Suite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::NAME)
}

// ---------------------------------------------------------------------------
// The mutation inventory.

/// A's and B's verdicts on one case.
struct Verdicts {
    check: bool,
    a_trace: Option<bool>,
    /// `None`: a sweep cell B does not prove in a sampled run.
    b: Option<bool>,
}

/// B's verdict on `case`: its verifier on B's proof of the case's trace (a
/// trace B cannot prove is rejected).
fn b_accepts<S: AirSuite, EF: BExt<S::F>>(prepared: &Prepared<S, EF, Fri>, case: &Case<S>) -> bool
where
    S::F: TwoAdicField + Ord,
{
    let trace = case.trace();
    match prepared.prove_trace(&case.publics, &trace, &[], entropy(1)) {
        Ok(proof) => prepared.verify(&case.publics, &[], &proof).is_ok(),
        Err(_) => false,
    }
}

/// A's trace path on `case`: Plonky3's proof of the trace under the Keccak
/// test configuration, unchecked, then A's verifier. A prover panic counts
/// as no proof.
fn a_trace_accepts<S: AirSuite + TestConfigSuite>(case: &Case<S>) -> bool
where
    S::TestConfig: pq_circuit::CircuitConfig<S>,
{
    let circuit = case.circuit();
    let config = test_config::<S>();
    let trace = case.trace();
    let proved = catch_unwind(AssertUnwindSafe(|| {
        let data = circuit.setup(&config).expect("setup");
        circuit.prove_trace(&config, &data, &case.publics, &trace)
    }));
    match proved {
        Ok(Ok(proof)) => circuit.verify(&config, &case.publics, &proof).is_ok(),
        _ => false,
    }
}

/// Which statement sweep cells B proves (A's check runs on every cell).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sweep {
    /// Every cell the circuit's check accepts (an honest alternative
    /// witness) and one rejected cell in [`SWEEP_STRIDE`].
    Sampled,
    /// Every cell.
    Full,
}

/// One rejected statement sweep cell in this many is proven by B in a
/// sampled sweep.
const SWEEP_STRIDE: usize = 32;

fn inventory_agree<S: AirSuite + TestConfigSuite, EF: BExt<S::F>>(sweep_mode: Sweep)
where
    S::F: TwoAdicField + Ord,
    S::TestConfig: pq_circuit::CircuitConfig<S>,
{
    let release = !cfg!(debug_assertions);
    let (b, fri) = b_params::<S>();
    let mut total = 0;
    let mut accepted = 0;
    for m in inventory::<S>() {
        if !release && !matches!(m.name, "link" | "hold" | "byte-range" | "sweep/path") {
            continue;
        }
        let t = Instant::now();
        let sweep = m.name.starts_with("sweep/");
        let cases = (m.cases)();
        let every = !sweep || sweep_mode == Sweep::Full || m.name == "sweep/path";
        // One prepared statement per distinct circuit.
        let mut prepared: HashMap<usize, Prepared<S, EF, Fri>> = HashMap::new();
        for case in &cases {
            let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
            prepared.entry(key).or_insert_with(|| {
                Prepared::new_shared(CROSS, Arc::clone(case.circuit_ref()), b.clone(), fri)
                    .unwrap_or_else(|e| panic!("{} {}: B configuration: {e}", S::NAME, m.name))
            });
        }
        let verdicts: Vec<Verdicts> = cases
            .par_iter()
            .enumerate()
            .map(|(i, case)| {
                let key = Arc::as_ptr(case.circuit_ref()) as *const () as usize;
                let r = case.circuit().check(&case.trace(), &case.publics);
                assert!(
                    case.check.matches(&r),
                    "{} {} {}: check returned {r:?}, expected {:?}",
                    S::NAME,
                    m.name,
                    case.label,
                    case.check
                );
                let proven = every || r.is_ok() || i % SWEEP_STRIDE == 0;
                Verdicts {
                    check: r.is_ok(),
                    a_trace: (release && !sweep).then(|| a_trace_accepts(case)),
                    b: proven.then(|| b_accepts(&prepared[&key], case)),
                }
            })
            .collect();
        for (case, v) in cases.iter().zip(&verdicts) {
            if let Some(b) = v.b {
                assert_eq!(
                    b,
                    v.check,
                    "{} {} {}: B {} what the circuit's check {}",
                    S::NAME,
                    m.name,
                    case.label,
                    if b { "accepts" } else { "rejects" },
                    if v.check { "accepts" } else { "rejects" },
                );
            }
            if let Some(a) = v.a_trace {
                assert_eq!(
                    a,
                    v.check,
                    "{} {} {}: A's trace path {} what the circuit's check {}",
                    S::NAME,
                    m.name,
                    case.label,
                    if a { "accepts" } else { "rejects" },
                    if v.check { "accepts" } else { "rejects" },
                );
            }
        }
        let ok = verdicts.iter().filter(|v| v.check).count();
        let by_b = verdicts.iter().filter(|v| v.b.is_some()).count();
        total += by_b;
        accepted += ok;
        println!(
            "{} {}: {} cases, {by_b} proven by B, {ok} accepted by A and B, {:.1} s",
            S::NAME,
            m.name,
            cases.len(),
            t.elapsed().as_secs_f64()
        );
    }
    println!(
        "{}: {total} cases proven by B, {accepted} accepted by both",
        S::NAME
    );
    // Rejections, and in release builds honest controls accepted (debug
    // runs only the path and range circuits' cases, all rejected).
    assert!(total > accepted && (accepted > 0 || !release));
}

// ---------------------------------------------------------------------------
// Honest vectors, and proofs of one prover given to the other.

/// A's zero-knowledge parameters of the cross-check: the baseline's blowup
/// and folding, 16 queries, no proof of work. Not a secure configuration.
fn a_params(extension_degree: usize) -> ZkParams {
    ZkParams {
        num_queries: 16,
        query_pow_bits: 0,
        ..ZkParams::baseline(extension_degree)
    }
}

/// B's zero-knowledge parameters of the honest vectors: blowup 2, 16
/// queries, binary folds to 8 coefficients. Not a secure configuration.
fn b_zk_params<S: Suite>() -> (BParams, FriParams) {
    let (mut b, p) = b_params::<S>();
    b.num_queries = 16;
    b.cap_height = 2;
    (b, p)
}

/// Asserts that `verify` is an `Err` and does not panic.
fn rejected<E>(what: &str, verify: impl FnOnce() -> Result<(), E>) {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Err(_)) => {}
        Ok(Ok(())) => panic!("{what}: accepted"),
        Err(_) => panic!("{what}: the verifier panicked"),
    }
}

/// A's proof bytes decoded as A's proof and verified by `verify`: rejected
/// when the bytes do not decode, else by the verifier; never a panic.
fn a_rejects_bytes<P: serde::de::DeserializeOwned, E>(
    what: &str,
    bytes: &[u8],
    verify: impl FnOnce(&P) -> Result<(), E>,
) {
    rejected(what, || match postcard::from_bytes::<P>(bytes) {
        Ok(proof) => verify(&proof).map_err(|_| ()),
        Err(_) => Err(()),
    });
}

/// The honest vectors under A and B, and each prover's proofs given to the
/// other's verifier.
macro_rules! vectors_tests {
    ($s:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        type S = $s;
        type EF = $ef;

        fn honest_and_exchanged() {
            let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
            let k = <EF as p3_field::BasedVectorSpace<<S as Suite>::F>>::DIMENSION;
            let (b, p) = b_zk_params::<S>();
            let name = S::NAME;

            // ZKTransfer.
            let a = ZkTransfer::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
            let bt = BTransfer::<S, EF>::new(b.clone(), p).expect("B");
            let c = &v.transfer;
            let (pa, out_a) = a.prove(&c.public, &c.witness).expect("A proves");
            a.verify(&c.public, &out_a, &pa).expect("A verifies");
            let (pb, out_b) = bt.prove(&c.public, &c.witness).expect("B proves");
            bt.verify(&c.public, &out_b, &pb).expect("B verifies");
            assert_eq!(out_a, c.outputs);
            assert_eq!(out_b, c.outputs);
            let a_bytes = postcard::to_allocvec(&pa).expect("serialize");
            rejected(&format!("{name} transfer: A's proof to B"), || {
                bt.verify(&c.public, &c.outputs, &a_bytes)
            });
            a_rejects_bytes(&format!("{name} transfer: B's proof to A"), &pb, |proof| {
                a.verify(&c.public, &c.outputs, proof)
            });

            // PoL.
            let a = ZkPol::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
            let bp = BPol::<S, EF>::new(b.clone(), p).expect("B");
            let c = &v.pol;
            let (pa, out_a) = a.prove(&c.public, &c.witness).expect("A proves");
            a.verify(&c.public, &out_a, &pa).expect("A verifies");
            let (pb, out_b) = bp.prove(&c.public, &c.witness).expect("B proves");
            bp.verify(&c.public, &out_b, &pb).expect("B verifies");
            assert_eq!(out_a, c.outputs);
            assert_eq!(out_b, c.outputs);
            let a_bytes = postcard::to_allocvec(&pa).expect("serialize");
            rejected(&format!("{name} pol: A's proof to B"), || {
                bp.verify(&c.public, &c.outputs, &a_bytes)
            });
            a_rejects_bytes(&format!("{name} pol: B's proof to A"), &pb, |proof| {
                a.verify(&c.public, &c.outputs, proof)
            });

            // PoQ, every role.
            let a = ZkPoq::<S, EF, $w, $d, $salt>::new(a_params(k)).expect("A");
            let bq = BPoq::<S, EF>::new(b, p).expect("B");
            for (role, c) in v.poq.iter().enumerate() {
                let (pa, nf_a) = a.prove(&c.public, &c.witness).expect("A proves");
                a.verify(&c.public, &nf_a, &pa).expect("A verifies");
                let (pb, nf_b) = bq.prove(&c.public, &c.witness).expect("B proves");
                bq.verify(&c.public, &nf_b, &pb).expect("B verifies");
                assert_eq!(nf_a, c.outputs);
                assert_eq!(nf_b, c.outputs);
                let a_bytes = postcard::to_allocvec(&pa).expect("serialize");
                rejected(&format!("{name} poq {role}: A's proof to B"), || {
                    bq.verify(&c.public, &c.outputs, &a_bytes)
                });
                a_rejects_bytes(
                    &format!("{name} poq {role}: B's proof to A"),
                    &pb,
                    |proof| a.verify(&c.public, &c.outputs, proof),
                );
            }
        }
    };
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty, $w:literal, $d:literal, $salt:literal) => {
        mod $module {
            use super::*;

            vectors_tests!($s, $ef, $w, $d, $salt);

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving statements: release builds only")]
            fn honest_vectors_agree_and_proofs_not_interchangeable() {
                honest_and_exchanged();
            }

            #[test]
            fn inventory_verdicts_agree() {
                inventory_agree::<$s, $ef>(Sweep::Sampled);
            }

            #[test]
            #[ignore = "every sweep cell proven (10 to 40 min per suite on 32 threads): run on demand"]
            fn inventory_verdicts_agree_full_sweep() {
                inventory_agree::<$s, $ef>(Sweep::Full);
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, 12, 4, 3);
suite!(gl_rpo, GlRpo, Gl3, 12, 4, 3);
suite!(kb_p2, KbP2, Kb5, 24, 9, 5);
suite!(kb_rpo, KbRpo, Kb5, 24, 9, 5);
