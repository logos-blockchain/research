//! The preliminary per-suite cost table of the permutation AIR
//! ([`PermutationAir`]): its shape (columns, rows per permutation, constraint
//! degree) and, for `2^k` permutations, the proof size and the prove and
//! verify times with the cost-table configuration
//! ([`ProofHashSuite::proof_config`]). The binary `hash_costs` writes the
//! table (`docs/benchmarks/`); [`markdown`] states what it measures and what
//! it does not claim.
//!
//! **Preliminary:** non-ZK proofs, the spec §1.5 proof-hash separation not
//! applied, no security claim (plan 2c sizes the parameters).

use std::time::Instant;

use p3_air::symbolic::{AirLayout, get_max_constraint_degree};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};

use crate::config::{LOG_BLOWUP, NUM_QUERIES, ProofHashSuite, QUERY_POW_BITS};
use crate::{AirSuite, PermutationAir};

/// The Plonky3 revision the measurements are made with (workspace manifest).
pub const PLONKY3_REV: &str = "0d803737b681774186cd283b1fd2d8e493655c82";

/// The shape of a suite's permutation AIR and of its proof hash.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Shape {
    /// The suite name (`gl-p2`, …).
    pub suite: &'static str,
    /// The field, `Goldilocks` or `KoalaBear`.
    pub field: &'static str,
    /// The permutation width `W`.
    pub width: usize,
    /// The digest length `D` (also the proof hash's capacity).
    pub digest: usize,
    /// Main trace columns.
    pub main_columns: usize,
    /// Preprocessed columns.
    pub preprocessed_columns: usize,
    /// Trace rows per permutation.
    pub rows_per_permutation: usize,
    /// The maximum constraint degree (Plonky3's symbolic evaluation).
    pub max_degree: usize,
}

/// The thread pool a measurement runs in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Threads {
    /// One thread.
    One,
    /// Rayon's default pool (feature `parallel` only).
    Default,
}

/// The thread pools this build can measure in: one thread, and the default
/// pool with the `parallel` feature (without it Plonky3 runs on one thread).
pub fn available_threads() -> Vec<Threads> {
    if cfg!(feature = "parallel") {
        vec![Threads::One, Threads::Default]
    } else {
        vec![Threads::One]
    }
}

/// One proof size and the prove and verify times of one suite at `2^k`
/// permutations in one thread pool.
#[derive(Clone, PartialEq, Debug)]
pub struct Measurement {
    /// The suite name.
    pub suite: &'static str,
    /// `k`: `2^k` permutations.
    pub log_perms: usize,
    /// The trace height: the permutations' rows padded to a power of two.
    pub trace_rows: usize,
    /// The threads of the pool.
    pub threads: usize,
    /// The serialized proof size, `postcard::to_allocvec(&proof).len()`.
    pub proof_bytes: usize,
    /// The median wall-clock time of `prove_with_preprocessed`.
    pub prove_ms: f64,
    /// The median wall-clock time of `verify_with_preprocessed`.
    pub verify_ms: f64,
}

/// The shape of every suite, in the order gl-p2, gl-rpo, kb-p2, kb-rpo.
pub fn shapes() -> Vec<Shape> {
    vec![
        shape::<GlP2>("Goldilocks"),
        shape::<GlRpo>("Goldilocks"),
        shape::<KbP2>("KoalaBear"),
        shape::<KbRpo>("KoalaBear"),
    ]
}

fn shape<S: AirSuite>(field: &'static str) -> Shape {
    let air = PermutationAir::<S>::new(1);
    Shape {
        suite: S::NAME,
        field,
        width: S::WIDTH,
        digest: S::DIGEST_LEN,
        main_columns: PermutationAir::<S>::main_width(),
        preprocessed_columns: PermutationAir::<S>::prep_width(),
        rows_per_permutation: PermutationAir::<S>::rows_per_permutation(),
        max_degree: get_max_constraint_degree::<S::F, _>(
            &air,
            AirLayout::from_air(&air),
            air.height(),
        ),
    }
}

/// Proves and verifies `2^log_perms` permutations of suite `S`, `reps`
/// times. A macro: the configuration type is concrete per suite.
macro_rules! measure {
    ($suite:ty, $log_perms:expr, $reps:expr) => {{
        type S = $suite;
        let (log_perms, reps): (usize, usize) = ($log_perms, $reps);
        {
            let n = 1usize << log_perms;
            let air = PermutationAir::<S>::new(n);
            let config = <S as ProofHashSuite>::proof_config();
            // The degree and the verifier key come from the AIR alone (its
            // height and preprocessed trace), never from the prover's trace;
            // the prover derives its own preprocessed data the same way.
            let degree_bits = air.height().trailing_zeros() as usize;
            let (_, vk) = setup_preprocessed(&config, &air, degree_bits)
                .expect("verifier key")
                .expect("preprocessed columns");
            let (prover_data, _) = setup_preprocessed(&config, &air, degree_bits)
                .expect("prover preprocessed data")
                .expect("preprocessed columns");
            let inputs: Vec<Vec<<S as Suite>::F>> = (0..n)
                .map(|p| {
                    (0..S::WIDTH)
                        .map(|i| <S as Suite>::F::from_usize(p * S::WIDTH + i + 1))
                        .collect()
                })
                .collect();
            let trace = air.generate_trace(&inputs);
            assert_eq!(trace.height(), air.height(), "{}", S::NAME);
            let (mut prove_ms, mut verify_ms, mut proof_bytes) = (Vec::new(), Vec::new(), 0);
            for _ in 0..reps {
                let trace = trace.clone();
                let t = Instant::now();
                let proof = prove_with_preprocessed(&config, &air, trace, &[], Some(&prover_data))
                    .expect("prover");
                prove_ms.push(ms(t));
                let t = Instant::now();
                verify_with_preprocessed(&config, &air, &proof, &[], Some(&vk))
                    .unwrap_or_else(|e| panic!("{}: verifier: {e:?}", S::NAME));
                verify_ms.push(ms(t));
                proof_bytes = postcard::to_allocvec(&proof)
                    .expect("proof serialization")
                    .len();
            }
            Measurement {
                suite: S::NAME,
                log_perms,
                trace_rows: air.height(),
                threads: 1,
                proof_bytes,
                prove_ms: median(prove_ms),
                verify_ms: median(verify_ms),
            }
        }
    }};
}

/// Proves and verifies `2^log_perms` permutations of each suite in each
/// thread pool of `threads`, `reps ≥ 1` times, and returns the proof size
/// and median times (suite-major, then size, then pool). Panics if a proof
/// fails to verify, or for [`Threads::Default`] without the `parallel`
/// feature.
pub fn measure_all(log_perms: &[usize], reps: usize, threads: &[Threads]) -> Vec<Measurement> {
    assert!(reps > 0, "at least one run");
    let mut rows = Vec::new();
    for suite in 0..4 {
        for &k in log_perms {
            for &pool in threads {
                let (threads, run) = in_pool(pool, || match suite {
                    0 => measure!(GlP2, k, reps),
                    1 => measure!(GlRpo, k, reps),
                    2 => measure!(KbP2, k, reps),
                    _ => measure!(KbRpo, k, reps),
                });
                rows.push(Measurement { threads, ..run });
            }
        }
    }
    rows
}

/// Runs `f` in the pool `pool`, with the pool's thread count.
fn in_pool<R: Send>(pool: Threads, f: impl FnOnce() -> R + Send) -> (usize, R) {
    #[cfg(feature = "parallel")]
    {
        match pool {
            Threads::One => {
                let one = rayon::ThreadPoolBuilder::new()
                    .num_threads(1)
                    .build()
                    .expect("a one-thread pool");
                one.install(|| (rayon::current_num_threads(), f()))
            }
            Threads::Default => (rayon::current_num_threads(), f()),
        }
    }
    #[cfg(not(feature = "parallel"))]
    {
        assert_eq!(
            pool,
            Threads::One,
            "the default pool needs the `parallel` feature"
        );
        (1, f())
    }
}

/// The median of `xs` (non-empty).
fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(f64::total_cmp);
    xs[xs.len() / 2]
}

/// Milliseconds since `t`.
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// The CSV of the measurements, one line per measurement with its suite's
/// shape, after a header line.
pub fn csv(shapes: &[Shape], rows: &[Measurement]) -> String {
    let mut out = String::from(
        "suite,field,width,digest,main_columns,preprocessed_columns,rows_per_permutation,\
         max_degree,log_perms,permutations,trace_rows,threads,proof_bytes,prove_ms,verify_ms\n",
    );
    for m in rows {
        let s = shape_of(shapes, m.suite);
        out += &format!(
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{:.1},{:.2}\n",
            s.suite,
            s.field,
            s.width,
            s.digest,
            s.main_columns,
            s.preprocessed_columns,
            s.rows_per_permutation,
            s.max_degree,
            m.log_perms,
            1usize << m.log_perms,
            m.trace_rows,
            m.threads,
            m.proof_bytes,
            m.prove_ms,
            m.verify_ms,
        );
    }
    out
}

fn shape_of<'a>(shapes: &'a [Shape], suite: &str) -> &'a Shape {
    shapes
        .iter()
        .find(|s| s.suite == suite)
        .expect("a shape per measured suite")
}

/// The Markdown table of the shapes and measurements, with the
/// configuration, the measurement method and the caveats; `machine`
/// describes where it ran.
pub fn markdown(shapes: &[Shape], rows: &[Measurement], machine: &str) -> String {
    let mut out = format!(
        "# Hash permutation AIR costs per suite (preliminary)\n\
         \n\
         > **Preliminary — non-ZK — no security claim.** The proofs are not \
         zero-knowledge (FRI without hiding, no trace randomization). The FRI \
         parameters below are a like-for-like baseline, not a sized \
         configuration: no security level is claimed here; plan 2c's calculator \
         sizes the parameters. The proof hash is the suite's own permutation, \
         but the spec §1.5 separation wiring (reserved tags `PROOF_LEAF_V1` / \
         `PROOF_TRANSCRIPT_V1`, lane `W − 1 = 1`, lane `2D = 1`) is **not \
         applied** yet (plan 2c). Numbers will move when ZK and §1.5 land.\n\
         \n\
         Generated by `cargo run --release -p pq-air --features parallel --bin \
         hash_costs`; the CSV next to this file holds the same rows.\n\
         \n\
         ## Configuration\n\
         \n\
         - Plonky3 uni-stark at rev `{PLONKY3_REV}`, `TwoAdicFriPcs` (non-ZK).\n\
         - FRI: log blowup {LOG_BLOWUP} (`ρ = 1/8`), {NUM_QUERIES} queries, query \
         proof-of-work {QUERY_POW_BITS} bits, no commit / batch proof-of-work, \
         folding arity 2, final polynomial of length 1, Merkle cap height 0.\n\
         - Challenge field: Goldilocks cubic (GL³), KoalaBear quintic (KB⁵).\n\
         - Proof hash (Merkle trees and Fiat–Shamir): the suite's own \
         permutation (`pq_primitives::Suite::permute`, the permutation the AIR \
         proves), Goldilocks width 12 with digest 4 / capacity 4 (rate 8), \
         KoalaBear width 24 with digest 9 / capacity 9 (rate 15). Plonky3's \
         stock overwrite sponge for leaves (`PaddingFreeSponge`), truncated \
         permutation for nodes (`TruncatedPermutation`, `P(l ‖ r ‖ 0)[0..D]`), \
         duplex challenger (`DuplexChallenger`). The permutation runs on \
         scalars (packed values one lane at a time): no SIMD in the proof \
         hash.\n\
         - AIR: `PermutationAir`, independent permutations, one row per round \
         (RPO: per half-round), selectors and round constants preprocessed. \
         The sponge / Jive AIR (`HashAir`) adds `W + D` main columns.\n\
         \n\
         ## Measurement\n\
         \n\
         - Proof bytes: `postcard::to_allocvec(&proof).len()` — Plonky3 \
         serializes field elements at a fixed width in binary formats (8 bytes \
         Goldilocks, 4 bytes KoalaBear); lengths are varints. Deterministic.\n\
         - Prove ms: wall-clock time of `prove_with_preprocessed` alone (not \
         the trace generation nor the preprocessed commitment), median of the \
         runs. Verify ms: `verify_with_preprocessed` alone, median.\n\
         - The verifier key (preprocessed commitment and degree) is derived \
         from the AIR alone (`setup_preprocessed` on the AIR at \
         `log2(air.height())`), separately from the prover's data; every proof \
         is verified.\n\
         - Release build. Threads 1: a one-thread rayon pool; more: rayon's \
         default pool.\n\
         - Prove times include the proof hash (Merkle leaves and nodes, the \
         transcript, grinding) through the scalar native permutation, so they \
         track the permutation's native speed as much as the AIR: RPO's \
         inverse S-box (`x^(1/α)`) makes the RPO suites' proof hash, hence \
         their prove times, much slower than Poseidon2's at similar trace \
         sizes. Proof bytes do not depend on the permutation's speed.\n\
         - Machine: {machine}.\n\
         \n\
         ## Shape per suite\n\
         \n\
         | suite | field | W | D | main columns | preprocessed columns | rows per permutation | max constraint degree |\n\
         |---|---|---:|---:|---:|---:|---:|---:|\n"
    );
    for s in shapes {
        out += &format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} |\n",
            s.suite,
            s.field,
            s.width,
            s.digest,
            s.main_columns,
            s.preprocessed_columns,
            s.rows_per_permutation,
            s.max_degree
        );
    }
    out += "\n## Proof size and times\n\n\
            | suite | permutations | trace rows | threads | proof bytes | prove ms | verify ms |\n\
            |---|---:|---:|---:|---:|---:|---:|\n";
    for m in rows {
        out += &format!(
            "| {} | 2^{} | {} | {} | {} | {:.1} | {:.2} |\n",
            m.suite, m.log_perms, m.trace_rows, m.threads, m.proof_bytes, m.prove_ms, m.verify_ms
        );
    }
    out
}
