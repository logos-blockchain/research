//! Prover B's profile next to prover A: PoL and ZKTransfer on kb-p2 KB⁵
//! and gl-p2 GL³, log blowup 1 to 3, binary FRI to a constant, the root as
//! the cap, in each regime (proven-UDR, proven-JB, conjectured) at the
//! configuration each prover's calculator tunes (query proof of work 16,
//! every other site at most 16; B with the powers of one challenge). Each
//! cell is proven by both provers with both bulk generators (counter-mode
//! Poseidon2, ChaCha12) on three thread counts, each by a child process of
//! this binary pinned before rayon starts:
//!
//! - `16t`: the performance-core pool (`/sys/devices/cpu_core/cpus`, CPUs
//!   0–15 on the benchmark machine), `RAYON_NUM_THREADS=16`;
//! - `4t`: the wallet stand-in, CPUs 0, 2, 4, 6 (four physical performance
//!   cores), `RAYON_NUM_THREADS=4`;
//! - `1t`: `RAYON_NUM_THREADS=1`, pinned to the performance cores.
//!
//! A child makes a warm-up proof, then `--reps` proofs (7 by default),
//! verifies the first and reports every prove time; B's proofs also report
//! their time per phase (`pq_prover_b::profile`). One CSV row per cell,
//! prover, thread count and generator, appended as it is done (a run
//! resumes), with the medians.
//!
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --features profile-b \
//!     --bin profile_b -- [--reps 7] [--csv <path>] [--only <key substring>] \
//!     [--progress <path>] [--threads 16t,4t,1t] [--provers B,A] [--phase <name>] [--dry-run]
//! ```
//!
//! Every row appends one line to `target/pq-bench/progress.log`
//! (`--progress` elsewhere), under the phase `b-profile` (`--phase`).
//! `--threads` and `--provers` measure a subset of the columns.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use p3_field::TwoAdicField;
use pq_air::AirSuite;
use pq_bench::progress::{hmm, utc};
use pq_bench::spec::{Section, Spec, Statement, SuiteExt, regime_name};
use pq_bench::{measure, rows};
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::{GlP2, KbP2};
use pq_prover::{BulkRng, StatementId};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::iopp::fri::FriParams;
use pq_prover_b::profile::{self, Phase};
use pq_prover_b::stark::{BParams, PowSites};
use pq_prover_b::{BPol, BTransfer, Batching, Fri, Prepared, ProofShape};
use pq_security::prover_b::{self as calc_b, BTuneTarget, BTuned, ZkShape};
use pq_security::{Regime, TuneTarget};
use pq_statements::vectors::{SEED, generate};
use serde::{Deserialize, Serialize};

const QUERY_POW: usize = 16;
const MAX_GRINDING: usize = 16;
const LOG_BLOWUPS: [usize; 3] = [1, 2, 3];
const WALLET_CPUS: [usize; 4] = [0, 2, 4, 6];

/// One cell of the profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cell {
    statement: Statement,
    suite_ext: SuiteExt,
    regime: Regime,
    log_blowup: usize,
}

impl Cell {
    fn all() -> Vec<Self> {
        let mut out = Vec::new();
        for statement in [Statement::Pol, Statement::ZkTransfer] {
            for suite_ext in [SuiteExt::KbP2Kb5, SuiteExt::GlP2Gl3] {
                for regime in Regime::ALL {
                    for log_blowup in LOG_BLOWUPS {
                        out.push(Self {
                            statement,
                            suite_ext,
                            regime,
                            log_blowup,
                        });
                    }
                }
            }
        }
        out
    }

    fn key(&self) -> String {
        format!(
            "{}|{}|{}|{}|lb{}",
            self.statement.name(),
            self.suite_ext.suite(),
            self.suite_ext.ext_name(),
            regime_name(self.regime),
            self.log_blowup
        )
    }

    fn from_key(key: &str) -> Option<Self> {
        Self::all().into_iter().find(|c| c.key() == key)
    }

    /// Prover A's row of the main matrix with this configuration.
    fn a_spec(&self) -> Spec {
        Spec {
            section: Section::Main,
            statement: self.statement,
            suite_ext: self.suite_ext,
            regime: Some(self.regime),
            log_blowup: self.log_blowup,
            log_arity: 1,
            log_final: 0,
            cap: 0,
            query_pow: QUERY_POW,
            max_grinding: MAX_GRINDING,
        }
    }
}

/// B's configuration of a cell, by its calculator.
struct BConfigured {
    params: BParams,
    fri: FriParams,
    composed_bits: f64,
}

fn b_fri() -> FriParams {
    FriParams {
        log_arity: 1,
        log_final_len: 0,
        input_coset_leaves: false,
    }
}

/// `pq_security::prover_b::tune_fri` for `cell` (B's shape read from the
/// prover at a baseline configuration).
fn tune_b<S, EF>(cell: &Cell) -> Result<BConfigured, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let salt_elems = pq_prover_b::zk::salt_elems::<S::F>();
    let baseline = BParams {
        log_blowup: 1,
        num_queries: 1,
        pow: PowSites::default(),
        batching: Batching::Powers,
        cap_height: 0,
        salt_elems,
    };
    let (id, circuit) = match cell.statement {
        Statement::Pol => (StatementId::POL, pol_circuit::<S>()),
        _ => (
            StatementId::ZK_TRANSFER,
            pq_circuit::statements::transfer::transfer_circuit::<S>(),
        ),
    };
    let prepared = Prepared::<S, EF, Fri>::new(id, circuit, baseline, b_fri())
        .map_err(|e| format!("baseline configuration: {e}"))?;
    let instance = calc_b::Instance::from_shape(&ProofShape::of(&prepared));
    let target = BTuneTarget {
        base: TuneTarget {
            regime: cell.regime,
            log_blowup: cell.log_blowup,
            log_folding_factor: 1,
            log_final_poly_len: 0,
            cap_height: 0,
            query_pow: QUERY_POW,
            max_grinding: MAX_GRINDING,
        },
        batching: Batching::Powers,
        coset_leaves: false,
    };
    let se = cell.suite_ext;
    match calc_b::tune_fri(
        &instance,
        &target,
        se.ext(),
        &se.hash(),
        &ZkShape { salt_elems },
    )
    .map_err(|e| format!("tune: {e:?}"))?
    {
        BTuned::Feasible {
            params,
            fri,
            report,
        } => Ok(BConfigured {
            params,
            fri,
            composed_bits: report.composed_bits,
        }),
        BTuned::Infeasible { reason } => Err(format!("infeasible: {reason}")),
    }
}

fn b_configured(cell: &Cell) -> Result<BConfigured, String> {
    match cell.suite_ext {
        SuiteExt::KbP2Kb5 => tune_b::<KbP2, Kb5>(cell),
        SuiteExt::GlP2Gl3 => tune_b::<GlP2, Gl3>(cell),
        other => Err(format!("{other:?} is not profiled")),
    }
}

fn b_params_string(b: &BParams) -> String {
    format!(
        "lb{} q{} g{}/{}/{}/{}/{} a1 f0 c{}",
        b.log_blowup,
        b.num_queries,
        b.pow.lookup,
        b.pow.ood,
        b.pow.batch,
        b.pow.commit,
        b.pow.query,
        b.cap_height
    )
}

/// What a child reports.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct ChildOut {
    /// Each proof's prove time, ms.
    prove_ms: Vec<f64>,
    /// Each proof's time per phase ([`Phase::ALL`]'s order), ms (B only).
    phases_ms: Vec<Vec<f64>>,
    /// Each proof's bytes.
    bytes: Vec<usize>,
    /// The first proof's verification, ms.
    verify_ms: f64,
    /// The child's peak resident set, KiB.
    max_rss_kib: u64,
}

fn ms(d: std::time::Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

/// A warm-up proof, then `reps` proofs timed with their phases; the first
/// verified.
fn run_b(
    reps: usize,
    prove: &dyn Fn() -> Result<Vec<u8>, String>,
    verify: &dyn Fn(&[u8]) -> Result<(), String>,
) -> Result<ChildOut, String> {
    let mut out = ChildOut::default();
    prove()?;
    for rep in 0..reps {
        profile::reset();
        profile::switch(Phase::Witness);
        let t = Instant::now();
        let proof = prove()?;
        let wall = t.elapsed();
        let phases = profile::take();
        out.prove_ms.push(ms(wall));
        out.phases_ms.push(phases.iter().map(|&d| ms(d)).collect());
        out.bytes.push(proof.len());
        if rep == 0 {
            let t = Instant::now();
            verify(&proof)?;
            out.verify_ms = ms(t.elapsed());
        }
    }
    out.max_rss_kib = measure::max_rss_kib();
    Ok(out)
}

fn measure_b<S, EF>(cell: &Cell, reps: usize, bulk: BulkRng) -> Result<ChildOut, String>
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
{
    let c = tune_b::<S, EF>(cell)?;
    let v = generate::<S>(SEED);
    match cell.statement {
        Statement::Pol => {
            let p = BPol::<S, EF>::new(c.params, c.fri)
                .map_err(|e| format!("configuration: {e}"))?
                .with_bulk_rng(bulk);
            let x = &v.pol;
            run_b(
                reps,
                &|| {
                    p.prove(&x.public, &x.witness)
                        .map(|(proof, _)| proof)
                        .map_err(|e| format!("prove: {e}"))
                },
                &|proof| {
                    p.verify(&x.public, &x.outputs, proof)
                        .map_err(|e| format!("verify: {e}"))
                },
            )
        }
        _ => {
            let p = BTransfer::<S, EF>::new(c.params, c.fri)
                .map_err(|e| format!("configuration: {e}"))?
                .with_bulk_rng(bulk);
            let x = &v.transfer;
            run_b(
                reps,
                &|| {
                    p.prove(&x.public, &x.witness)
                        .map(|(proof, _)| proof)
                        .map_err(|e| format!("prove: {e}"))
                },
                &|proof| {
                    p.verify(&x.public, &x.outputs, proof)
                        .map_err(|e| format!("verify: {e}"))
                },
            )
        }
    }
}

fn measure_a(cell: &Cell, reps: usize, bulk: BulkRng) -> Result<ChildOut, String> {
    let spec = cell.a_spec();
    let row = pq_bench::evaluate(&spec, &rows::instance_of(spec.suite_ext, spec.statement));
    let params = row
        .params()
        .ok_or_else(|| format!("A: {}", row.status.reason()))?;
    let m = measure::measure_params(&spec, params, reps, bulk)?;
    Ok(ChildOut {
        prove_ms: m.proofs.iter().map(|p| p.prove_ms).collect(),
        phases_ms: Vec::new(),
        bytes: m.proofs.iter().map(|p| p.bytes).collect(),
        verify_ms: m.verify_ms.first().copied().unwrap_or_default(),
        max_rss_kib: m.max_rss_kib,
    })
}

fn child(prover: &str, key: &str, reps: usize, bulk: BulkRng) {
    let result = match Cell::from_key(key) {
        None => Err(format!("no cell {key}")),
        Some(cell) => match prover {
            "A" => measure_a(&cell, reps, bulk),
            _ => match cell.suite_ext {
                SuiteExt::KbP2Kb5 => measure_b::<KbP2, Kb5>(&cell, reps, bulk),
                SuiteExt::GlP2Gl3 => measure_b::<GlP2, Gl3>(&cell, reps, bulk),
                other => Err(format!("{other:?} is not profiled")),
            },
        },
    };
    println!(
        "{}",
        serde_json::to_string(&result).expect("serialize the measurement")
    );
}

// ---------------------------------------------------------------------------
// Pinning (as the matrix's children).

fn parse_cpus(list: &str) -> Option<Vec<usize>> {
    let mut cpus = Vec::new();
    for part in list.trim().split(',') {
        match part.split_once('-') {
            Some((a, b)) => cpus.extend(a.trim().parse::<usize>().ok()?..=b.trim().parse().ok()?),
            None => cpus.push(part.trim().parse().ok()?),
        }
    }
    (!cpus.is_empty()).then_some(cpus)
}

fn cpus_string(cpus: &[usize]) -> String {
    cpus.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

/// Pins this process (its calling thread, and every thread it starts from
/// now on) to `cpus`.
fn pin_to(cpus: &[usize]) -> Result<(), String> {
    // SAFETY: `cpu_set_t` is plain data, zeroed then filled by `CPU_SET` for
    // CPUs below `CPU_SETSIZE`; `sched_setaffinity` only reads it.
    let rc = unsafe {
        let mut set: libc::cpu_set_t = core::mem::zeroed();
        for &cpu in cpus {
            if cpu >= libc::CPU_SETSIZE as usize {
                return Err(format!("CPU {cpu} out of range"));
            }
            libc::CPU_SET(cpu, &mut set);
        }
        libc::sched_setaffinity(0, core::mem::size_of::<libc::cpu_set_t>(), &set)
    };
    if rc == 0 {
        Ok(())
    } else {
        Err(format!(
            "sched_setaffinity({}): {}",
            cpus_string(cpus),
            std::io::Error::last_os_error()
        ))
    }
}

// ---------------------------------------------------------------------------
// The run.

/// A thread configuration: label, `RAYON_NUM_THREADS`, pinned CPUs.
struct Threads {
    label: &'static str,
    rayon: usize,
    cpus: Vec<usize>,
}

fn thread_configs() -> Vec<Threads> {
    let p_cores = std::fs::read_to_string("/sys/devices/cpu_core/cpus")
        .ok()
        .and_then(|l| parse_cpus(&l))
        .unwrap_or_else(|| (0..16).collect());
    vec![
        Threads {
            label: "16t",
            rayon: p_cores.len(),
            cpus: p_cores.clone(),
        },
        Threads {
            label: "4t",
            rayon: WALLET_CPUS.len(),
            cpus: WALLET_CPUS.to_vec(),
        },
        Threads {
            label: "1t",
            rayon: 1,
            cpus: p_cores,
        },
    ]
}

fn spawn(
    prover: &str,
    cell: &Cell,
    threads: &Threads,
    bulk: BulkRng,
    reps: usize,
) -> Result<ChildOut, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let out = Command::new(exe)
        .args([
            "--child",
            prover,
            &cell.key(),
            "--reps",
            &reps.to_string(),
            "--rng",
            bulk.name(),
            "--pin",
            &cpus_string(&threads.cpus),
        ])
        .env("RAYON_NUM_THREADS", threads.rayon.to_string())
        .output()
        .map_err(|e| e.to_string())?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.lines().last().unwrap_or_default();
    match serde_json::from_str::<Result<ChildOut, String>>(line) {
        Ok(result) => result,
        Err(_) => Err(format!(
            "the child exited with {} ({})",
            out.status,
            String::from_utf8_lossy(&out.stderr)
                .lines()
                .last()
                .unwrap_or_default()
        )),
    }
}

fn median(v: &[f64]) -> f64 {
    if v.is_empty() {
        return f64::NAN;
    }
    let mut s = v.to_vec();
    s.sort_by(f64::total_cmp);
    let n = s.len();
    if n % 2 == 1 {
        s[n / 2]
    } else {
        (s[n / 2 - 1] + s[n / 2]) / 2.0
    }
}

fn header() -> String {
    let mut h = vec![
        "key",
        "statement",
        "suite",
        "ext",
        "regime",
        "log_blowup",
        "prover",
        "threads",
        "rng",
        "params",
        "queries",
        "composed_bits",
        "status",
        "reps",
        "prove_ms",
        "prove_ms_min",
        "prove_ms_max",
        "bytes",
        "verify_ms",
        "rss_mib",
    ]
    .into_iter()
    .map(str::to_string)
    .collect::<Vec<_>>();
    h.extend(Phase::ALL.iter().map(|p| format!("ph_{}", p.name())));
    h.push("ph_unaccounted".into());
    h.join(",")
}

fn row_key(cell: &Cell, prover: &str, threads: &str, bulk: BulkRng) -> String {
    format!("{}|{prover}|{threads}|{}", cell.key(), bulk.name())
}

struct Log {
    file: Option<std::fs::File>,
}

impl Log {
    fn line(&mut self, s: &str) {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_secs());
        let line = format!("{} {s}", utc(now));
        println!("{line}");
        if let Some(f) = &mut self.file {
            let _ = writeln!(f, "{line}");
            let _ = f.flush();
        }
    }
}

#[allow(clippy::too_many_lines)]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut reps = 7;
    let mut csv = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/benchmarks/2026-12-11-prover-b-profile.csv");
    let mut only: Option<String> = None;
    let mut threads_only: Option<Vec<String>> = None;
    let mut provers: Vec<String> = vec!["B".into(), "A".into()];
    let mut phase = "b-profile".to_string();
    let mut dry_run = false;
    let mut progress =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../target/pq-bench/progress.log");
    let mut child_of: Option<(String, String)> = None;
    let mut bulk = BulkRng::ChaCha12;
    let mut pin: Option<Vec<usize>> = None;
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        let mut val = || it.next().unwrap_or_else(|| panic!("{a}: a value"));
        match a.as_str() {
            "--reps" => reps = val().parse().expect("--reps"),
            "--csv" => csv = PathBuf::from(val()),
            "--only" => only = Some(val()),
            "--threads" => threads_only = Some(val().split(',').map(str::to_string).collect()),
            "--provers" => provers = val().split(',').map(str::to_string).collect(),
            "--phase" => phase = val(),
            "--dry-run" => dry_run = true,
            "--progress" => progress = PathBuf::from(val()),
            "--child" => {
                let prover = val();
                let key = it.next().expect("--child <prover> <key>");
                child_of = Some((prover, key));
            }
            "--rng" => bulk = BulkRng::from_name(&val()).expect("--rng"),
            "--pin" => pin = Some(parse_cpus(&val()).expect("--pin")),
            other => panic!("unknown argument {other}"),
        }
    }
    if let Some((prover, key)) = child_of {
        if let Some(cpus) = pin {
            pin_to(&cpus).expect("pin");
        }
        child(&prover, &key, reps, bulk);
        return;
    }

    let cells: Vec<Cell> = Cell::all()
        .into_iter()
        .filter(|c| only.as_ref().is_none_or(|o| c.key().contains(o.as_str())))
        .collect();
    let configs: Vec<Threads> = thread_configs()
        .into_iter()
        .filter(|t| {
            threads_only
                .as_ref()
                .is_none_or(|l| l.iter().any(|x| x == t.label))
        })
        .collect();
    // Both provers' configurations, printed first.
    let mut b_conf = Vec::new();
    let mut a_conf = Vec::new();
    for cell in &cells {
        let b = b_configured(cell);
        let spec = cell.a_spec();
        let a = pq_bench::evaluate(&spec, &rows::instance_of(spec.suite_ext, spec.statement));
        let a_str = a.params().map_or_else(
            || format!("A {}", a.status.reason()),
            |p| {
                format!(
                    "lb{} q{} g{}/{}/{}/{}/{} a1 f0 c0",
                    p.log_blowup,
                    p.num_queries,
                    p.lookup_pow_bits,
                    p.ood_pow_bits,
                    p.batch_pow_bits,
                    p.commit_pow_bits,
                    p.query_pow_bits
                )
            },
        );
        println!(
            "{:<45} B {:<36} A {}",
            cell.key(),
            b.as_ref().map_or_else(Clone::clone, |c| format!(
                "{} ({:.2} bits)",
                b_params_string(&c.params),
                c.composed_bits
            )),
            a_str
        );
        b_conf.push(b);
        a_conf.push((
            a.params().is_some(),
            a_str,
            a.params().map(|p| p.num_queries),
        ));
    }
    if dry_run {
        return;
    }

    let done: BTreeSet<String> = std::fs::read_to_string(&csv)
        .map(|s| {
            s.lines()
                .skip(1)
                .filter_map(|l| l.split(',').next().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    let new_file = !csv.exists();
    let mut out = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&csv)
        .expect("open the CSV");
    if new_file {
        writeln!(out, "{}", header()).expect("write");
    }
    if let Some(d) = progress.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    let mut log = Log {
        file: std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&progress)
            .ok(),
    };
    let total = cells.len() * configs.len() * provers.len() * BulkRng::ALL.len();
    log.line(&format!("[{phase}] start: {total} rows"));
    let start = Instant::now();
    let mut n = 0usize;
    let (mut measured, mut measured_secs) = (0usize, 0f64);
    for (ci, cell) in cells.iter().enumerate() {
        for threads in &configs {
            for prover in provers.iter().map(String::as_str) {
                // The generators alternate from cell to cell.
                let gens = if ci % 2 == 0 {
                    BulkRng::ALL
                } else {
                    [BulkRng::ALL[1], BulkRng::ALL[0]]
                };
                for bulk in gens {
                    n += 1;
                    let key = row_key(cell, prover, threads.label, bulk);
                    if done.contains(&key) {
                        continue;
                    }
                    let (params, queries, bits) = if prover == "B" {
                        match &b_conf[ci] {
                            Ok(c) => (
                                b_params_string(&c.params),
                                c.params.num_queries.to_string(),
                                format!("{:.2}", c.composed_bits),
                            ),
                            Err(e) => (e.clone(), String::new(), String::new()),
                        }
                    } else {
                        let (_, s, q) = &a_conf[ci];
                        (
                            s.clone(),
                            q.map(|q| q.to_string()).unwrap_or_default(),
                            String::new(),
                        )
                    };
                    let feasible = if prover == "B" {
                        b_conf[ci].is_ok()
                    } else {
                        a_conf[ci].0
                    };
                    let t = Instant::now();
                    let result = if feasible {
                        spawn(prover, cell, threads, bulk, reps)
                    } else {
                        Err("infeasible".into())
                    };
                    let secs = t.elapsed().as_secs_f64();
                    let mut fields = vec![
                        key.clone(),
                        cell.statement.name().into(),
                        cell.suite_ext.suite().into(),
                        cell.suite_ext.ext_name().into(),
                        regime_name(cell.regime).into(),
                        cell.log_blowup.to_string(),
                        prover.into(),
                        threads.label.into(),
                        bulk.name().into(),
                        params.replace(',', ";"),
                        queries.clone(),
                        bits,
                    ];
                    let summary = match &result {
                        Ok(m) => {
                            let p = median(&m.prove_ms);
                            let min = m.prove_ms.iter().copied().fold(f64::INFINITY, f64::min);
                            let max = m.prove_ms.iter().copied().fold(0.0, f64::max);
                            let bytes =
                                median(&m.bytes.iter().map(|&b| b as f64).collect::<Vec<_>>());
                            fields.extend([
                                "ok".into(),
                                m.prove_ms.len().to_string(),
                                format!("{p:.1}"),
                                format!("{min:.1}"),
                                format!("{max:.1}"),
                                format!("{bytes:.0}"),
                                format!("{:.2}", m.verify_ms),
                                format!("{:.0}", m.max_rss_kib as f64 / 1024.0),
                            ]);
                            if m.phases_ms.is_empty() {
                                fields.extend((0..=Phase::ALL.len()).map(|_| String::new()));
                            } else {
                                for i in 0..Phase::ALL.len() {
                                    let v: Vec<f64> = m.phases_ms.iter().map(|ph| ph[i]).collect();
                                    fields.push(format!("{:.2}", median(&v)));
                                }
                                let un: Vec<f64> = m
                                    .phases_ms
                                    .iter()
                                    .zip(&m.prove_ms)
                                    .map(|(ph, w)| w - ph.iter().sum::<f64>())
                                    .collect();
                                fields.push(format!("{:.2}", median(&un)));
                            }
                            measured += 1;
                            measured_secs += secs;
                            format!("→ {bytes:.0} B, prove {p:.0} ms (min {min:.0}, max {max:.0})")
                        }
                        Err(e) => {
                            fields.push(format!("error: {}", e.replace(',', ";")));
                            fields.extend((0..7 + Phase::ALL.len() + 1).map(|_| String::new()));
                            format!("→ {e}")
                        }
                    };
                    writeln!(out, "{}", fields.join(",")).expect("write");
                    out.flush().expect("flush");
                    let left = (total - n) as f64;
                    let eta = if measured == 0 {
                        "?".into()
                    } else {
                        hmm(measured_secs / measured as f64 * left)
                    };
                    log.line(&format!(
                        "[{phase}] {n}/{total} ({:.0}%) {} {} {} {} b={} {prover} {} {} q={queries} \
                         {summary} | elapsed {} ETA {eta}",
                        100.0 * n as f64 / total as f64,
                        cell.statement.name(),
                        cell.suite_ext.suite(),
                        cell.suite_ext.ext_name(),
                        regime_name(cell.regime),
                        1u64 << cell.log_blowup,
                        threads.label,
                        bulk.name(),
                        hmm(start.elapsed().as_secs_f64()),
                    ));
                }
            }
        }
    }
    log.line(&format!(
        "[{phase}] done: {total} rows, {}",
        hmm(start.elapsed().as_secs_f64())
    ));
}
