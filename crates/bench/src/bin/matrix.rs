//! The benchmark matrix of prover A in zero knowledge: sizes every row with
//! `pq-security`, proves and measures the feasible ones with both bulk
//! generators, and appends each to `<out>/<csv>.csv` as it is done (a run
//! resumes: rows already in the CSV are skipped). The CSV is
//! `2026-12-10-prover-a-fast` unless `--csv` names another; the dated
//! earlier CSVs are never written.
//!
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     [--query-pow 16] [--max-grinding 16] [--reps 3] [--out docs/benchmarks] [--csv <stem>] \
//!     [--sections main,poq,baseline,grinding,fri-shape,model-check,fri-extended,air-opt] \
//!     [--keys <row key>,… [--phase <name>]] [--pool-cpus 0-15|all] [--one-cpus 0-15|all] [--pool-only] \
//!     [--child-timeout 1800] [--dry-run]
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     --wallet [--pool-cpus 0,2,4,6] [--skip-over-budget] [--csv <stem>] [--reps 3]
//! cargo run --release -p pq-bench --bin matrix -- --markdown [--out docs/benchmarks]
//! ```
//!
//! - Every proven row is measured with each bulk generator of prover A
//!   (`BulkRng`: counter-mode Poseidon2 and ChaCha12), each by two child
//!   processes of this binary (its peak memory is the child's `getrusage`
//!   maximum resident set):
//!   - one with `RAYON_NUM_THREADS=1` making one proof ("1 thr"), pinned
//!     to the same performance cores (`--one-cpus` to set them,
//!     `--one-cpus all` to leave it unpinned, as the 2026-12-09 matrices
//!     were);
//!   - one on the pool making a warm-up proof then `--reps` proofs: the
//!     whole child process pinned (`sched_setaffinity`, before rayon
//!     starts) to the pool CPUs with `RAYON_NUM_THREADS` their count. The
//!     pool CPUs are the performance cores the kernel lists in
//!     `/sys/devices/cpu_core/cpus` (on the benchmark machine, an
//!     i9-13980HX, CPUs 0–15: 8 P-cores with their hyper-threads; the
//!     16 E-cores, CPUs 16–31, are left out), `--pool-cpus` to set them,
//!     `--pool-cpus all` for rayon's default pool unpinned (also the
//!     fallback on a machine without hybrid cores).
//!
//!   A child that runs longer than `--child-timeout` seconds (1 800 by
//!   default) is killed: its row is recorded unbuildable (`timeout`) and a
//!   `timeout` line goes to the progress log. A CPU list that is not online
//!   aborts the run before the first row.
//!
//!   The children of the two generators alternate from row to row. The
//!   row's prove times are the generator faster in the pool (column
//!   `fast_rng`), and each generator's own times are recorded
//!   (`prove_ms_1t_ctr`, `prove_ms_pool_ctr`, `prove_ms_1t_chacha`,
//!   `prove_ms_pool_chacha`). The grinding trade-off is measured in the pool
//!   only.
//! - `--pool-only` measures the pool children alone (both generators, the
//!   faster kept), as the grinding trade-off always is. Use it with
//!   `--keys` or `--csv`: alone it would append rows without one-thread
//!   times to the run's CSV, which a resumed run then takes as done.
//! - `--wallet` is the wallet pass: every row of the CSV measured by the
//!   run itself (not copied, not infeasible) is measured again by the pool
//!   child alone, pinned to `--pool-cpus` (by default
//!   `table::WALLET_CPUS`, CPUs 0, 2, 4, 6: four physical performance cores,
//!   no hyper-thread siblings) with `RAYON_NUM_THREADS` their count, both
//!   generators, the faster kept, as the phase `wallet-4t` (`--phase` to
//!   rename it) into `target/pq-bench/<phase>.csv` (resumable). It prints
//!   its time estimate first. Then the pass is merged into the CSV by key
//!   (`table::merge_wallet`): `prove_ms_4t`, `prove_ms_4t_ctr`,
//!   `prove_ms_4t_chacha`, `fast_rng_4t` and `within_budget` (PoL < 3 s,
//!   ZKTransfer < 15 s; copies take their source's); no other column is
//!   measured again or changed. `--skip-over-budget` leaves out the rows
//!   whose one-thread time over 4.5 is over twice their budget, recorded
//!   `skipped: over budget estimate`.
//! - Every section runs on the current AIR: the main matrix, PoQ, the
//!   baseline, the grinding trade-off, the FRI shape sweep and its top
//!   ranks, the model check, the extended sweep, and the AIR
//!   optimization's configurations (`rows::air_opt_rows`, picked from the
//!   AIR-version-1 matrix CSV `2026-12-09-prover-a-matrix.csv`). `--keys`
//!   measures the named rows alone, as the phase `--phase` (`keys` by
//!   default; `calibration` for a calibration run), into
//!   `target/pq-bench/<phase>.csv` unless `--csv` names a CSV, so that a
//!   calibration never lands in the run's CSV.
//! - `--query-pow` and `--max-grinding` are the main matrix's budgets, passed
//!   to `pq_security::tune` (the query proof of work; the cap on every other
//!   site, also capped by the field's proof-of-work limit). The PoQ, FRI
//!   shape and grinding sections keep 16 / 16 (security review §4.8).
//! - A row whose configuration (statement, suite, extension, parameters) is
//!   already measured under another key copies that measurement.
//! - `--markdown` prints the AIR-version-1 document's tables from its CSVs
//!   (`2026-12-09-prover-a-matrix.csv`, `2026-12-09-prover-a-air-opt.csv`):
//!   the matrix, the AIR optimization's table, the zero-knowledge
//!   accounting (D4's convention, the salt margins and the abort term, by
//!   the calculator) and the figures of the Winterfell comparison (the
//!   current winners).
//! - Every finished row appends one line to `target/pq-bench/progress.log`
//!   (`--progress <path>` elsewhere; `tail -f` to follow a run): phase,
//!   count, row, bytes, prove times (both generators), elapsed time, the
//!   phase's ETA and the whole run's.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use pq_bench::progress::{Done, Progress};
use pq_bench::rows::{self, FRI_TOP, MAX_GRINDING, QUERY_POW};
use pq_bench::table::{self, GeneratorRun, Record};
use pq_bench::{Instances, Measured, Row, Section, Spec, measure};
use pq_prover::BulkRng;

/// The AIR-version-1 matrix: the markdown's source and the AIR
/// optimization's row picker; never written.
const MATRIX_STEM: &str = "2026-12-09-prover-a-matrix";
const AIR_OPT_STEM: &str = "2026-12-09-prover-a-air-opt";
/// The CSV a run writes by default.
const FAST_STEM: &str = "2026-12-10-prover-a-fast";

struct Args {
    out: PathBuf,
    csv: String,
    /// Whether `--csv` was given.
    csv_set: bool,
    child_timeout: u64,
    query_pow: usize,
    max_grinding: usize,
    reps: usize,
    sections: BTreeSet<Section>,
    keys: Vec<String>,
    phase: String,
    pool_cpus: Option<Vec<usize>>,
    /// Whether `--pool-cpus` was given.
    pool_cpus_set: bool,
    one_cpus: Option<Vec<usize>>,
    pool_only: bool,
    wallet: bool,
    skip_over_budget: bool,
    dry_run: bool,
    markdown: bool,
    child: Option<String>,
    rng: BulkRng,
    pin: Option<Vec<usize>>,
    progress: PathBuf,
}

/// The CPUs of a list such as `0-15` or `0-7,16,18-19`.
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

/// The list form of `cpus`.
fn cpus_string(cpus: &[usize]) -> String {
    cpus.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

/// The performance cores of a hybrid CPU (`/sys/devices/cpu_core/cpus`, as
/// `lscpu` reports them), or `None` on a machine without the distinction.
fn performance_cores() -> Option<Vec<usize>> {
    let list = std::fs::read_to_string("/sys/devices/cpu_core/cpus").ok()?;
    parse_cpus(&list)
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

fn args() -> Args {
    let mut a = Args {
        out: PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks"),
        csv: FAST_STEM.to_string(),
        csv_set: false,
        child_timeout: 1800,
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        reps: 3,
        sections: Section::ALL.into_iter().chain([Section::AirOpt]).collect(),
        keys: Vec::new(),
        phase: "keys".to_string(),
        pool_cpus: performance_cores(),
        pool_cpus_set: false,
        one_cpus: performance_cores(),
        pool_only: false,
        wallet: false,
        skip_over_budget: false,
        dry_run: false,
        markdown: false,
        child: None,
        rng: BulkRng::CounterPoseidon2,
        pin: None,
        progress: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/pq-bench/progress.log"),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().unwrap_or_else(|| panic!("{flag}: missing value"));
        match flag.as_str() {
            "--out" => a.out = PathBuf::from(value()),
            "--csv" => {
                a.csv = value();
                a.csv_set = true;
            }
            "--child-timeout" => {
                a.child_timeout = value().parse().expect("--child-timeout: seconds");
            }
            "--query-pow" => a.query_pow = value().parse().expect("--query-pow: bits"),
            "--max-grinding" => a.max_grinding = value().parse().expect("--max-grinding: bits"),
            "--reps" => a.reps = value().parse().expect("--reps: a count"),
            "--sections" => {
                a.sections = value()
                    .split(',')
                    .map(|s| Section::from_name(s).unwrap_or_else(|| panic!("section {s}")))
                    .collect();
            }
            "--keys" => a.keys = value().split(',').map(str::to_string).collect(),
            "--phase" => a.phase = value(),
            "--pool-cpus" => {
                let v = value();
                a.pool_cpus_set = true;
                a.pool_cpus = if v == "all" {
                    None
                } else {
                    Some(parse_cpus(&v).unwrap_or_else(|| panic!("--pool-cpus: {v}")))
                };
            }
            "--one-cpus" => {
                let v = value();
                a.one_cpus = if v == "all" {
                    None
                } else {
                    Some(parse_cpus(&v).unwrap_or_else(|| panic!("--one-cpus: {v}")))
                };
            }
            "--pool-only" => a.pool_only = true,
            "--wallet" => a.wallet = true,
            "--skip-over-budget" => a.skip_over_budget = true,
            "--dry-run" => a.dry_run = true,
            "--markdown" => a.markdown = true,
            "--child" => a.child = Some(value()),
            "--rng" => {
                let v = value();
                a.rng = BulkRng::from_name(&v).unwrap_or_else(|| panic!("--rng: {v}"));
            }
            "--pin" => {
                let v = value();
                a.pin = Some(parse_cpus(&v).unwrap_or_else(|| panic!("--pin: {v}")));
            }
            "--progress" => a.progress = PathBuf::from(value()),
            _ => panic!(
                "unknown flag {flag} (--out, --csv, --query-pow, --max-grinding, --reps, \
                 --sections, --keys, --phase, --pool-cpus, --one-cpus, --pool-only, --wallet, \
                 --skip-over-budget, --child-timeout, --dry-run, --markdown, --progress)"
            ),
        }
    }
    a
}

fn main() {
    let mut a = args();
    if let Some(key) = &a.child {
        if let Some(cpus) = &a.pin {
            // Before anything starts a thread: rayon's workers inherit it.
            if let Err(e) = pin_to(cpus) {
                let result: Result<Measured, String> = Err(format!("{PIN_ERROR}{e}"));
                println!("{}", serde_json::to_string(&result).expect("serialize"));
                return;
            }
        }
        child(key, a.reps, a.rng);
        return;
    }
    if cfg!(debug_assertions) {
        eprintln!("warning: debug build; the matrix expects --release");
    }
    if a.markdown {
        markdown(&a);
        return;
    }
    if a.wallet {
        if !a.pool_cpus_set {
            a.pool_cpus = Some(table::WALLET_CPUS.to_vec());
        }
        if a.phase == "keys" {
            a.phase = "wallet-4t".to_string();
        }
        a.pool_only = true;
    }
    if !a.dry_run {
        for (what, cpus) in [("--pool-cpus", &a.pool_cpus), ("--one-cpus", &a.one_cpus)] {
            if let Some(cpus) = cpus {
                check_cpus(cpus).unwrap_or_else(|e| panic!("{what}: {e}"));
            }
        }
    }
    let csv = if a.wallet || (!a.keys.is_empty() && !a.csv_set) {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../../target/pq-bench/{}.csv", a.phase))
    } else {
        a.out.join(format!("{}.csv", a.csv))
    };
    let instances = Instances::build();
    let mut run = Runner {
        csv,
        child_timeout: std::time::Duration::from_secs(a.child_timeout),
        reps: a.reps,
        dry_run: a.dry_run,
        pool_cpus: a.pool_cpus.clone(),
        one_cpus: a.one_cpus.clone(),
        pool_only: a.pool_only,
        records: Vec::new(),
        progress: Progress::open((!a.dry_run).then_some(a.progress.as_path())),
        flip: false,
    };
    run.reload();
    if !a.dry_run {
        eprintln!("progress: {}", a.progress.display());
    }
    match &run.pool_cpus {
        Some(cpus) => eprintln!(
            "pool: {} threads pinned to CPUs {}",
            cpus.len(),
            cpus_string(cpus)
        ),
        None => eprintln!("pool: rayon's default pool, unpinned"),
    }
    match &run.one_cpus {
        _ if run.pool_only => eprintln!("one thread: not measured (pool only)"),
        Some(cpus) => eprintln!("one thread: pinned to CPUs {}", cpus_string(cpus)),
        None => eprintln!("one thread: unpinned"),
    }
    if run.pool_only {
        run.progress.pool_label = Some(
            run.pool_cpus
                .as_ref()
                .map_or("pool".to_string(), |c| format!("{}t", c.len())),
        );
    }
    if a.wallet {
        wallet(&a, &mut run, &instances);
        return;
    }
    if !a.keys.is_empty() {
        let rows: Vec<Row> = a
            .keys
            .iter()
            .map(|key| {
                let spec = Spec::from_key(key).unwrap_or_else(|| panic!("a row key: {key}"));
                pq_bench::evaluate(&spec, instances.get(spec.suite_ext, spec.statement))
            })
            .collect();
        run.progress.run_total(rows.len());
        run.all(&a.phase, &rows);
        eprintln!("done: {}", run.csv.display());
        return;
    }
    let has = |s: Section| a.sections.contains(&s);
    let main = rows::main_rows(&instances, a.query_pow, a.max_grinding);
    // The other sections are built on the main table's budgets.
    let main16 = if (a.query_pow, a.max_grinding) == (QUERY_POW, MAX_GRINDING) {
        main.clone()
    } else {
        rows::main_rows(&instances, QUERY_POW, MAX_GRINDING)
    };
    let poq = rows::poq_rows(&instances);
    let baseline = rows::baseline_rows(&instances);
    let grinding = if has(Section::Grinding) {
        rows::grinding_rows(&instances, &main16)
    } else {
        Vec::new()
    };
    let cells = if has(Section::FriShape) || has(Section::FriExtended) {
        rows::fri_cells(&instances, &main16)
    } else {
        Vec::new()
    };
    let model_check = rows::model_check_rows(&instances);
    let extended = if has(Section::FriExtended) {
        rows::fri_extended_cells(&instances, &main16, &cells)
    } else {
        Vec::new()
    };
    let air_opt = if has(Section::AirOpt) {
        let v1 = table::read(&a.out.join(format!("{MATRIX_STEM}.csv")))
            .expect("read the AIR-version-1 matrix CSV");
        rows::air_opt_rows(&instances, &v1)
    } else {
        Vec::new()
    };
    let top = |cells: &[rows::FriCell]| -> usize {
        cells.iter().map(|c| c.ranked.len().min(FRI_TOP)).sum()
    };
    let total = [
        (Section::Main, main.len()),
        (Section::Poq, poq.len()),
        (Section::Baseline, baseline.len()),
        (Section::Grinding, grinding.len()),
        (Section::FriShape, top(&cells)),
        (Section::ModelCheck, model_check.len()),
        (Section::FriExtended, top(&extended)),
        (Section::AirOpt, air_opt.len()),
    ]
    .into_iter()
    .filter(|(s, _)| has(*s))
    .map(|(_, n)| n)
    .sum();
    run.progress.run_total(total);
    if has(Section::Main) {
        run.all("main", &main);
    }
    if has(Section::Poq) {
        run.all("poq", &poq);
    }
    if has(Section::Baseline) {
        run.all("baseline", &baseline);
    }
    if has(Section::Grinding) {
        run.all("grinding", &grinding);
    }
    if has(Section::FriShape) {
        run.top("fri-shape", &cells);
    }
    if has(Section::ModelCheck) {
        run.all("model-check", &model_check);
    }
    if has(Section::FriExtended) {
        run.top("fri-extended", &extended);
    }
    if has(Section::AirOpt) {
        run.all("air-opt", &air_opt);
    }
    eprintln!("done: {}", run.csv.display());
}

/// The wallet pass (module documentation): measures the CSV's own measured
/// rows by the pool child alone into the runner's CSV, then merges them into
/// the CSV.
fn wallet(a: &Args, run: &mut Runner, instances: &Instances) {
    let main_csv = a.out.join(format!("{}.csv", a.csv));
    let mut records = table::read(&main_csv).expect("read the CSV");
    let measured: Vec<&Record> = records
        .iter()
        .filter(|r| !r.get("bytes_mean").is_empty() && r.get("measured_as").is_empty())
        .collect();
    let (skipped, kept): (Vec<&Record>, Vec<&Record>) = measured
        .into_iter()
        .partition(|r| a.skip_over_budget && table::over_budget_estimate(r));
    // Each generator's pool child makes a warm-up and `reps` proofs. The
    // estimate takes four threads at one thread's time over 3.6 (a
    // six-row calibration measured 3.4 to 4.1; the pool's time scaled by
    // the threads for the grinding trade-off's rows, which have none), plus
    // the setup and 0.7 s per child.
    let threads = run.pool_cpus.as_ref().map_or(16, Vec::len) as f64;
    let estimate: f64 = kept
        .iter()
        .map(|r| {
            let four = r
                .num("prove_ms_1t")
                .map(|t| t / 3.6_f64.min(threads))
                .or_else(|| r.num("prove_ms_pool").map(|t| t * 16.0 / threads))
                .unwrap_or_default();
            2.0 * ((a.reps + 1) as f64 * four + r.num("setup_ms").unwrap_or_default() + 700.0)
        })
        .sum();
    eprintln!(
        "wallet pass: {} rows to measure ({} skipped as over twice the budget), \
         estimated {:.1} h; into {}",
        kept.len(),
        skipped.len(),
        estimate / 3.6e6,
        run.csv.display()
    );
    let rows: Vec<Row> = kept
        .iter()
        .map(|r| {
            let key = r.get("key");
            let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
            pq_bench::evaluate(&spec, instances.get(spec.suite_ext, spec.statement))
        })
        .collect();
    if run.dry_run {
        return;
    }
    run.progress.run_total(rows.len());
    run.all(&a.phase, &rows);
    let pass = table::read(&run.csv).expect("read the pass's CSV");
    let merged = table::merge_wallet(&mut records, &pass, a.skip_over_budget);
    table::write(&main_csv, &records).expect("rewrite the CSV");
    eprintln!(
        "merged: {merged} records with four-thread times into {}",
        main_csv.display()
    );
}

/// The AIR-version-1 document's tables (module documentation).
fn markdown(a: &Args) {
    let csv = a.out.join(format!("{MATRIX_STEM}.csv"));
    let records = table::read(&csv).expect("read the CSV");
    print!("{}", pq_bench::report::markdown(&records, &a.out));
    // The committed matrix describes AIR version 1.
    let instances = Instances::air_v1();
    let main = rows::main_rows(&instances, QUERY_POW, MAX_GRINDING);
    println!("\n## FRI shape landscape (expected bytes, cap 0)\n");
    print!("{}", pq_bench::report::landscape(&instances, &main));
    println!("\n## Blowup landscape (expected bytes (queries), cap 0)\n");
    print!("{}", pq_bench::report::blowup_landscape(&instances, &main));
    let cells = rows::fri_cells(&instances, &main);
    let extended = rows::fri_extended_cells(&instances, &main, &cells);
    println!("\n## Extended scan (expected bytes, cap 0)\n");
    print!("{}", pq_bench::report::extended_scan(&instances, &extended));
    let air_opt = a.out.join(format!("{AIR_OPT_STEM}.csv"));
    let after = if air_opt.exists() {
        let after = table::read(&air_opt).expect("read the AIR optimization CSV");
        println!("\n## AIR optimization\n");
        print!("{}", pq_bench::report::air_optimization(&records, &after));
        after
    } else {
        Vec::new()
    };
    println!("\n## Zero-knowledge accounting\n");
    print!("{}", pq_bench::report::zk_accounting(&records, &after));
    println!("\n## Comparison with the earlier Winterfell exploration\n");
    print!(
        "{}",
        pq_bench::report::winterfell_comparison(&records, &after)
    );
}

struct Runner {
    csv: PathBuf,
    reps: usize,
    dry_run: bool,
    /// The pool children's CPUs (`None`: rayon's default pool, unpinned).
    pool_cpus: Option<Vec<usize>>,
    /// The one-thread children's CPUs (`None`: unpinned).
    one_cpus: Option<Vec<usize>>,
    /// Whether every row is measured by the pool children alone.
    pool_only: bool,
    /// The longest a child may run.
    child_timeout: std::time::Duration,
    records: Vec<Record>,
    progress: Progress,
    /// Whether the next measured row runs ChaCha12's children first.
    flip: bool,
}

impl Runner {
    fn reload(&mut self) {
        self.records = table::read(&self.csv).expect("read the CSV");
    }

    /// The top [`FRI_TOP`] buildable shapes of every cell, by expected bytes:
    /// an unbuildable one is recorded and the next one taken.
    fn top(&mut self, phase: &str, cells: &[rows::FriCell]) {
        let total = cells.iter().map(|c| c.ranked.len().min(FRI_TOP)).sum();
        self.progress.phase(phase, total);
        for cell in cells {
            let mut buildable = 0;
            for row in &cell.ranked {
                if buildable == FRI_TOP {
                    break;
                }
                let rec = self.row(row);
                if rec.is_some_and(|r| r.get("status") == "feasible") || self.dry_run {
                    buildable += 1;
                }
            }
        }
    }

    fn all(&mut self, phase: &str, rows: &[Row]) {
        self.progress.phase(phase, rows.len());
        for row in rows {
            self.row(row);
        }
    }

    /// Records `row` unless it is already in the CSV; its record.
    fn row(&mut self, row: &Row) -> Option<Record> {
        let key = row.spec.key();
        if let Some(r) = self.records.iter().find(|r| r.get("key") == key) {
            let r = r.clone();
            self.progress.row(&r, Done::Resumed);
            return Some(r);
        }
        let mut rec = table::record(row, None, None);
        if self.dry_run {
            eprintln!(
                "{key}: {} {} ({:.0} B expected)",
                row.status.name(),
                row.status.reason(),
                row.model_bytes()
            );
            return None;
        }
        let mut done = Done::Skipped;
        if row.status.is_proven() {
            let params = table::params_string(row);
            let same = self.records.iter().find(|r| {
                r.get("params") == params
                    && r.get("statement") == rec.get("statement")
                    && r.get("suite") == rec.get("suite")
                    && r.get("ext") == rec.get("ext")
                    && !r.get("bytes_mean").is_empty()
            });
            if let Some(same) = same {
                let same = same.clone();
                table::copy_measurement(&mut rec, &same);
                done = Done::Copied;
                eprintln!("{key}: as {}", same.get("key"));
            } else {
                let t = std::time::Instant::now();
                let pool_only = self.pool_only || row.spec.section == Section::Grinding;
                match self.measure_generators(&key, pool_only) {
                    Ok(runs) => {
                        rec = table::record_generators(row, &runs);
                        done = Done::Measured(t.elapsed().as_secs_f64());
                        eprintln!(
                            "{key}: {} B (model {} B, {} %), {:.0} s",
                            rec.get("bytes_mean"),
                            rec.get("model_bytes"),
                            rec.get("model_err_pct"),
                            t.elapsed().as_secs_f64()
                        );
                    }
                    Err(e) => {
                        assert!(
                            !e.starts_with(PIN_ERROR),
                            "{key}: {e} (aborting: no row can be measured)"
                        );
                        if e.starts_with(TIMEOUT) {
                            self.progress.note(&format!("{key}: {e}"));
                        }
                        let mut failed = row.clone();
                        failed.status = pq_bench::Status::Unbuildable(e.clone());
                        rec = table::record(&failed, None, None);
                        done = Done::Measured(t.elapsed().as_secs_f64());
                        eprintln!("{key}: unbuildable: {e}");
                    }
                }
            }
        } else {
            eprintln!("{key}: {} ({})", row.status.name(), row.status.reason());
        }
        table::append(&self.csv, &rec).expect("append to the CSV");
        self.progress.row(&rec, done);
        self.records.push(rec.clone());
        Some(rec)
    }
}

impl Runner {
    /// The children of row `key` for each bulk generator, alternating which
    /// goes first from row to row: one thread (unless `pool_only`), then the
    /// pool, each generator in turn.
    fn measure_generators(
        &mut self,
        key: &str,
        pool_only: bool,
    ) -> Result<Vec<GeneratorRun>, String> {
        let mut order = BulkRng::ALL;
        if self.flip {
            order.reverse();
        }
        self.flip = !self.flip;
        let mut ones = Vec::new();
        for bulk in order {
            ones.push(if pool_only {
                None
            } else {
                Some(spawn(
                    key,
                    1,
                    Threads::One(self.one_cpus.as_deref()),
                    bulk,
                    self.child_timeout,
                )?)
            });
        }
        let mut runs = Vec::new();
        for (bulk, one) in order.into_iter().zip(ones) {
            let pool = spawn(
                key,
                self.reps,
                Threads::Pool(self.pool_cpus.as_deref()),
                bulk,
                self.child_timeout,
            )?;
            runs.push(GeneratorRun { bulk, one, pool });
        }
        Ok(runs)
    }
}

/// The threads of a child.
#[derive(Clone, Copy)]
enum Threads<'a> {
    /// One thread, pinned to the CPUs if any.
    One(Option<&'a [usize]>),
    /// The pool: as many threads as the CPUs, pinned to them; rayon's
    /// default pool, unpinned, without.
    Pool(Option<&'a [usize]>),
}

/// The prefix of a child's error when it could not pin itself.
const PIN_ERROR: &str = "pin: ";
/// The prefix of the error of a child killed after the timeout.
const TIMEOUT: &str = "timeout";

/// Checks that every CPU of `cpus` is online
/// (`/sys/devices/system/cpu/online`) and that a thread can be pinned to
/// them.
fn check_cpus(cpus: &[usize]) -> Result<(), String> {
    if let Ok(list) = std::fs::read_to_string("/sys/devices/system/cpu/online") {
        let online = parse_cpus(&list).ok_or_else(|| format!("online CPUs: {list:?}"))?;
        if let Some(cpu) = cpus.iter().find(|c| !online.contains(c)) {
            return Err(format!("CPU {cpu} is not online ({})", list.trim()));
        }
    }
    let cpus = cpus.to_vec();
    std::thread::spawn(move || pin_to(&cpus))
        .join()
        .map_err(|_| "the pinning test panicked".to_string())?
}

/// Runs this binary as a child measuring `key` with the bulk generator
/// `bulk` (`reps` proofs) on `threads`; killed after `timeout`.
fn spawn(
    key: &str,
    reps: usize,
    threads: Threads,
    bulk: BulkRng,
    timeout: std::time::Duration,
) -> Result<Measured, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = Command::new(exe);
    cmd.args([
        "--child",
        key,
        "--reps",
        &reps.to_string(),
        "--rng",
        bulk.name(),
    ]);
    match threads {
        Threads::One(cpus) => {
            cmd.env("RAYON_NUM_THREADS", "1");
            if let Some(cpus) = cpus {
                cmd.args(["--pin", &cpus_string(cpus)]);
            }
        }
        Threads::Pool(Some(cpus)) => {
            cmd.env("RAYON_NUM_THREADS", cpus.len().to_string());
            cmd.args(["--pin", &cpus_string(cpus)]);
        }
        Threads::Pool(None) => {
            cmd.env_remove("RAYON_NUM_THREADS");
        }
    }
    let out = output_within(cmd, timeout)?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let line = stdout.lines().last().unwrap_or_default();
    match serde_json::from_str::<Result<Measured, String>>(line) {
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

/// The output of `cmd`, or an `Err` starting with [`TIMEOUT`] once it has
/// run for `timeout` (the child is then killed).
fn output_within(
    mut cmd: Command,
    timeout: std::time::Duration,
) -> Result<std::process::Output, String> {
    use std::io::Read;
    use std::process::Stdio;
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let read = |mut pipe: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = pipe.read_to_end(&mut buf);
            buf
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            break status;
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "{TIMEOUT} after {} s (child killed)",
                timeout.as_secs()
            ));
        }
        std::thread::sleep(std::time::Duration::from_millis(100));
    };
    Ok(std::process::Output {
        status,
        stdout: stdout.join().unwrap_or_default(),
        stderr: stderr.join().unwrap_or_default(),
    })
}

/// The child: sizes the row of `key` again and measures it with the bulk
/// generator `bulk`; prints the result as one JSON line.
fn child(key: &str, reps: usize, bulk: BulkRng) {
    let spec = Spec::from_key(key).unwrap_or_else(|| panic!("a row key: {key}"));
    let instance = instance(&spec);
    let row = pq_bench::evaluate(&spec, &instance);
    let result = if row.status.is_proven() {
        measure(&row, reps, bulk)
    } else {
        Err(format!("not proven: {}", row.status.reason()))
    };
    println!(
        "{}",
        serde_json::to_string(&result).expect("serialize the measurement")
    );
}

/// The instance of `spec`'s statement (only its circuit built).
fn instance(spec: &Spec) -> pq_security::Instance {
    pq_bench::rows::instance_of(spec.suite_ext, spec.statement)
}
