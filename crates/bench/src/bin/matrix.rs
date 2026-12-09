//! The benchmark matrix of prover A in zero knowledge: sizes every row with
//! `pq-security`, proves and measures the feasible ones, and appends each to
//! `<out>/2026-12-09-prover-a-matrix.csv` as it is done (a run resumes:
//! rows already in the CSV are skipped).
//!
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     [--query-pow 16] [--max-grinding 16] [--reps 3] [--out docs/benchmarks] \
//!     [--sections main,poq,baseline,grinding,fri-shape,model-check,fri-extended] [--dry-run]
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- \
//!     --sections air-opt [--reps 3] [--out docs/benchmarks]
//! cargo run --release -p pq-bench --bin matrix -- --markdown [--out docs/benchmarks]
//! ```
//!
//! - Every proven row is measured by two child processes of this binary (its
//!   peak memory is the child's `getrusage` maximum resident set): one with
//!   `RAYON_NUM_THREADS=1` making one proof, one with rayon's default pool
//!   making `--reps` proofs. The grinding trade-off is measured in the pool
//!   only.
//! - `--query-pow` and `--max-grinding` are the main matrix's budgets, passed
//!   to `pq_security::tune` (the query proof of work; the cap on every other
//!   site, also capped by the field's proof-of-work limit). The PoQ, FRI
//!   shape and grinding sections keep 16 / 16 (security review §4.8).
//! - A row whose configuration (statement, suite, extension, parameters) is
//!   already measured under another key copies that measurement.
//! - `--markdown` prints the document's tables from the CSV, the AIR
//!   optimization's table from its own CSV, the zero-knowledge accounting
//!   (D4's convention, the salt margins and the abort term, by the
//!   calculator) and the figures of the Winterfell comparison (the current
//!   winners).
//! - `--sections air-opt` (alone) re-measures, on the current AIR, the
//!   configurations `rows::air_opt_rows` picks from the matrix CSV, into
//!   `<out>/2026-12-09-prover-a-air-opt.csv`.
//! - Every finished row appends one line to `target/pq-bench/progress.log`
//!   (`--progress <path>` elsewhere; `tail -f` to follow a run): phase,
//!   count, row, bytes, prove times, elapsed time and ETA.

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use pq_bench::progress::{Done, Progress};
use pq_bench::rows::{self, FRI_TOP, MAX_GRINDING, QUERY_POW};
use pq_bench::table::{self, Record};
use pq_bench::{Instances, Measured, Row, Section, Spec, measure};

const STEM: &str = "2026-12-09-prover-a-matrix";
const AIR_OPT_STEM: &str = "2026-12-09-prover-a-air-opt";

struct Args {
    out: PathBuf,
    query_pow: usize,
    max_grinding: usize,
    reps: usize,
    sections: BTreeSet<Section>,
    dry_run: bool,
    markdown: bool,
    child: Option<String>,
    progress: PathBuf,
}

fn args() -> Args {
    let mut a = Args {
        out: PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks"),
        query_pow: QUERY_POW,
        max_grinding: MAX_GRINDING,
        reps: 3,
        sections: Section::ALL.into_iter().collect(),
        dry_run: false,
        markdown: false,
        child: None,
        progress: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/pq-bench/progress.log"),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().unwrap_or_else(|| panic!("{flag}: missing value"));
        match flag.as_str() {
            "--out" => a.out = PathBuf::from(value()),
            "--query-pow" => a.query_pow = value().parse().expect("--query-pow: bits"),
            "--max-grinding" => a.max_grinding = value().parse().expect("--max-grinding: bits"),
            "--reps" => a.reps = value().parse().expect("--reps: a count"),
            "--sections" => {
                a.sections = value()
                    .split(',')
                    .map(|s| Section::from_name(s).unwrap_or_else(|| panic!("section {s}")))
                    .collect();
            }
            "--dry-run" => a.dry_run = true,
            "--markdown" => a.markdown = true,
            "--child" => a.child = Some(value()),
            "--progress" => a.progress = PathBuf::from(value()),
            _ => panic!(
                "unknown flag {flag} (--out, --query-pow, --max-grinding, --reps, --sections, \
                 --dry-run, --markdown, --progress)"
            ),
        }
    }
    a
}

fn main() {
    let a = args();
    if let Some(key) = &a.child {
        child(key, a.reps);
        return;
    }
    if cfg!(debug_assertions) {
        eprintln!("warning: debug build; the matrix expects --release");
    }
    let csv = a.out.join(format!("{STEM}.csv"));
    if a.markdown {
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
        return;
    }
    if a.sections.contains(&Section::AirOpt) {
        assert_eq!(a.sections.len(), 1, "air-opt runs alone (its own CSV)");
        let v1 = table::read(&csv).expect("read the matrix CSV");
        let instances = Instances::build();
        let rows = rows::air_opt_rows(&instances, &v1);
        let mut run = Runner {
            csv: a.out.join(format!("{AIR_OPT_STEM}.csv")),
            reps: a.reps,
            dry_run: a.dry_run,
            records: Vec::new(),
            progress: Progress::open((!a.dry_run).then_some(a.progress.as_path())),
        };
        run.reload();
        run.all("air-opt", &rows);
        eprintln!("done: {}", run.csv.display());
        return;
    }
    let instances = Instances::build();
    let main = rows::main_rows(&instances, a.query_pow, a.max_grinding);
    // The other sections are built on the main table's budgets.
    let main16 = if (a.query_pow, a.max_grinding) == (QUERY_POW, MAX_GRINDING) {
        main.clone()
    } else {
        rows::main_rows(&instances, QUERY_POW, MAX_GRINDING)
    };
    let mut run = Runner {
        csv,
        reps: a.reps,
        dry_run: a.dry_run,
        records: Vec::new(),
        progress: Progress::open((!a.dry_run).then_some(a.progress.as_path())),
    };
    run.reload();
    if !a.dry_run {
        eprintln!("progress: {}", a.progress.display());
    }
    if a.sections.contains(&Section::Main) {
        run.all("main", &main);
    }
    if a.sections.contains(&Section::Poq) {
        run.all("poq", &rows::poq_rows(&instances));
    }
    if a.sections.contains(&Section::Baseline) {
        run.all("baseline", &rows::baseline_rows(&instances));
    }
    if a.sections.contains(&Section::Grinding) {
        run.all("grinding", &rows::grinding_rows(&instances, &main16));
    }
    let wants_extended = a.sections.contains(&Section::FriExtended);
    let cells = if a.sections.contains(&Section::FriShape) || wants_extended {
        rows::fri_cells(&instances, &main16)
    } else {
        Vec::new()
    };
    if a.sections.contains(&Section::FriShape) {
        run.top("fri-shape", &cells);
    }
    if a.sections.contains(&Section::ModelCheck) {
        run.all("model-check", &rows::model_check_rows(&instances));
    }
    if wants_extended {
        let extended = rows::fri_extended_cells(&instances, &main16, &cells);
        run.top("fri-extended", &extended);
    }
    eprintln!("done: {}", run.csv.display());
}

struct Runner {
    csv: PathBuf,
    reps: usize,
    dry_run: bool,
    records: Vec<Record>,
    progress: Progress,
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
                let one = if row.spec.section == Section::Grinding {
                    Ok(None)
                } else {
                    spawn(&key, 1, true).map(Some)
                };
                let pool = one.and_then(|one| spawn(&key, self.reps, false).map(|p| (one, p)));
                match pool {
                    Ok((one, pool)) => {
                        rec = table::record(row, one.as_ref(), Some(&pool));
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

/// Runs this binary as a child measuring `key` (`reps` proofs; one thread or
/// the default pool).
fn spawn(key: &str, reps: usize, one_thread: bool) -> Result<Measured, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut cmd = Command::new(exe);
    cmd.args(["--child", key, "--reps", &reps.to_string()]);
    if one_thread {
        cmd.env("RAYON_NUM_THREADS", "1");
    } else {
        cmd.env_remove("RAYON_NUM_THREADS");
    }
    let out = cmd.output().map_err(|e| e.to_string())?;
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

/// The child: sizes the row of `key` again and measures it; prints the
/// result as one JSON line.
fn child(key: &str, reps: usize) {
    let spec = Spec::from_key(key).unwrap_or_else(|| panic!("a row key: {key}"));
    let instance = instance(&spec);
    let row = pq_bench::evaluate(&spec, &instance);
    let result = if row.status.is_proven() {
        measure(&row, reps)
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
