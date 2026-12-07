//! Writes the preliminary per-suite hash AIR cost table (`pq_air::costs`):
//! `<out>/2026-12-07-hash-air-costs.md` and `.csv`.
//!
//! ```text
//! cargo run --release -p pq-air --features parallel,test-config --bin hash_costs -- \
//!     [--log-perms 8,10,12] [--reps 3] [--out docs/benchmarks]
//! ```
//!
//! The binary requires `test-config`: the table's Keccak reference column
//! (reference only; Keccak is not a permitted proof hash). Without
//! `--features parallel` only the one-thread rows are measured.

use std::path::PathBuf;

use pq_air::costs::{available_threads, csv, markdown, measure_all, shapes};

const STEM: &str = "2026-12-07-hash-air-costs";

fn main() {
    let mut log_perms = vec![8, 10, 12];
    let mut reps = 3;
    let mut out = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks");
    let mut args = std::env::args().skip(1);
    while let Some(flag) = args.next() {
        let value = args
            .next()
            .unwrap_or_else(|| panic!("{flag}: missing value"));
        match flag.as_str() {
            "--log-perms" => {
                log_perms = value
                    .split(',')
                    .map(|k| k.parse().expect("--log-perms: integers"))
                    .collect();
            }
            "--reps" => reps = value.parse().expect("--reps: an integer"),
            "--out" => out = PathBuf::from(value),
            _ => panic!("unknown flag {flag} (--log-perms, --reps, --out)"),
        }
    }
    if cfg!(debug_assertions) {
        eprintln!("warning: debug build; the table expects --release");
    }

    let shapes = shapes();
    let rows = measure_all(&log_perms, reps, &available_threads());
    let machine = machine(reps);
    std::fs::create_dir_all(&out).expect("output directory");
    let md = out.join(format!("{STEM}.md"));
    let csv_path = out.join(format!("{STEM}.csv"));
    std::fs::write(&md, markdown(&shapes, &rows, &machine)).expect("write the table");
    std::fs::write(&csv_path, csv(&shapes, &rows)).expect("write the CSV");
    println!("{}\n{}", md.display(), csv_path.display());
}

/// The CPU model, the hardware threads, the OS and the number of runs.
fn machine(reps: usize) -> String {
    let cpu = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|info| {
            info.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1))
                .map(|m| m.trim().to_string())
        })
        .unwrap_or_else(|| "unknown CPU".to_string());
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    format!(
        "{cpu}, {threads} hardware threads, {} {}; median of {reps} runs",
        std::env::consts::OS,
        std::env::consts::ARCH
    )
}
