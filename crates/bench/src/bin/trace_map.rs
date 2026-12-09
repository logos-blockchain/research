//! Writes the trace maps (`pq_bench::trace_map`): one SVG per statement and
//! suite in `<out>/trace-maps/`, and `<out>/2026-12-09-trace-maps.md`.
//!
//! ```text
//! cargo run --release -p pq-bench --bin trace_map -- [--out docs/benchmarks] [--check]
//! ```
//!
//! `--check` writes nothing: it exits with an error if a committed file
//! differs from the generator's.
//!
//! Nothing is proven: the circuits are built, their labels read, and the
//! byte strips sized by `pq-security`.

use std::path::PathBuf;

use pq_bench::trace_map::{all_maps, capacity, files};

fn main() {
    let mut out = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks");
    let mut check = false;
    let mut args = std::env::args().skip(1);
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--check" => check = true,
            "--out" => {
                let value = args.next().expect("--out: missing value");
                out = PathBuf::from(value);
            }
            _ => panic!("unknown flag {flag} (--out, --check)"),
        }
    }
    let generated = files(&all_maps(), &capacity());
    if check {
        let stale: Vec<&str> = generated
            .iter()
            .filter(|(path, content)| {
                std::fs::read_to_string(out.join(path)).ok().as_deref() != Some(content.as_str())
            })
            .map(|(path, _)| path.as_str())
            .collect();
        if stale.is_empty() {
            println!("{} files up to date", generated.len());
            return;
        }
        eprintln!("stale (regenerate with the binary): {}", stale.join(", "));
        std::process::exit(1);
    }
    std::fs::create_dir_all(out.join("trace-maps")).expect("output directory");
    for (path, content) in &generated {
        let path = out.join(path);
        std::fs::write(&path, content).expect("write a generated file");
        println!("{}", path.display());
    }
}
