//! Writes the trace maps (`pq_bench::trace_map`): one SVG per statement and
//! suite in `<out>/trace-maps/`, and `<out>/2026-12-09-trace-maps.md`.
//!
//! ```text
//! cargo run --release -p pq-bench --bin trace_map -- [--out docs/benchmarks]
//! ```
//!
//! Nothing is proven: the circuits are built, their labels read, and the
//! byte strips sized by `pq-security`.

use std::path::PathBuf;

use pq_bench::trace_map::{all_maps, capacity, file_stem, markdown, svg};

const STEM: &str = "2026-12-09-trace-maps";

fn main() {
    let mut out = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks");
    let mut args = std::env::args().skip(1);
    while let Some(flag) = args.next() {
        let value = args
            .next()
            .unwrap_or_else(|| panic!("{flag}: missing value"));
        match flag.as_str() {
            "--out" => out = PathBuf::from(value),
            _ => panic!("unknown flag {flag} (--out)"),
        }
    }
    let maps = all_maps();
    let dir = out.join("trace-maps");
    std::fs::create_dir_all(&dir).expect("output directory");
    for m in &maps {
        let path = dir.join(format!("{}.svg", file_stem(m.statement, m.suite)));
        std::fs::write(&path, svg(m)).expect("write an image");
        println!("{}", path.display());
    }
    let md = out.join(format!("{STEM}.md"));
    std::fs::write(&md, markdown(&maps, &capacity())).expect("write the document");
    println!("{}", md.display());
}
