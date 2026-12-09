//! The trace maps (`pq_bench::trace_map`).
//!
//! - The components of a map account for every used row of each part.
//! - The byte parts of a proof sum to `pq_security::size`'s total.
//! - Every image has one tooltip per hash call and gate-row run (and more:
//!   the coarse segments, padding, the column groups), its own background,
//!   a dark-mode style, and stays under 300 KB; its byte strip names the
//!   model.
//! - ZKTransfer on kb-rpo has a feasible smallest proof in every regime at
//!   the regimes' winning FRI shapes.
//! - Staleness: the committed document and images in `docs/benchmarks` are
//!   the generator's output, byte for byte (`trace_map --check` does the
//!   same from the command line).

use pq_bench::Statement;
use pq_bench::trace_map::{
    BYTE_PARTS, REGIME_SHAPES, STATEMENTS, SUITES, all_maps, byte_parts, capacity, components,
    files, map, smallest_bytes, svg, trace_only,
};
use pq_circuit::Part;

#[test]
fn components_cover_the_used_rows() {
    for &statement in &STATEMENTS {
        for suite in SUITES {
            let m = trace_only(statement, suite);
            let comps = components(&m.trace);
            let hash: usize = comps.iter().map(|(_, u)| u.hash_rows).sum();
            let gate: usize = comps.iter().map(|(_, u)| u.gate_rows).sum();
            assert_eq!(hash, m.trace.hash_rows, "{statement:?} {suite}");
            assert_eq!(gate, m.trace.gate_rows, "{statement:?} {suite}");
        }
    }
}

#[test]
fn images_have_tooltips_and_backgrounds() {
    for &statement in &STATEMENTS {
        for suite in SUITES {
            let m = trace_only(statement, suite);
            let image = svg(&m);
            let segments = m.trace.segments.len();
            assert!(
                image.matches("<title>").count() > segments,
                "{statement:?} {suite}: a tooltip per rectangle"
            );
            assert!(image.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\""));
            assert!(image.trim_end().ends_with("</svg>"));
            assert!(image.contains("class=\"bg\""), "its own background");
            assert!(image.contains("prefers-color-scheme: dark"));
            assert!(
                image.len() < 300_000,
                "{statement:?} {suite}: {} B",
                image.len()
            );
            // Every hash call is drawn.
            let calls = m
                .trace
                .segments
                .iter()
                .filter(|s| s.part == Part::Hash)
                .count();
            assert!(calls > 0);
        }
    }
}

#[test]
fn byte_strip_is_the_model() {
    let m = map(Statement::ZkTransfer, "kb-rpo");
    assert_eq!(m.bytes.len(), REGIME_SHAPES.len());
    let image = svg(&m);
    assert!(image.contains("model (pq-security size), within ±3 % of measured"));
    for part in BYTE_PARTS {
        assert!(image.contains(part), "{part}");
    }
    for (regime, b) in &m.bytes {
        let b = b.as_ref().unwrap_or_else(|| panic!("{regime:?}: feasible"));
        assert!(b.total() > 0.0);
    }
}

#[test]
fn byte_parts_sum_to_the_total() {
    let instance = pq_bench::trace_map::suite_instance(Statement::Pol, "gl-rpo");
    let b = smallest_bytes(
        Statement::Pol,
        "gl-rpo",
        &instance,
        REGIME_SHAPES[1].0,
        REGIME_SHAPES[1].1,
    )
    .expect("feasible");
    let s = pq_security::size::size(
        &pq_bench::rows::instance_of(b.suite_ext, Statement::Pol),
        &pq_security::FriShape {
            log_blowup: b.log_blowup,
            num_queries: b.queries,
            log_folding_factor: pq_bench::trace_map::LOG_ARITY,
            log_final_poly_len: pq_bench::trace_map::LOG_FINAL,
            cap_height: b.cap,
            grinding: pq_security::Grinding {
                lookup: b.grinding[0],
                ood: b.grinding[1],
                batch: b.grinding[2],
                commit_per_round: b.grinding[3],
                query: b.grinding[4],
            },
        },
        b.suite_ext.ext(),
        &b.suite_ext.hash(),
        &pq_bench::rows::zk_shape(b.suite_ext),
    )
    .expect("size");
    let parts: f64 = byte_parts(&s).iter().sum();
    assert!((parts - s.total()).abs() < 1e-6);
    assert!((b.total() - s.total()).abs() < 1e-6);
}

/// The committed trace maps are current: every file the generator writes
/// equals the committed one (a circuit, label or calculator change that
/// moves a figure fails here until the maps are regenerated).
#[test]
fn committed_maps_are_current() {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/benchmarks");
    let generated = files(&all_maps(), &capacity());
    assert_eq!(generated.len(), STATEMENTS.len() * SUITES.len() + 1);
    for (path, content) in generated {
        let committed = std::fs::read_to_string(dir.join(&path)).unwrap_or_default();
        assert!(
            committed == content,
            "{path} is stale: regenerate with `cargo run --release -p pq-bench --bin trace_map`"
        );
    }
}
