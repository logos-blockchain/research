//! Tests of the component labels (`CircuitBuilder::scoped`): metadata on the
//! gate rows and hash calls that the trace maps draw, and nothing else.
//!
//! - A scope labels every gate row (range checks included) and hash call
//!   recorded inside it with its path; scopes nest, `" / "` in a label
//!   splits it into nested parts, and a Merkle path labels each level.
//! - The labels change nothing of the circuit: the same circuit with and
//!   without scopes has the same digest input, preprocessed trace, periodic
//!   columns, shape and trace. The statement circuits' digests
//!   (`transcript.rs`, `circuit_digest_golden`) and proof bytes
//!   (`proof_bytes.rs`) are pinned as before: those pins are unchanged.
//!   The preprocessed trace of every statement circuit is pinned too
//!   (`PREPROCESSED`: its shape and a fingerprint of its values), so the
//!   preprocessed columns, which the digest leaves out (their commitment is
//!   the verifier key's), are covered for all twelve circuits.
//! - The trace map of a circuit covers its gate rows and hash permutations
//!   exactly, in order.
//! - Every gate row and hash call of every statement circuit carries a label
//!   whose component is one of `statements::COMPONENTS` (no unlabelled area).

use p3_air::BaseAir;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use pq_air::{AirSuite, PermutationAir};
use pq_circuit::statements::COMPONENTS;
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::{transfer_circuit, transfer_circuit_for};
use pq_circuit::{Circuit, CircuitBuilder, Part, Wire};
use pq_primitives::{Dst, GlP2, GlRpo, KbP2, KbRpo};
use pq_statements::transfer::TransferShape;

/// A small circuit with gates, range checks, a sponge and a 3-level Merkle
/// path; with `labels`, inside scopes.
fn small<S: AirSuite>(labels: bool) -> Circuit<S> {
    let mut b = CircuitBuilder::<S>::new();
    let scoped =
        |b: &mut CircuitBuilder<S>, label: &str, f: &mut dyn FnMut(&mut CircuitBuilder<S>)| {
            if labels {
                b.scoped(label, |b| f(b));
            } else {
                f(b);
            }
        };
    let p = b.public(1)[0];
    let a = b.witness();
    // Row 0: outside any scope.
    let c = b.mul(a, p);
    let mut x: Vec<Wire> = Vec::new();
    scoped(&mut b, "ranges / value", &mut |b| {
        b.range_bits(a, 12);
    });
    scoped(&mut b, "outer", &mut |b| {
        let inner = |b: &mut CircuitBuilder<S>| {
            let d = b.add(c, a);
            b.assert_bool(d);
        };
        if labels {
            b.scoped("inner", inner);
        } else {
            inner(b);
        }
    });
    scoped(&mut b, "paths / input 0", &mut |b| {
        let input: Vec<Wire> = (0..3).map(|_| b.witness()).collect();
        let leaf = b.hash(Dst::Kdf, &input);
        let siblings: Vec<Vec<Wire>> = (0..3)
            .map(|_| (0..S::DIGEST_LEN).map(|_| b.witness()).collect())
            .collect();
        let bits: Vec<Wire> = (0..3).map(|_| b.witness()).collect();
        let root = b.merkle_root(&leaf, &siblings, &bits);
        x = root.digest.clone();
    });
    let out = b.public(S::DIGEST_LEN);
    for (&r, &o) in x.iter().zip(&out) {
        b.assert_eq(r, o);
    }
    b.build()
}

fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|s| (*s).to_string()).collect()
}

fn scoped_labels_on<S: AirSuite>() {
    let c = small::<S>(true);
    // mul: one gate, unlabelled.
    assert!(c.gate_row_label(0).is_empty());
    // range_bits(·, 12): the decomposition gate, two byte checks, the top
    // byte's shift gate and its check.
    for row in 1..6 {
        assert_eq!(
            c.gate_row_label(row),
            path(&["ranges", "value"]),
            "row {row}"
        );
    }
    // add (one gate) and assert_bool, in the nested scope.
    for row in 6..8 {
        assert_eq!(
            c.gate_row_label(row),
            path(&["outer", "inner"]),
            "row {row}"
        );
    }
    // The digest checks after the scopes: unlabelled.
    assert!(c.gate_row_label(8).is_empty());
    // The leaf call, then one call per level.
    assert_eq!(c.hash_call_label(0), path(&["paths", "input 0"]));
    for level in 0..3 {
        let level_label = format!("level {level}");
        assert_eq!(
            c.hash_call_label(1 + level),
            path(&["paths", "input 0", &level_label])
        );
    }
}

#[test]
fn scoped_labels_rows_and_calls() {
    scoped_labels_on::<GlP2>();
    scoped_labels_on::<GlRpo>();
    scoped_labels_on::<KbP2>();
    scoped_labels_on::<KbRpo>();
}

fn same_circuit<S: AirSuite>() {
    let (with, without) = (small::<S>(true), small::<S>(false));
    assert_eq!(with.digest_input(), without.digest_input());
    assert_eq!(with.shape(), without.shape());
    assert_eq!(
        with.air()
            .preprocessed_trace()
            .expect("preprocessed")
            .values,
        without
            .air()
            .preprocessed_trace()
            .expect("preprocessed")
            .values
    );
    assert_eq!(
        BaseAir::<S::F>::periodic_columns(with.air()),
        BaseAir::<S::F>::periodic_columns(without.air())
    );
    let publics: Vec<S::F> = (0..with.num_public()).map(|_| S::F::ZERO).collect();
    let witness: Vec<S::F> = (0..with.num_witness()).map(|_| S::F::ZERO).collect();
    // The trace generator runs whatever the values (the bus may not
    // balance: only the cells are compared).
    let (a, b) = (
        with.trace(&publics, &witness).expect("trace"),
        without.trace(&publics, &witness).expect("trace"),
    );
    assert_eq!(a.main.values, b.main.values);
}

#[test]
fn labels_are_metadata_only() {
    same_circuit::<GlP2>();
    same_circuit::<GlRpo>();
    same_circuit::<KbP2>();
    same_circuit::<KbRpo>();
}

fn map_covers<S: AirSuite>(c: &Circuit<S>) {
    let map = c.trace_map();
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(map.height, shape.rows);
    assert_eq!(map.rows_per_permutation, rpp);
    assert_eq!(map.gate_rows, shape.used_gate_rows);
    assert_eq!(map.hash_rows, shape.used_hash_rows);
    assert_eq!(map.hash_columns + map.gate_columns, shape.main);
    let (mut gate_at, mut hash_at, mut calls) = (0, 0, 0);
    for seg in &map.segments {
        match seg.part {
            Part::Gate => {
                assert_eq!(seg.rows.start, gate_at);
                assert!(seg.rows.end > seg.rows.start);
                assert_eq!(seg.permutations, 0);
                gate_at = seg.rows.end;
            }
            Part::Hash => {
                assert_eq!(seg.rows.start, hash_at);
                assert_eq!(seg.rows.len(), seg.permutations * rpp);
                assert_eq!(seg.label, c.hash_call_label(calls));
                hash_at = seg.rows.end;
                calls += 1;
            }
        }
    }
    assert_eq!(gate_at, shape.used_gate_rows);
    assert_eq!(hash_at, shape.used_hash_rows);
    assert_eq!(calls, c.hash_schedule().len());
}

#[test]
fn trace_map_covers_the_trace() {
    map_covers(&small::<GlP2>(true));
    map_covers(&small::<KbRpo>(true));
    map_covers(&transfer_circuit::<GlRpo>());
    map_covers(&pol_circuit::<KbP2>());
}

/// Every gate row and hash call of `c` is labelled, its component one of
/// `COMPONENTS`.
fn all_labelled<S: AirSuite>(name: &str, c: &Circuit<S>) {
    let check = |what: &str, label: &[String]| {
        assert!(
            !label.is_empty(),
            "{name} on {}: {what} unlabelled",
            S::NAME
        );
        assert!(
            COMPONENTS.contains(&label[0].as_str()),
            "{name} on {}: {what}: component {:?} not in COMPONENTS",
            S::NAME,
            label[0]
        );
        assert!(
            label.len() >= 2,
            "{name} on {}: {what}: no section in {label:?}",
            S::NAME
        );
    };
    for row in 0..c.shape().used_gate_rows {
        check(&format!("gate row {row}"), c.gate_row_label(row));
    }
    for call in 0..c.hash_schedule().len() {
        check(&format!("hash call {call}"), c.hash_call_label(call));
    }
}

fn statements_labelled<S: AirSuite>() {
    all_labelled("ZKTransfer", &transfer_circuit::<S>());
    all_labelled(
        "ZKTransfer (5, 9)",
        &transfer_circuit_for::<S>(TransferShape {
            inputs: 5,
            outputs: 9,
        }),
    );
    all_labelled("PoL", &pol_circuit::<S>());
    all_labelled("PoQ", &poq_circuit::<S>());
}

#[test]
fn every_statement_row_labelled() {
    statements_labelled::<GlP2>();
    statements_labelled::<GlRpo>();
    statements_labelled::<KbP2>();
    statements_labelled::<KbRpo>();
}

// ---------------------------------------------------------------------------
// The statement circuits' preprocessed traces

/// FNV-1a, 64 bits, over the canonical values (little-endian bytes).
fn fnv1a(values: impl Iterator<Item = u64>) -> u64 {
    values
        .flat_map(u64::to_le_bytes)
        .fold(0xcbf2_9ce4_8422_2325, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
        })
}

/// The preprocessed trace of every statement circuit and suite: `(statement,
/// suite, width, height, FNV-1a of the row-major values)`. Labels, and any
/// refactor that keeps the AIR, leave it unchanged; a deliberate change of
/// the preprocessed columns re-pins it (the circuit digest's version rule,
/// `transcript.rs`, applies: the verifier key changes).
#[rustfmt::skip]
const PREPROCESSED: &[(&str, &str, usize, usize, u64)] = &[
    ("ZKTransfer", "gl-p2", 34, 8192, 0x6a46_2db8_6616_6232),
    ("PoL", "gl-p2", 36, 8192, 0x998e_01c6_15ec_fec8),
    ("PoQ", "gl-p2", 36, 8192, 0x59bd_a3b4_b8a2_5b47),
    ("ZKTransfer", "gl-rpo", 36, 2048, 0x0f1c_56c6_8a03_04ba),
    ("PoL", "gl-rpo", 38, 2048, 0x86b4_effd_e8c6_750f),
    ("PoQ", "gl-rpo", 38, 2048, 0x40da_1444_4822_1278),
    ("ZKTransfer", "kb-p2", 39, 8192, 0xc9d5_4173_3e38_faf5),
    ("PoL", "kb-p2", 42, 8192, 0x7bb3_f3c0_52b1_1f92),
    ("PoQ", "kb-p2", 41, 8192, 0x59ac_8917_ef83_9885),
    ("ZKTransfer", "kb-rpo", 47, 2048, 0x07d5_bd93_ceba_9d93),
    ("PoL", "kb-rpo", 50, 2048, 0xc6fe_d752_f25c_f6a6),
    ("PoQ", "kb-rpo", 49, 4096, 0x568e_2432_4f75_62e7),
];

fn preprocessed_rows<S: AirSuite>() -> Vec<(&'static str, &'static str, usize, usize, u64)> {
    let row = |name: &'static str, c: &Circuit<S>| {
        let prep = BaseAir::<S::F>::preprocessed_trace(c.air()).expect("preprocessed columns");
        let fp = fnv1a(prep.values.iter().map(PrimeField64::as_canonical_u64));
        (name, S::NAME, prep.width(), prep.height(), fp)
    };
    vec![
        row("ZKTransfer", &transfer_circuit::<S>()),
        row("PoL", &pol_circuit::<S>()),
        row("PoQ", &poq_circuit::<S>()),
    ]
}

#[test]
fn statement_preprocessed_pinned() {
    let mut got = preprocessed_rows::<GlP2>();
    got.extend(preprocessed_rows::<GlRpo>());
    got.extend(preprocessed_rows::<KbP2>());
    got.extend(preprocessed_rows::<KbRpo>());
    let rows: String = got
        .iter()
        .map(|(st, su, w, h, fp)| format!("    ({st:?}, {su:?}, {w}, {h}, {fp:#018x}),\n"))
        .collect();
    assert_eq!(
        got, PREPROCESSED,
        "preprocessed traces changed; now:\n{rows}"
    );
}
