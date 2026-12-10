//! Component labels: which part of a statement each gate row and hash call
//! belongs to ([`CircuitBuilder::scoped`]), and the circuit's trace map
//! ([`Circuit::trace_map`]) that the trace-map images draw.
//!
//! A label is a path, outermost first: the component (the statement's
//! category of constraint, `statements::COMPONENTS` for the statement
//! circuits), then the statement's section and instance, down to one hash
//! call or gadget (`Merkle paths / input 2 / level 17`). A row or call
//! recorded outside every scope has the empty path.
//!
//! **Metadata only.** The labels live beside the program (`Program::labels`)
//! and are read by nothing that builds the AIR, its preprocessed and
//! periodic columns, the trace or the circuit digest: a circuit with or
//! without scopes is the same circuit (tests `labels.rs`).
//!
//! [`CircuitBuilder::scoped`]: crate::CircuitBuilder::scoped

use std::collections::BTreeMap;
use std::ops::Range;

use pq_air::{AirSuite, PermutationAir};

use crate::Circuit;
use crate::layout::MAIN;

/// The labels of a program: the interned paths, and the path of each gate
/// row and hash call in declaration order.
#[derive(Clone, Debug, Default)]
pub(crate) struct Labels {
    /// The open scopes, outermost first.
    scope: Vec<String>,
    /// The id of the current scope's path (`None`: not interned yet).
    current: Option<usize>,
    /// The distinct paths; id 0 is the empty path.
    paths: Vec<Vec<String>>,
    ids: BTreeMap<Vec<String>, usize>,
    /// The path id of each gate row.
    rows: Vec<usize>,
    /// The path id of each hash call.
    calls: Vec<usize>,
}

impl Labels {
    pub(crate) fn new() -> Self {
        let mut labels = Self::default();
        labels.paths.push(Vec::new());
        labels.ids.insert(Vec::new(), 0);
        labels.current = Some(0);
        labels
    }

    /// Opens the scope `label`; `" / "` separates nested parts. Returns the
    /// number of parts opened.
    pub(crate) fn push(&mut self, label: &str) -> usize {
        let parts: Vec<&str> = label.split(" / ").collect();
        for part in &parts {
            assert!(!part.trim().is_empty(), "an empty label part in {label:?}");
            self.scope.push((*part).to_string());
        }
        self.current = None;
        parts.len()
    }

    /// Closes the last `n` scope parts.
    pub(crate) fn pop(&mut self, n: usize) {
        let len = self.scope.len();
        self.scope.truncate(len - n);
        self.current = None;
    }

    fn current(&mut self) -> usize {
        if let Some(id) = self.current {
            return id;
        }
        let next = self.paths.len();
        let id = *self.ids.entry(self.scope.clone()).or_insert(next);
        if id == next {
            self.paths.push(self.scope.clone());
        }
        self.current = Some(id);
        id
    }

    /// Records the label of the next gate row.
    pub(crate) fn row(&mut self) {
        let id = self.current();
        self.rows.push(id);
    }

    /// Records the label of the next hash call.
    pub(crate) fn call(&mut self) {
        let id = self.current();
        self.calls.push(id);
    }

    pub(crate) fn row_label(&self, row: usize) -> &[String] {
        &self.paths[self.rows[row]]
    }

    pub(crate) fn call_label(&self, call: usize) -> &[String] {
        &self.paths[self.calls[call]]
    }
}

/// The part of the trace a [`Segment`] occupies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    /// The hash part: permutation rows.
    Hash,
    /// The gate part: gate rows, byte range checks included.
    Gate,
}

/// Rows of one part with one label: a hash call, or a maximal run of gate
/// rows with the same label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The part.
    pub part: Part,
    /// The label path (empty: unlabelled).
    pub label: Vec<String>,
    /// The rows, from row 0 of the part.
    pub rows: Range<usize>,
    /// The hash call's permutations (0 for gate rows).
    pub permutations: usize,
}

impl Segment {
    /// The component: the label's first part, `"unlabelled"` without one.
    pub fn component(&self) -> &str {
        self.label.first().map_or("unlabelled", String::as_str)
    }
}

/// Where a circuit's trace goes: its height, the rows each part uses, and
/// the segments of each part in row order (the hash part's first).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceMap {
    /// The trace height `h` (zero knowledge commits `2h`).
    pub height: usize,
    /// Rows per hash permutation.
    pub rows_per_permutation: usize,
    /// Rows used by the hash part.
    pub hash_rows: usize,
    /// Rows used by the gate part.
    pub gate_rows: usize,
    /// Main columns of the hash part (permutation, ports, Merkle bit; zero
    /// without hash calls).
    pub hash_columns: usize,
    /// Main columns of the gate and byte parts (`w0..w3`, the byte
    /// multiplicity).
    pub gate_columns: usize,
    /// The hash calls (one segment each), then the gate-row runs.
    pub segments: Vec<Segment>,
}

impl<S: AirSuite> Circuit<S> {
    /// The label path of gate row `row` (empty: recorded outside every
    /// scope). Panics past the gate rows.
    pub fn gate_row_label(&self, row: usize) -> &[String] {
        self.program.labels.row_label(row)
    }

    /// The label path of hash call `call`. Panics past the schedule.
    pub fn hash_call_label(&self, call: usize) -> &[String] {
        self.program.labels.call_label(call)
    }

    /// The circuit's trace map (module documentation).
    pub fn trace_map(&self) -> TraceMap {
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let mut segments = Vec::new();
        if let Some(hash) = &self.hash {
            let n = hash.schedule.len();
            for call in 0..n {
                let first = hash.first_permutation(call);
                let end = if call + 1 < n {
                    hash.first_permutation(call + 1)
                } else {
                    hash.num_perms()
                };
                segments.push(Segment {
                    part: Part::Hash,
                    label: self.hash_call_label(call).to_vec(),
                    rows: first * rpp..end * rpp,
                    permutations: end - first,
                });
            }
        }
        let labels = &self.program.labels;
        let mut start = 0;
        for row in 1..=self.gate_rows {
            if row == self.gate_rows || labels.rows[row] != labels.rows[start] {
                segments.push(Segment {
                    part: Part::Gate,
                    label: labels.row_label(start).to_vec(),
                    rows: start..row,
                    permutations: 0,
                });
                start = row;
            }
        }
        TraceMap {
            height: self.height(),
            rows_per_permutation: rpp,
            hash_rows: self.hash_rows,
            gate_rows: self.gate_rows,
            hash_columns: self.shape().main - MAIN.width,
            gate_columns: MAIN.width,
            segments,
        }
    }
}
