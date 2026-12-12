//! The re-pin of a CSV on the current calculator (`matrix --repin`): every
//! record sized again by [`crate::evaluate`] (`tune`, `assess`, D4, `size`).
//!
//! - A row is *unchanged* when its re-tuned configuration (queries and every
//!   grinding site, and whether it is proven) is the recorded one: it keeps
//!   its measurement (the proofs are those of that configuration) and gets
//!   the current calculator's columns.
//! - A *changed* row gets the current calculator's columns and its measured
//!   columns cleared, so that the resumable run measures it again
//!   ([`crate::table::is_done`]).
//!
//! A copy (`measured_as`) whose source was cleared keeps its measurement
//! ([`rehome_copies`]).

use crate::rows::{Instances, Row, evaluate};
use crate::spec::Spec;
use crate::table::{self, COLUMNS, FIRST_MEASURED, Record};

/// The columns of a row's configuration beyond its key: the queries and
/// every grinding site.
pub const CONFIGURATION: [&str; 6] = [
    "queries", "g_lookup", "g_ood", "g_batch", "g_commit", "g_query",
];

/// A CSV re-pinned on the current calculator.
#[derive(Clone, Debug, Default)]
pub struct RepinPlan {
    /// The rows whose configuration is unchanged: the current calculator's
    /// columns, the recorded measurement.
    pub unchanged: Vec<Record>,
    /// The rows whose configuration changed: the current calculator's
    /// columns, no measurement; with the row as the calculator sizes it.
    pub changed: Vec<(Record, Row)>,
}

/// Whether `old` and `fresh` (the same key) record the same configuration:
/// the same queries and grinding per site, both proven or both not.
pub fn same_configuration(old: &Record, fresh: &Record) -> bool {
    let proven = |r: &Record| {
        matches!(
            r.get("status").as_str(),
            "feasible" | "baseline" | "unbuildable"
        )
    };
    proven(old) == proven(fresh) && CONFIGURATION.iter().all(|c| old.get(c) == fresh.get(c))
}

fn first_measured() -> usize {
    COLUMNS
        .iter()
        .position(|c| *c == FIRST_MEASURED)
        .expect("a measurement column")
}

/// Re-pins `records` (any calculator version) on the current calculator,
/// each sized again on `instances`.
///
/// # Panics
///
/// On a record whose key is not a row key.
pub fn repin(records: &[Record], instances: &Instances) -> RepinPlan {
    let first = first_measured();
    let mut plan = RepinPlan::default();
    for old in records {
        let key = old.get("key");
        let spec = Spec::from_key(&key).unwrap_or_else(|| panic!("a row key: {key}"));
        let row = evaluate(&spec, instances.get(spec.suite_ext, spec.statement));
        let mut rec = table::record(&row, None, None);
        if same_configuration(old, &rec) {
            // A row the prover failed on stays so.
            if old.get("status") == "unbuildable" {
                rec.set("status", "unbuildable");
                rec.set("reason", old.get("reason"));
            }
            for c in &COLUMNS[first..] {
                rec.set(c, old.get(c));
            }
            // The model's error, if the expected bytes moved.
            if rec.get("model_bytes") != old.get("model_bytes")
                && let (Some(model), Some(mean)) = (rec.num("model_bytes"), rec.num("bytes_mean"))
            {
                rec.set(
                    "model_err_pct",
                    format!("{:.2}", 100.0 * (model - mean) / mean),
                );
            }
            plan.unchanged.push(rec);
        } else {
            plan.changed.push((rec, row));
        }
    }
    plan
}

impl RepinPlan {
    /// The re-pinned records of the keys `keep` accepts, in the order of
    /// `original` (the records re-pinned), with [`rehome_copies`] applied.
    pub fn records(&self, original: &[Record], keep: impl Fn(&str) -> bool) -> Vec<Record> {
        let mut out: Vec<Record> = original
            .iter()
            .map(|o| o.get("key"))
            .filter(|k| keep(k))
            .filter_map(|k| {
                self.unchanged
                    .iter()
                    .find(|r| r.get("key") == k)
                    .or_else(|| {
                        self.changed
                            .iter()
                            .map(|(r, _)| r)
                            .find(|r| r.get("key") == k)
                    })
                    .cloned()
            })
            .collect();
        rehome_copies(&mut out);
        out
    }
}

/// The configuration a measurement belongs to: statement, suite, extension
/// and parameters.
fn configuration(r: &Record) -> [String; 4] {
    ["statement", "suite", "ext", "params"].map(|c| r.get(c))
}

/// Gives every measured copy (`measured_as` set) a source among `records`
/// measured at its own configuration: its source if that still is, else the
/// first such record measured by the run itself, else the copy itself holds
/// the measurement (`measured_as` cleared; the copies of the same
/// configuration after it then name it). The measurements stay as they are.
pub fn rehome_copies(records: &mut [Record]) {
    let holds = |r: &Record| !r.get("bytes_mean").is_empty() && r.get("measured_as").is_empty();
    for i in 0..records.len() {
        let source = records[i].get("measured_as");
        if source.is_empty() || records[i].get("bytes_mean").is_empty() {
            continue;
        }
        let config = configuration(&records[i]);
        let valid = records
            .iter()
            .any(|r| r.get("key") == source && holds(r) && configuration(r) == config);
        if valid {
            continue;
        }
        let other = records
            .iter()
            .enumerate()
            .find(|(j, r)| *j != i && holds(r) && configuration(r) == config)
            .map(|(_, r)| r.get("key"));
        match other {
            Some(key) => records[i].set("measured_as", key),
            None => records[i].set("measured_as", ""),
        }
    }
}
