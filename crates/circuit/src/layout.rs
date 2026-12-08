//! The layout compiler: assigns every gate to a row, every wire cell to the
//! wire bus with an id and a count, fills the preprocessed trace, and checks
//! the bus (Review Focus 1).
//!
//! # Rows and parts
//!
//! Every row carries the same parts side by side: the **gate part** and the
//! **byte part** (this module), and from plan 2b Task 2 on, the hash part.
//! The parts run in parallel from row 0; the height is the next power of two
//! of `max(gate rows, 256)` (the byte table needs 256 rows). Each part owns a
//! contiguous range of main and of preprocessed columns, listed in
//! [`MainCols`] and [`PrepCols`]; a new part appends its own range.
//!
//! | part | main | preprocessed |
//! |------|------|--------------|
//! | gate | `w0..w3` | `q_m, q_0..q_3, q_c`, `id_0..id_3`, `cnt_0..cnt_3` |
//! | byte | `mult` | `table`, `q_rng` |
//! | (all) | | `first` |
//!
//! Padding rows: every main and preprocessed cell zero (but `table` on rows
//! `0..256`).
//!
//! # The wire bus
//!
//! Bus `"wire"` carries tuples `(id, value)`, `id = wire index + 1`. Each wire
//! has one **source** and any number of **uses**: the source sends the tuple
//! with count `+n` (`n` = the wire's uses), each use receives it with count
//! `−1`, so the bus balances iff every use holds the source's value.
//!
//! - The source of a public wire is the row-0 tuple `(id, pv_i)` with count
//!   `first · n` (`pv_i` the proof's `i`-th public value), of a constant wire
//!   the row-0 tuple `(id, c)`; every gate cell of these wires is a use.
//! - The source of any other wire (witness, hint output) is its first gate
//!   cell; its other gate cells are uses. A wire with a single cell is
//!   *local*: count `0`, not on the bus.
//!
//! In a gate cell the tuple is `(id_k, w_k)` with count `cnt_k`, all
//! preprocessed. An unbound slot and a local cell have `id_k = cnt_k = 0`.
//!
//! # The byte bus
//!
//! Bus `"byte"` carries 1-tuples: the query `(w0)` with count `q_rng` and the
//! table entry `(table)` with count `−mult`; `mult` (main) is the number of
//! queries of each byte, filled by the trace generator.

use std::ops::Range;
use std::sync::Arc;

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::dense::RowMajorMatrix;
use pq_air::AirSuite;

use crate::Circuit;
use crate::air::StatementAir;
#[cfg(any(test, feature = "test-config"))]
pub(crate) use crate::builder::LayoutFault;
use crate::builder::{Program, WireDef};

/// Without the test hooks there is no fault to inject.
#[cfg(not(any(test, feature = "test-config")))]
#[derive(Clone, Copy, Debug)]
pub(crate) enum LayoutFault {}

/// The name of the wire bus.
pub(crate) const WIRE_BUS: &str = "wire";
/// The name of the byte bus.
pub(crate) const BYTE_BUS: &str = "byte";
/// The byte table's size: its entries are `0..256`.
pub(crate) const BYTE_TABLE: usize = 256;

/// Main columns of a row.
#[derive(Clone, Debug)]
pub(crate) struct MainCols {
    /// Gate part: `w0..w3`.
    pub(crate) w: Range<usize>,
    /// Byte part: the multiplicity of the table entry on this row.
    pub(crate) mult: usize,
    /// Total width.
    pub(crate) width: usize,
}

/// Preprocessed columns of a row.
#[derive(Clone, Debug)]
pub(crate) struct PrepCols {
    /// Gate part: `q_m`.
    pub(crate) q_m: usize,
    /// Gate part: `q_0..q_3`.
    pub(crate) q: Range<usize>,
    /// Gate part: `q_c`.
    pub(crate) q_c: usize,
    /// Gate part: the bus id of each slot.
    pub(crate) id: Range<usize>,
    /// Gate part: the bus count of each slot.
    pub(crate) cnt: Range<usize>,
    /// `1` on row 0 only: the row of the public and constant tuples.
    pub(crate) first: usize,
    /// Byte part: the table entry (`r` on row `r < 256`, else `0`).
    pub(crate) table: usize,
    /// Byte part: the byte query on `w0` is on.
    pub(crate) q_rng: usize,
    /// Total width.
    pub(crate) width: usize,
}

/// The column map of every row.
pub(crate) const MAIN: MainCols = MainCols {
    w: 0..4,
    mult: 4,
    width: 5,
};

/// The preprocessed column map of every row.
pub(crate) const PREP: PrepCols = PrepCols {
    q_m: 0,
    q: 1..5,
    q_c: 5,
    id: 6..10,
    cnt: 10..14,
    first: 14,
    table: 15,
    q_rng: 16,
    width: 17,
};

/// The value of a row-0 tuple.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Row0Value<F> {
    /// The `i`-th public value.
    Public(usize),
    /// A literal.
    Constant(F),
}

/// A row-0 tuple of the wire bus: `(id, value)` with count `first · n`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Row0Tuple<F> {
    pub(crate) id: u32,
    pub(crate) value: Row0Value<F>,
    pub(crate) n: u32,
}

/// The role of a wire's cell on the wire bus.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CellRole {
    /// The wire's source: count `+n`, `n ≥ 1` its uses.
    Source,
    /// A use: count `−1`.
    Use,
    /// The wire's only cell: count `0`, not on the bus.
    Local,
}

/// A main-trace cell holding a wire.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireCell {
    /// Its row.
    pub row: usize,
    /// Its main column.
    pub column: usize,
    /// Its role on the wire bus.
    pub role: CellRole,
}

/// Where a bus entry of a wire is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Origin {
    /// The row-0 tuple of a public or constant wire.
    Row0,
    /// Gate slot `slot` of row `row`.
    Cell { row: usize, slot: usize },
}

/// One bus entry of a wire.
#[derive(Clone, Copy, Debug)]
struct Entry {
    origin: Origin,
    count: i64,
    source: bool,
}

/// The bus entries of every wire, in declaration order.
///
/// # Panics
///
/// If a public wire other than a `public_unconstrained` one has no use: a
/// public value nothing binds.
fn bus_entries<F>(program: &Program<F>) -> Vec<Vec<Entry>> {
    let mut cells: Vec<Vec<Origin>> = vec![Vec::new(); program.wires.len()];
    for (row, gate_row) in program.rows.iter().enumerate() {
        for (slot, w) in gate_row.wires.iter().enumerate() {
            if let Some(w) = w {
                cells[w.index()].push(Origin::Cell { row, slot });
            }
        }
    }
    program
        .wires
        .iter()
        .zip(cells)
        .map(|(def, cells)| {
            let mut entries = Vec::with_capacity(cells.len() + 1);
            let mut uses = cells.into_iter();
            let source = match def {
                // The row-0 tuple is the source; it exists only if used.
                WireDef::Public { .. } | WireDef::Constant(_) => Origin::Row0,
                WireDef::Witness(_) | WireDef::Hint { .. } => match uses.next() {
                    Some(first) => first,
                    None => return entries,
                },
            };
            let uses: Vec<Origin> = uses.collect();
            if source == Origin::Row0 && uses.is_empty() {
                if let WireDef::Public {
                    index,
                    transcript_only: false,
                } = def
                {
                    panic!(
                        "public wire {index} has no use (declare it with \
                         `public_unconstrained` if only the transcript binds it)"
                    );
                }
                return entries;
            }
            entries.push(Entry {
                origin: source,
                count: uses.len() as i64,
                source: true,
            });
            entries.extend(uses.into_iter().map(|origin| Entry {
                origin,
                count: -1,
                source: false,
            }));
            entries
        })
        .collect()
}

/// Without the test hooks there is no fault to inject.
#[cfg(not(any(test, feature = "test-config")))]
fn inject(_: &mut [Vec<Entry>], faults: &[LayoutFault]) {
    if let Some(&fault) = faults.first() {
        match fault {}
    }
}

/// Applies the injected faults (tests of [`check_bus`] only).
#[cfg(any(test, feature = "test-config"))]
fn inject(entries: &mut [Vec<Entry>], faults: &[LayoutFault]) {
    for fault in faults {
        match *fault {
            LayoutFault::ExtraSource(w) => {
                let entry = entries[w.index()]
                    .iter_mut()
                    .find(|e| !e.source)
                    .expect("ExtraSource: the wire has a use");
                entry.source = true;
                entry.count = 1;
            }
            LayoutFault::SourceCount(w, delta) => {
                let entry = entries[w.index()]
                    .iter_mut()
                    .find(|e| e.source)
                    .expect("SourceCount: the wire has a source");
                entry.count += delta;
            }
        }
    }
}

/// Review Focus 1: every wire on the bus has exactly one source, every
/// other entry is a use of count `−1`, and its counts sum to zero.
///
/// # Panics
///
/// On the first wire that breaks a rule.
fn check_bus(entries: &[Vec<Entry>]) {
    for (index, entries) in entries.iter().enumerate() {
        if entries.is_empty() {
            continue;
        }
        let sources = entries.iter().filter(|e| e.source).count();
        assert!(
            sources <= 1,
            "wire {index}: two sources on the wire bus ({sources})"
        );
        assert_eq!(
            sources, 1,
            "wire {index}: uses but no source on the wire bus"
        );
        for e in entries.iter().filter(|e| !e.source) {
            assert_eq!(e.count, -1, "wire {index}: a use of count {}", e.count);
        }
        let sum: i64 = entries.iter().map(|e| e.count).sum();
        assert_eq!(sum, 0, "wire {index}: bus counts sum to {sum}, not 0");
    }
}

/// The trace height for `gate_rows` used gate rows.
fn height_for(gate_rows: usize) -> usize {
    gate_rows.max(BYTE_TABLE).next_power_of_two()
}

/// A field element from a signed count.
fn from_count<F: PrimeCharacteristicRing>(count: i64) -> F {
    if count < 0 {
        -F::from_u64(count.unsigned_abs())
    } else {
        F::from_u64(count as u64)
    }
}

/// Compiles `program` (with the test-only `faults`) into a circuit.
pub(crate) fn compile<S: AirSuite>(program: Program<S::F>, faults: &[LayoutFault]) -> Circuit<S> {
    let mut entries = bus_entries(&program);
    inject(&mut entries, faults);
    check_bus(&entries);

    let gate_rows = program.rows.len();
    let height = height_for(gate_rows);
    let mut prep = RowMajorMatrix::new(vec![S::F::ZERO; height * PREP.width], PREP.width);
    let width = PREP.width;
    let cell = |row: usize, col: usize| row * width + col;

    prep.values[cell(0, PREP.first)] = S::F::ONE;
    for r in 0..BYTE_TABLE {
        prep.values[cell(r, PREP.table)] = S::F::from_usize(r);
    }
    for (r, gate_row) in program.rows.iter().enumerate() {
        let g = &gate_row.gate;
        prep.values[cell(r, PREP.q_m)] = g.q_m;
        for k in 0..4 {
            prep.values[cell(r, PREP.q.start + k)] = g.q[k];
        }
        prep.values[cell(r, PREP.q_c)] = g.q_c;
        if gate_row.range {
            prep.values[cell(r, PREP.q_rng)] = S::F::ONE;
        }
    }

    let mut row0 = Vec::new();
    let mut weights = [0u32; 4];
    let mut cells = vec![Vec::new(); program.wires.len()];
    for (index, wire_entries) in entries.iter().enumerate() {
        let id = index as u32 + 1;
        let local = wire_entries.len() == 1;
        for e in wire_entries {
            let count = u32::try_from(e.count.unsigned_abs()).expect("a count below 2^32");
            match e.origin {
                Origin::Row0 => {
                    let value = match program.wires[index] {
                        WireDef::Public { index, .. } => Row0Value::Public(index),
                        WireDef::Constant(c) => Row0Value::Constant(c),
                        _ => unreachable!("only public and constant wires have a row-0 tuple"),
                    };
                    row0.push(Row0Tuple {
                        id,
                        value,
                        n: count,
                    });
                }
                Origin::Cell { row, slot } => {
                    // A local cell (count 0) is off the bus: id and count 0.
                    if e.count != 0 {
                        prep.values[cell(row, PREP.id.start + slot)] = S::F::from_u32(id);
                        prep.values[cell(row, PREP.cnt.start + slot)] = from_count(e.count);
                    }
                    weights[slot] = weights[slot].max(count);
                    let role = match (e.source, local) {
                        (_, true) => CellRole::Local,
                        (true, false) => CellRole::Source,
                        (false, false) => CellRole::Use,
                    };
                    cells[index].push(WireCell {
                        row,
                        column: MAIN.w.start + slot,
                        role,
                    });
                }
            }
        }
    }
    let air = StatementAir::new(height, program.n_public, row0, weights, Arc::new(prep));
    // Plonky3's LogUp multiplicity bound `Σ weight · height < p`, checked by
    // the prover (panic) and the verifier: fail here, at build time.
    let total_weight = air.total_count_weight();
    assert!(
        u128::from(total_weight) * height as u128 <= u128::from(S::F::ORDER_U64 - 1),
        "LogUp multiplicity bound: total count weight {total_weight} × height {height} \
         reaches the field order"
    );
    Circuit {
        air,
        program,
        cells,
        gate_rows,
    }
}
