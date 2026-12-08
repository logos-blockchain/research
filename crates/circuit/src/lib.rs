//! The circuit builder of the PQ Logos statements: a statement is written
//! against wires, gates, hints and byte range checks ([`CircuitBuilder`]),
//! compiled into **one AIR** ([`StatementAir`]) and proven by Plonky3's batch
//! STARK as a single instance ([`Circuit::prove`]).
//!
//! Each row carries parallel parts — a 4-wire arithmetic gate and a byte
//! range check (and, from plan 2b Task 2, the hash AIR) — and values move
//! between cells on one LogUp bus `"wire"` with preprocessed ids and counts;
//! public values and constants enter it as row-0 tuples. The layout is
//! described in the `layout` module, the constraints and interactions in the
//! `air` module. Normative description: `spec/pq-statements.md` §2.6.

mod air;
mod builder;
mod layout;
mod prove;
mod trace;

pub use air::StatementAir;
#[cfg(feature = "test-config")]
pub use builder::LayoutFault;
pub use builder::{CircuitBuilder, Gate, HintFn, Wire};
pub use layout::{CellRole, WireCell};
pub use prove::{CircuitConfig, Proof, ProveError, VerifyError, suite_config};
#[cfg(feature = "test-config")]
pub use prove::{
    GlZkSmokeConfig, KbZkSmokeConfig, TestConfigSuite, ZkSmokeSuite, test_config, zk_smoke_config,
};
pub use trace::{CheckError, Trace, WitnessError};

use pq_air::AirSuite;

use crate::builder::Program;

/// The sizes of a circuit's AIR and trace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// Main columns.
    pub main: usize,
    /// Preprocessed columns.
    pub prep: usize,
    /// Auxiliary (LogUp) columns over the challenge extension, as Plonky3
    /// packs them for a non-ZK configuration: the accumulator and one column
    /// per packed fraction.
    pub aux_ext_cols: usize,
    /// Trace rows (the height).
    pub rows: usize,
    /// Rows used by hash permutations.
    pub used_hash_rows: usize,
    /// Rows used by gates (range checks included).
    pub used_gate_rows: usize,
}

/// A compiled circuit of suite `S`: its AIR, and the program its traces are
/// generated from.
pub struct Circuit<S: AirSuite> {
    pub(crate) air: StatementAir<S>,
    pub(crate) program: Program<S::F>,
    /// The main-trace cells of each wire, in declaration order.
    pub(crate) cells: Vec<Vec<WireCell>>,
    pub(crate) gate_rows: usize,
}

impl<S: AirSuite> Circuit<S> {
    /// The AIR.
    pub fn air(&self) -> &StatementAir<S> {
        &self.air
    }

    /// The trace height: the next power of two of `max(gate rows, 256)`.
    pub fn height(&self) -> usize {
        self.air.height()
    }

    /// The public values' count.
    pub fn num_public(&self) -> usize {
        self.program.n_public
    }

    /// The witness values' count.
    pub fn num_witness(&self) -> usize {
        self.program.n_witness
    }

    /// The sizes of the AIR and trace.
    pub fn shape(&self) -> Shape {
        use p3_air::BaseAir;
        let lookups = self.air.packed_lookups();
        Shape {
            main: BaseAir::<S::F>::width(&self.air),
            prep: BaseAir::<S::F>::preprocessed_width(&self.air),
            aux_ext_cols: if lookups.is_empty() {
                0
            } else {
                lookups.len() + 1
            },
            rows: self.height(),
            used_hash_rows: 0,
            used_gate_rows: self.gate_rows,
        }
    }

    /// The largest constraint degree of the AIR, the packed LogUp columns
    /// included (non-ZK configuration). At most 3 (handover 10).
    pub fn max_constraint_degree(&self) -> usize {
        self.air.max_constraint_degree()
    }

    /// The main-trace cells holding `wire`, with their bus roles (negative
    /// tests). Empty for a wire in no gate (a public or constant wire's
    /// source is its row-0 tuple, not a cell).
    pub fn wire_cells(&self, wire: Wire) -> Vec<WireCell> {
        self.cells[wire.index()].clone()
    }
}
