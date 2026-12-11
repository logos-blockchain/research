//! The benchmark matrix of prover A in zero knowledge.
//!
//! Every row is a statement, a suite with its challenge extension, a
//! soundness regime and a FRI shape. The calculator (`pq-security`) sizes it
//! to 128 classical bits ([`rows::evaluate`]: the fewest queries and the
//! least grinding of `pq_security::tune`, then `pq_security::assess` for the
//! three regimes and the zero-knowledge terms), and gives its expected bytes
//! (`pq_security::size`). A row the calculator cannot bring to 128 bits, or
//! whose zero-knowledge check (D4) fails, is infeasible: listed with the
//! reason, never proven. The others are proven in zero knowledge, verified
//! with a key rebuilt from the circuit and measured ([`measure()`]) with each
//! bulk generator of prover A (`pq_prover::BulkRng`), on one thread and on
//! the pool, each measurement in a child process of its own for its peak
//! memory.
//!
//! - [`spec`]: the axes and the row identifiers.
//! - [`rows`]: the row sets (the main matrix, PoQ, the baseline, the grinding
//!   trade-off, the FRI shape sweep), built without proving anything.
//! - [`mod@measure`]: one row's proofs, verifications and byte breakdown.
//! - [`table`]: the resumable CSV.
//! - [`repin`]: a CSV re-pinned on the current calculator (`--repin`).
//! - [`report`]: the document's Markdown tables, from the CSV.
//! - [`fast_report`]: the 2026-12-10 document's tables (the wallet budget,
//!   the re-pin on calculator v2).
//! - [`progress`]: the progress log of a long run.
//! - [`cpus`]: CPU lists and the children's pinning (`matrix`, `profile_b`).
//! - [`trace_map`]: the trace maps (binary `trace_map`): where each
//!   statement circuit's trace goes, by component, with its proof bytes.
//!
//! Only the suites' own proof hash (Poseidon2 or RPO, spec §1.5) appears; the
//! extensions are GL³, GL⁵, KB⁵ and KB⁸ (never GL², KB⁴: security review
//! §4.7).

pub mod cpus;
pub mod fast_report;
pub mod measure;
pub mod progress;
pub mod repin;
pub mod report;
pub mod rows;
pub mod spec;
pub mod table;
pub mod trace_map;

pub use measure::{Breakdown, Measured, ProofStats, measure};
pub use rows::{Figures, Instances, Row, Status, evaluate};
pub use spec::{Section, Spec, Statement, SuiteExt};
