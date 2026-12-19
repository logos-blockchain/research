//! The arithmetization of prover B: the AIR of a `pq-circuit` statement
//! compiled into B's own constraint program ([`Program`], from the
//! symbolic builder of [`symbolic`]), B's LogUp bus argument ([`logup`],
//! [`LogUpLayout`]) and the quotient's numerator ([`quotient`]).
//!
//! The AIR is prover A's (spec §12.1): its constraints, its periodic and
//! preprocessed columns and its bus interactions, read through Plonky3's
//! builder traits only; the evaluation, the LogUp argument and the
//! quotient are B's own.

pub mod logup;
pub mod program;
pub mod quotient;
pub mod symbolic;

pub use logup::{LogUpError, LogUpLayout};
pub use program::{Interaction, Node, NodeId, Program, RowView};
pub use quotient::{Alphas, Ldes};
pub use symbolic::{Input, Sym, SymBuilder};
