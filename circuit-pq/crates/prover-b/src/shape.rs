//! The shape of a prover-B proof ([`ProofShape`]): what the soundness,
//! zero-knowledge and size calculators read from a prepared statement
//! (spec §12.6).

use p3_field::TwoAdicField;
use pq_air::AirSuite;

use crate::field::BExt;
use crate::iopp::Iopp;
use crate::stark::Prepared;

/// The LogUp argument's shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogUpShape {
    /// Bus interactions per row.
    pub interactions: usize,
    /// `Σ_i w_i`, the AIR's declared per-row multiplicity bounds.
    pub count_weight: u64,
    /// The widest tuple `w` (a fingerprint is of degree `w` in `β_L`).
    pub max_message_width: usize,
    /// The fraction columns (the LogUp trace has one more, `φ`).
    pub fraction_cols: usize,
    /// LogUp's constraints (fraction columns, transition, boundary).
    pub constraints: usize,
    /// The largest LogUp constraint degree.
    pub degree: usize,
}

/// The shape of a prover-B proof (spec §12.6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofShape {
    /// `log2 |H|`, the trace height.
    pub log_h: usize,
    /// `log2 |K|`, the LDE coset every input tree is committed on.
    pub log_committed: usize,
    /// `log2 T`, the tested degree (`T = 2·|H|`).
    pub log_degree: usize,
    /// The base elements per row of each private input tree, in commitment
    /// order: round 1 (main and randomizer), the LogUp trace (if any), the
    /// quotient chunks.
    pub widths: Vec<usize>,
    /// The preprocessed columns (a public tree; 0 without).
    pub prep_width: usize,
    /// The main trace's columns.
    pub main_width: usize,
    /// The LogUp trace's extension columns (0 without bus interactions).
    pub aux_ext_cols: usize,
    /// The quotient chunks `d`.
    pub quotient_chunks: usize,
    /// The span `k̂` of a chunk.
    pub chunk_span: usize,
    /// The opening points: `ζ` and `ζ·g`.
    pub opening_points: usize,
    /// The values opened at `ζ`.
    pub openings_zeta: usize,
    /// The values opened at `ζ·g`.
    pub openings_next: usize,
    /// The terms of the DEEP batch (all openings).
    pub n_batched: usize,
    /// The constraints, the AIR's and LogUp's.
    pub n_constraints: usize,
    /// The largest constraint degree `D`.
    pub degree: usize,
    /// The LogUp argument, if the AIR has bus interactions.
    pub logup: Option<LogUpShape>,
    /// The row-0 tuples of the wire bus (digest item 3).
    pub row0_interactions: usize,
    /// The trace mask's coefficients `h_w`.
    pub trace_mask: usize,
    /// A quotient mask's coefficients `h_q`.
    pub quotient_mask: usize,
    /// The IOPP's revealed functionals `n_D`.
    pub revealed_functionals: usize,
    /// The input leaf arity `a`.
    pub input_leaf_arity: usize,
    /// Every salted leaf of one proof (D4).
    pub private_leaves: u64,
}

impl ProofShape {
    /// The shape of the proofs of `p`.
    pub fn of<S, EF, I>(p: &Prepared<S, EF, I>) -> Self
    where
        S: AirSuite,
        S::F: TwoAdicField + Ord,
        EF: BExt<S::F>,
        I: Iopp<S, EF>,
    {
        let d = p.dims();
        let k = EF::DIMENSION;
        let program = p.program();
        let layout = p.layout();
        let aux = layout.num_columns();
        let mut widths = vec![program.main_width() + k];
        if aux > 0 {
            widths.push(k * aux);
        }
        widths.push(k * d.chunks);
        let (openings_zeta, openings_next) = p.num_openings();
        let logup = (aux > 0).then(|| LogUpShape {
            interactions: program.interactions().len(),
            count_weight: program
                .interactions()
                .iter()
                .map(|i| u64::from(i.count_weight))
                .sum(),
            max_message_width: program
                .interactions()
                .iter()
                .map(|i| i.fields.len())
                .max()
                .unwrap_or(0),
            fraction_cols: layout.fractions().len(),
            constraints: layout.num_constraints(),
            degree: layout.degree(),
        });
        Self {
            log_h: d.log_n,
            log_committed: d.log_lde,
            log_degree: d.log_t,
            widths,
            prep_width: program.prep().width,
            main_width: program.main_width(),
            aux_ext_cols: aux,
            quotient_chunks: d.chunks,
            chunk_span: d.chunk,
            opening_points: 2,
            openings_zeta,
            openings_next,
            n_batched: openings_zeta + openings_next,
            n_constraints: p.num_constraints(),
            degree: d.degree,
            logup,
            row0_interactions: p.circuit().row0_tuples(),
            trace_mask: d.trace_mask,
            quotient_mask: d.quotient_mask,
            revealed_functionals: d.revealed,
            input_leaf_arity: d.arity,
            private_leaves: d.private_leaves,
        }
    }
}
