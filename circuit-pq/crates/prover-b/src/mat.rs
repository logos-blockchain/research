//! The matrix type of prover B: Plonky3's row-major matrix (B takes
//! `p3-matrix` for matrices only).

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use pq_circuit::Trace;

/// A row-major matrix: row `i` is `values[i·width .. (i+1)·width]`.
pub type Mat<T> = p3_matrix::dense::RowMajorMatrix<T>;

/// The main trace of a circuit as a matrix (row `i` the trace's row `i`).
pub fn from_trace<F: Clone + Send + Sync>(trace: &Trace<F>) -> Mat<F> {
    trace.main.clone()
}

/// An extension matrix as its base coordinates (spec §12.3, how a row is
/// committed): element `c` of a row becomes the `k` coordinates
/// `c·k … c·k + k − 1` in Plonky3's basis order (`BasedVectorSpace`), so the
/// width is multiplied by `k`.
pub fn flatten_ext<F, EF>(m: &Mat<EF>) -> Mat<F>
where
    F: PrimeCharacteristicRing + Copy + Send + Sync,
    EF: BasedVectorSpace<F> + Clone + Send + Sync,
{
    let values = m
        .values
        .iter()
        .flat_map(|e| e.as_basis_coefficients_slice().iter().copied())
        .collect();
    Mat::new(values, m.width * EF::DIMENSION)
}
