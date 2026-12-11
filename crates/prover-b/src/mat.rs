//! The matrix type of prover B: Plonky3's row-major matrix (ruling 3:
//! `p3-matrix` for matrices).

use pq_circuit::Trace;

/// A row-major matrix: row `i` is `values[i·width .. (i+1)·width]`.
pub type Mat<T> = p3_matrix::dense::RowMajorMatrix<T>;

/// The main trace of a circuit as a matrix (row `i` the trace's row `i`).
pub fn from_trace<F: Clone + Send + Sync>(trace: &Trace<F>) -> Mat<F> {
    trace.main.clone()
}
