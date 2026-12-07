//! Test instrumentation (feature `trace`): a per-thread record of the sponge
//! hashes and compressions, with the permutations each one applies, so that
//! tests can pin the input length and the permutation count of every
//! derivation (spec §5.2, "Permutation counts") from the code itself.

use std::cell::{Cell, RefCell};

use crate::suite::Dst;

/// One call of the hash layer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Call {
    /// `hash(dst, x)` with `x` of `len` elements (spec §1.2).
    Hash {
        dst: Dst,
        len: usize,
        permutations: u64,
    },
    /// `compress(l, r)` (spec §1.4).
    Compress { permutations: u64 },
}

thread_local! {
    static PERMUTATIONS: Cell<u64> = const { Cell::new(0) };
    static CALLS: RefCell<Vec<Call>> = const { RefCell::new(Vec::new()) };
}

/// Permutations applied on this thread so far (tag derivation included).
pub fn permutations() -> u64 {
    PERMUTATIONS.with(Cell::get)
}

/// Returns the calls recorded on this thread since the last `take`, and
/// clears the record.
pub fn take() -> Vec<Call> {
    CALLS.with(|c| c.take())
}

pub(crate) fn count_permutation() {
    PERMUTATIONS.with(|p| p.set(p.get() + 1));
}

pub(crate) fn record(call: Call) {
    CALLS.with(|c| c.borrow_mut().push(call));
}
