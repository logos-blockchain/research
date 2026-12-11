//! B's Fiat–Shamir transcript: the duplex of spec §1.5 (the reference
//! `ProofTranscript` of `pq-primitives`), with B's query-index cap, a
//! deterministic parallel grinding search and, with the feature `log`, an
//! operation log.
//!
//! - Observations and samples are §1.5's: an extension element as its
//!   coefficients in `BasedVectorSpace` order, a digest as its `D` elements.
//! - A query index of `log_n` bits is the low `log_n` bits of one base
//!   sample; on KoalaBear `log_n ≤ 24` ([`KB_MAX_INDEX_BITS`], review F3).
//! - Proof of work of `g ≥ 1` bits: the witness is observed, then `g` bits
//!   are sampled and must be zero. At `g = 0` nothing is observed or
//!   sampled and only the witness `0` passes. [`Transcript::grind`] returns
//!   the smallest valid witness in canonical order, whatever the thread
//!   count.

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64};
use p3_koala_bear::KoalaBear;
use pq_primitives::{Digest, ProofTranscript, Suite};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// The largest query-index bit count on KoalaBear (review F3): `p = 127 ·
/// 2^24 + 1`, so the low `b ≤ 24` bits of a uniform element are uniform up
/// to `1/p`.
pub const KB_MAX_INDEX_BITS: usize = 24;

/// The grinding search scans the witnesses in blocks of `2^b` candidates,
/// `b` the proof-of-work bits clamped to this range, each block in parallel
/// (the smallest valid witness of the first block that has one).
const MIN_BLOCK_BITS: usize = 10;
const MAX_BLOCK_BITS: usize = 20;

/// One transcript operation, values as canonical integers (feature `log`).
/// An extension element is logged as its coefficients, one operation each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    /// A base element observed (the binding's included).
    Observe(u64),
    /// A base element sampled.
    Sample(u64),
    /// A query index of `log_n` bits sampled.
    SampleIndex { log_n: usize, index: usize },
    /// A proof-of-work check of `bits` bits on `witness`, and its result
    /// (the prover's [`Transcript::grind`] logs the check of its witness).
    Pow {
        bits: usize,
        witness: u64,
        valid: bool,
    },
}

/// B's transcript (module documentation): the §1.5 duplex, started from the
/// binding of spec §12.2.
#[derive(Clone, Debug)]
pub struct Transcript<S: Suite> {
    inner: ProofTranscript<S>,
    #[cfg(feature = "log")]
    log: Vec<Op>,
}

impl<S: Suite> Transcript<S> {
    /// A transcript that has observed `binding` (spec §12.2,
    /// [`crate::binding()`]).
    pub fn new(binding: &[S::F]) -> Self {
        let mut t = Self {
            inner: ProofTranscript::new(&[]),
            #[cfg(feature = "log")]
            log: Vec::new(),
        };
        t.observe_slice(binding);
        t
    }

    /// Appends `op()` to the log (feature `log`; nothing otherwise).
    #[inline(always)]
    fn record(&mut self, op: impl FnOnce() -> Op) {
        #[cfg(feature = "log")]
        self.log.push(op());
        #[cfg(not(feature = "log"))]
        let _ = op;
    }

    /// Observes one base element.
    pub fn observe(&mut self, x: S::F) {
        self.record(|| Op::Observe(x.as_canonical_u64()));
        self.inner.observe(x);
    }

    /// Observes base elements, in order.
    pub fn observe_slice(&mut self, xs: &[S::F]) {
        for &x in xs {
            self.observe(x);
        }
    }

    /// Observes an extension element: its coefficients in
    /// `BasedVectorSpace` order.
    pub fn observe_ext<EF: BasedVectorSpace<S::F>>(&mut self, x: &EF) {
        self.observe_slice(x.as_basis_coefficients_slice());
    }

    /// Observes a digest: its `D` elements.
    pub fn observe_digest(&mut self, d: &Digest<S::F>) {
        self.observe_slice(&d.0);
    }

    /// Samples one base element.
    pub fn sample(&mut self) -> S::F {
        let x = self.inner.sample();
        self.record(|| Op::Sample(x.as_canonical_u64()));
        x
    }

    /// Samples an extension element: one base sample per coefficient.
    pub fn sample_ext<EF: BasedVectorSpace<S::F>>(&mut self) -> EF {
        EF::from_basis_coefficients_fn(|_| self.sample())
    }

    /// Samples a query index below `2^log_n`: the low `log_n` bits of one
    /// base sample.
    ///
    /// # Panics
    ///
    /// On KoalaBear if `log_n > 24` ([`KB_MAX_INDEX_BITS`]), and whenever
    /// `2^log_n ≥ p`.
    pub fn sample_index(&mut self, log_n: usize) -> usize {
        if S::F::ORDER_U64 == KoalaBear::ORDER_U64 {
            assert!(
                log_n <= KB_MAX_INDEX_BITS,
                "query index of {log_n} bits on KoalaBear: at most {KB_MAX_INDEX_BITS}"
            );
        }
        let index = self.inner.sample_bits(log_n);
        self.record(|| Op::SampleIndex { log_n, index });
        index
    }

    /// The proof-of-work check of `bits` bits on `witness` (the verifier's
    /// side): at `bits = 0` nothing is observed or sampled and only `0`
    /// passes; otherwise `witness` is observed, then `bits` sampled bits must
    /// be zero.
    pub fn check_pow(&mut self, bits: usize, witness: S::F) -> bool {
        let valid = self.inner.check_witness(bits, witness);
        self.record(|| Op::Pow {
            bits,
            witness: witness.as_canonical_u64(),
            valid,
        });
        valid
    }

    /// The smallest valid proof-of-work witness of `bits` bits in canonical
    /// order (`0` at `bits = 0`), with the transcript advanced past its
    /// check. The search runs in parallel blocks (feature `parallel`) and
    /// returns the same witness on any number of threads.
    ///
    /// # Panics
    ///
    /// If `2^bits ≥ p`.
    pub fn grind(&mut self, bits: usize) -> S::F {
        nested_phase!(Grinding);
        let witness = if bits == 0 {
            S::F::ZERO
        } else {
            self.search(bits)
        };
        assert!(self.check_pow(bits, witness), "a valid witness");
        witness
    }

    /// The smallest `w` in `0..p` that passes the check of `bits ≥ 1` bits,
    /// scanned block by block; each block in parallel, keeping its first
    /// passing candidate in canonical order.
    fn search(&self, bits: usize) -> S::F {
        let p = S::F::ORDER_U64;
        let block = 1u64 << bits.clamp(MIN_BLOCK_BITS, MAX_BLOCK_BITS);
        let passes = |w: &u64| self.inner.clone().check_witness(bits, S::F::from_u64(*w));
        let mut start = 0u64;
        while start < p {
            let end = start + block.min(p - start);
            #[cfg(feature = "parallel")]
            let found = (start..end).into_par_iter().find_first(passes);
            #[cfg(not(feature = "parallel"))]
            let found = (start..end).find(passes);
            if let Some(w) = found {
                return S::F::from_u64(w);
            }
            start = end;
        }
        panic!("no proof-of-work witness of {bits} bits")
    }

    /// The operations so far, in order (feature `log`).
    #[cfg(feature = "log")]
    pub fn log(&self) -> &[Op] {
        &self.log
    }
}
