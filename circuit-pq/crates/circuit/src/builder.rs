//! The circuit builder: wires, gates, hints and byte range checks, recorded in
//! declaration order and compiled into one AIR by [`CircuitBuilder::build`].
//!
//! # Wires
//!
//! A [`Wire`] is one field element. It is defined in exactly one way:
//!
//! - **public** ([`CircuitBuilder::public`]): the `i`-th public value of the
//!   proof, in declaration order. A public wire must have a use (`build()`
//!   panics otherwise), except one declared by
//!   [`CircuitBuilder::public_unconstrained`]: a public value bound only by
//!   the Fiat–Shamir transcript (spec §2.5: `msg`, `k_part_one`,
//!   `k_part_two`);
//! - **constant** ([`CircuitBuilder::constant`]): a literal of the circuit
//!   (one wire per value);
//! - **witness** ([`CircuitBuilder::witness`]): assigned by the caller of
//!   [`Circuit::trace`], in declaration order;
//! - **hint output** ([`CircuitBuilder::hint`]): computed by the prover from
//!   earlier wires. A hint constrains nothing: its outputs are free until a
//!   gate binds them;
//! - **digest element** ([`CircuitBuilder::hash`], `compress`,
//!   `merkle_root`): element `e` of a hash call's digest (hash module).
//!
//! # Gates
//!
//! A [`Gate`] constrains four wires `w0..w3`:
//! `q_m·w0·w1 + q_0·w0 + q_1·w1 + q_2·w2 + q_3·w3 + q_c = 0`. One gate is
//! one trace row. A slot whose wire does not enter the constraint (`q_k = 0`,
//! and for `k < 2` also `q_m = 0`) is left unbound: its cell holds zero and is
//! not on the wire bus. The helpers ([`CircuitBuilder::add`], `sub`, `mul`,
//! `lin`, `assert_eq`, `assert_zero`, `assert_bool`) are hints and gates.
//!
//! # Range checks
//!
//! [`CircuitBuilder::range_byte`] puts its wire in slot `w0` of a row whose
//! byte query is on (`q_rng = 1`): the byte bus then requires `w0 ∈ 0..256`.
//! [`CircuitBuilder::range_bits`] splits a wire into bytes (a hint), checks
//! every byte, bounds the top byte, and binds their weighted sum to the wire.
//!
//! [`Circuit::trace`]: crate::Circuit::trace

use std::collections::BTreeMap;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicU32, Ordering};

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;

use crate::Circuit;
use crate::hash::HashCallRec;
use crate::labels::Labels;
use crate::layout;

/// One field element of a circuit; see the module documentation for the ways
/// a wire is defined. A wire carries the id of the builder that declared it:
/// a wire of another builder (or of the circuit another builder built) is
/// refused, a panic, wherever a builder or a circuit takes one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Wire {
    index: u32,
    builder: u32,
}

impl Wire {
    pub(crate) fn new(index: u32, builder: u32) -> Self {
        Self { index, builder }
    }

    /// The wire's position in declaration order.
    pub fn index(self) -> usize {
        self.index as usize
    }

    /// The id of the builder that declared it.
    pub(crate) fn builder(self) -> u32 {
        self.builder
    }
}

/// The id of the next [`CircuitBuilder`]: one per builder in the process.
static NEXT_BUILDER: AtomicU32 = AtomicU32::new(0);

/// An arithmetic gate on four wires:
/// `q_m·w0·w1 + Σ_k q_k·w_k + q_c = 0`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gate<F> {
    /// The product coefficient, on `w0·w1`.
    pub q_m: F,
    /// The linear coefficients, on `w0..w3`.
    pub q: [F; 4],
    /// The constant term.
    pub q_c: F,
}

impl<F: PrimeCharacteristicRing + Copy> Gate<F> {
    /// The gate whose every coefficient is zero (the constraint `0 = 0`).
    pub fn zero() -> Self {
        Self {
            q_m: F::ZERO,
            q: [F::ZERO; 4],
            q_c: F::ZERO,
        }
    }
}

/// A hint's computation: the output values from the input values.
pub type HintFn<F> = Box<dyn Fn(&[F]) -> Vec<F> + Send + Sync>;

/// How a wire is defined.
#[derive(Clone, Copy, Debug)]
pub(crate) enum WireDef<F> {
    /// The `index`-th public value; `transcript_only` if it may have no use
    /// ([`CircuitBuilder::public_unconstrained`]).
    Public { index: usize, transcript_only: bool },
    /// A literal.
    Constant(F),
    /// The `j`-th witness value.
    Witness(usize),
    /// Output `out` of hint `hint`.
    Hint { hint: usize, out: usize },
    /// Element `elem` of hash call `call`'s digest.
    Digest { call: usize, elem: usize },
}

/// A recorded hint: its inputs and its first output wire (the outputs are
/// consecutive wires).
pub(crate) struct Hint<F> {
    pub(crate) inputs: Vec<Wire>,
    pub(crate) first_output: u32,
    pub(crate) n_out: usize,
    pub(crate) f: HintFn<F>,
}

/// One gate row: the gate, the wire of each bound slot, and whether the
/// row's byte query is on (it reads slot 0).
#[derive(Clone, Copy, Debug)]
pub(crate) struct GateRow<F> {
    pub(crate) gate: Gate<F>,
    pub(crate) wires: [Option<Wire>; 4],
    pub(crate) range: bool,
}

/// The program a circuit was built from: everything the trace generator
/// needs. Wires, hints and rows are in declaration order.
pub(crate) struct Program<F> {
    /// The id of the builder that recorded it: every wire of the program
    /// carries it.
    pub(crate) builder: u32,
    pub(crate) wires: Vec<WireDef<F>>,
    pub(crate) hints: Vec<Hint<F>>,
    pub(crate) rows: Vec<GateRow<F>>,
    /// The hash calls, in schedule order.
    pub(crate) calls: Vec<HashCallRec>,
    pub(crate) n_public: usize,
    pub(crate) n_witness: usize,
    /// The component label of every row and call (metadata only: read by
    /// nothing that builds the AIR, the trace or the digest; `labels`
    /// module).
    pub(crate) labels: Labels,
}

impl<F> Program<F> {
    /// Panics unless `w` is a wire of this program: declared by its builder
    /// (the id every wire carries), at an index it has.
    pub(crate) fn assert_wire(&self, w: Wire) {
        assert!(
            w.builder() == self.builder,
            "{w:?} is a wire of another builder (this one is {})",
            self.builder
        );
        assert!(
            w.index() < self.wires.len(),
            "{w:?} is not a wire of this circuit"
        );
    }

    /// The wire at `index` of this program.
    #[cfg(feature = "test-config")]
    pub(crate) fn wire(&self, index: u32) -> Wire {
        Wire::new(index, self.builder)
    }
}

/// A deliberate fault in the compiled wire bus, for the tests of the layout
/// compiler's own checks (every wire on the bus has one source): [`CircuitBuilder::build`] must
/// refuse it. Not part of the circuit-writing API (feature `test-config`).
#[cfg(any(test, feature = "test-config"))]
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub enum LayoutFault {
    /// A use cell of the wire also claims to be a source of it (count `+1`).
    ExtraSource(Wire),
    /// The count of the wire's source is shifted by this amount.
    SourceCount(Wire, i64),
}

/// Records a circuit over the field of suite `S`; [`Self::build`] compiles it.
pub struct CircuitBuilder<S: AirSuite> {
    pub(crate) program: Program<S::F>,
    /// Constant wires by canonical value.
    constants: BTreeMap<u64, Wire>,
    #[cfg(any(test, feature = "test-config"))]
    faults: Vec<LayoutFault>,
    _suite: PhantomData<S>,
}

impl<S: AirSuite> Default for CircuitBuilder<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: AirSuite> CircuitBuilder<S> {
    /// An empty circuit.
    pub fn new() -> Self {
        Self {
            program: Program {
                builder: NEXT_BUILDER.fetch_add(1, Ordering::Relaxed),
                wires: Vec::new(),
                hints: Vec::new(),
                rows: Vec::new(),
                calls: Vec::new(),
                n_public: 0,
                n_witness: 0,
                labels: Labels::new(),
            },
            constants: BTreeMap::new(),
            #[cfg(any(test, feature = "test-config"))]
            faults: Vec::new(),
            _suite: PhantomData,
        }
    }

    pub(crate) fn new_wire(&mut self, def: WireDef<S::F>) -> Wire {
        let index = u32::try_from(self.program.wires.len()).expect("fewer than 2^32 wires");
        // Bus ids are `index + 1` (layout); they must stay below `u32::MAX`.
        assert!(index < u32::MAX - 1, "too many wires");
        self.program.wires.push(def);
        Wire::new(index, self.program.builder)
    }

    pub(crate) fn assert_wire(&self, w: Wire) {
        self.program.assert_wire(w);
    }

    /// The next `n` public values, in order: the proof's public values are
    /// every public wire in declaration order. Each must have a use
    /// ([`Self::build`] panics otherwise).
    pub fn public(&mut self, n: usize) -> Vec<Wire> {
        self.publics(n, false)
    }

    /// The next `n` public values, like [`Self::public`], that may have no
    /// use: public positions bound only by the Fiat–Shamir transcript, which
    /// observes every public value (spec §2.5: `msg`, `k_part_one`,
    /// `k_part_two`).
    pub fn public_unconstrained(&mut self, n: usize) -> Vec<Wire> {
        self.publics(n, true)
    }

    fn publics(&mut self, n: usize, transcript_only: bool) -> Vec<Wire> {
        (0..n)
            .map(|_| {
                let index = self.program.n_public;
                self.program.n_public += 1;
                self.new_wire(WireDef::Public {
                    index,
                    transcript_only,
                })
            })
            .collect()
    }

    /// The next witness value, assigned by the caller of `trace` in
    /// declaration order.
    pub fn witness(&mut self) -> Wire {
        let j = self.program.n_witness;
        self.program.n_witness += 1;
        self.new_wire(WireDef::Witness(j))
    }

    /// The constant `c` (one wire per value).
    pub fn constant(&mut self, c: S::F) -> Wire {
        if let Some(&w) = self.constants.get(&c.as_canonical_u64()) {
            return w;
        }
        let w = self.new_wire(WireDef::Constant(c));
        self.constants.insert(c.as_canonical_u64(), w);
        w
    }

    /// Runs `f` in the component scope `label`: every gate row (range
    /// checks included) and hash call `f` records carries the label path of
    /// the open scopes, outermost first. Scopes nest; `" / "` in `label`
    /// opens nested parts at once (`"Merkle paths / input 2"`). A Merkle
    /// path labels each level `"level i"` below its scope.
    ///
    /// Labels are metadata only: they change no constraint, trace cell,
    /// preprocessed or periodic column, nor the circuit digest (`labels`
    /// module); [`Circuit::trace_map`] reads them.
    ///
    /// # Panics
    ///
    /// On an empty label part.
    pub fn scoped<R>(&mut self, label: &str, f: impl FnOnce(&mut Self) -> R) -> R {
        let n = self.program.labels.push(label);
        let out = f(self);
        self.program.labels.pop(n);
        out
    }

    /// The gate rows recorded so far: the row the next gate takes (gadget
    /// callers record the rows of a constraint with it).
    pub fn num_gate_rows(&self) -> usize {
        self.program.rows.len()
    }

    /// The value of `w` if it is a [`Self::constant`] wire.
    pub(crate) fn constant_value(&self, w: Wire) -> Option<S::F> {
        self.assert_wire(w);
        match self.program.wires[w.index()] {
            WireDef::Constant(c) => Some(c),
            _ => None,
        }
    }

    /// `n_out` wires computed by the prover as `f(inputs)`. Unconstrained
    /// until a gate binds them. `f` must return exactly `n_out` values.
    pub fn hint(&mut self, inputs: &[Wire], n_out: usize, f: HintFn<S::F>) -> Vec<Wire> {
        inputs.iter().for_each(|&w| self.assert_wire(w));
        let hint = self.program.hints.len();
        let first_output = self.program.wires.len() as u32;
        let outputs = (0..n_out)
            .map(|out| self.new_wire(WireDef::Hint { hint, out }))
            .collect();
        self.program.hints.push(Hint {
            inputs: inputs.to_vec(),
            first_output,
            n_out,
            f,
        });
        outputs
    }

    /// One output computed by the prover as `f(inputs)`.
    pub(crate) fn hint1(
        &mut self,
        inputs: &[Wire],
        f: impl Fn(&[S::F]) -> S::F + Send + Sync + 'static,
    ) -> Wire {
        self.hint(inputs, 1, Box::new(move |v| vec![f(v)]))[0]
    }

    /// The gate `g` on `wires` (one row). A slot whose wire does not enter
    /// the constraint is left unbound (module documentation).
    pub fn gate(&mut self, g: Gate<S::F>, wires: [Wire; 4]) {
        wires.iter().for_each(|&w| self.assert_wire(w));
        let bound = |k: usize| g.q[k] != S::F::ZERO || (k < 2 && g.q_m != S::F::ZERO);
        let wires = core::array::from_fn(|k| bound(k).then_some(wires[k]));
        self.program.labels.row();
        self.program.rows.push(GateRow {
            gate: g,
            wires,
            range: false,
        });
    }

    /// Constrains `Σ c_i·w_i + c = 0`, over as many chained gates as needed
    /// (four terms per gate; a chain carries its partial sum in a hint).
    pub(crate) fn assert_lin(&mut self, terms: &[(S::F, Wire)], c: S::F) {
        let mut terms = terms.to_vec();
        let mut c = c;
        while terms.len() > 4 {
            // acc = t_0 + t_1 + t_2 + c, then continue with acc + the rest.
            let head: Vec<(S::F, Wire)> = terms.drain(..3).collect();
            let (coefs, ws): (Vec<S::F>, Vec<Wire>) = head.iter().copied().unzip();
            let acc = self.hint1(&ws, move |v| {
                v.iter().zip(&coefs).map(|(x, k)| *x * *k).sum::<S::F>() + c
            });
            let mut q = [S::F::ZERO; 4];
            let mut wires = [acc; 4];
            for (k, (coef, w)) in head.into_iter().enumerate() {
                q[k] = coef;
                wires[k] = w;
            }
            q[3] = S::F::NEG_ONE;
            self.gate(
                Gate {
                    q_m: S::F::ZERO,
                    q,
                    q_c: c,
                },
                wires,
            );
            terms.insert(0, (S::F::ONE, acc));
            c = S::F::ZERO;
        }
        let mut q = [S::F::ZERO; 4];
        let filler = terms
            .first()
            .map_or_else(|| self.constant(S::F::ZERO), |t| t.1);
        let mut wires = [filler; 4];
        for (k, (coef, w)) in terms.into_iter().enumerate() {
            q[k] = coef;
            wires[k] = w;
        }
        self.gate(
            Gate {
                q_m: S::F::ZERO,
                q,
                q_c: c,
            },
            wires,
        );
    }

    /// `Σ c_i·w_i + c`, a new wire bound by gates.
    pub fn lin(&mut self, terms: &[(S::F, Wire)], c: S::F) -> Wire {
        let (coefs, ws): (Vec<S::F>, Vec<Wire>) = terms.iter().copied().unzip();
        let out = self.hint1(&ws, move |v| {
            v.iter().zip(&coefs).map(|(x, k)| *x * *k).sum::<S::F>() + c
        });
        let mut all = terms.to_vec();
        all.push((S::F::NEG_ONE, out));
        self.assert_lin(&all, c);
        out
    }

    /// `a + b`.
    pub fn add(&mut self, a: Wire, b: Wire) -> Wire {
        self.lin(&[(S::F::ONE, a), (S::F::ONE, b)], S::F::ZERO)
    }

    /// `a − b`.
    pub fn sub(&mut self, a: Wire, b: Wire) -> Wire {
        self.lin(&[(S::F::ONE, a), (S::F::NEG_ONE, b)], S::F::ZERO)
    }

    /// `a·b`: one gate `a·b − c = 0`.
    pub fn mul(&mut self, a: Wire, b: Wire) -> Wire {
        let c = self.hint1(&[a, b], |v| v[0] * v[1]);
        self.gate(
            Gate {
                q_m: S::F::ONE,
                q: [S::F::ZERO, S::F::ZERO, S::F::NEG_ONE, S::F::ZERO],
                q_c: S::F::ZERO,
            },
            [a, b, c, c],
        );
        c
    }

    /// `a = b`.
    pub fn assert_eq(&mut self, a: Wire, b: Wire) {
        self.assert_lin(&[(S::F::ONE, a), (S::F::NEG_ONE, b)], S::F::ZERO);
    }

    /// `a = 0`.
    pub fn assert_zero(&mut self, a: Wire) {
        self.assert_lin(&[(S::F::ONE, a)], S::F::ZERO);
    }

    /// `a ∈ {0, 1}`: one gate `a·a − a = 0`.
    pub fn assert_bool(&mut self, a: Wire) {
        self.gate(
            Gate {
                q_m: S::F::ONE,
                q: [S::F::NEG_ONE, S::F::ZERO, S::F::ZERO, S::F::ZERO],
                q_c: S::F::ZERO,
            },
            [a, a, a, a],
        );
    }

    /// `w ∈ 0..256`: one row whose byte query reads `w` in slot 0.
    pub fn range_byte(&mut self, w: Wire) {
        self.assert_wire(w);
        self.program.labels.row();
        self.program.rows.push(GateRow {
            gate: Gate::zero(),
            wires: [Some(w), None, None, None],
            range: true,
        });
    }

    /// `w ∈ 0..2^k`, for `2^k < p` (`k ≤ 63` on Goldilocks, `k ≤ 30` on
    /// KoalaBear): `w = Σ_i 256^i·b_i` over `m = ⌈k/8⌉` bytes `b_i` (a hint),
    /// every byte range-checked, and the top byte bounded by `2^r`
    /// (`r = k − 8(m − 1)`) through a second byte check of `2^{8−r}·b_{m−1}`.
    /// The sum is below `2^k < p`, so it does not wrap. `k = 0` is `w = 0`.
    /// Returns the bytes, least significant first (`[w]` for `k ≤ 8`, none
    /// for `k = 0`).
    pub fn range_bits(&mut self, w: Wire, k: usize) -> Vec<Wire> {
        self.assert_wire(w);
        assert!(
            k < 64 && (1u128 << k) < u128::from(S::F::ORDER_U64),
            "range_bits: 2^{k} must be below the field order"
        );
        if k == 0 {
            self.assert_zero(w);
            return Vec::new();
        }
        let m = k.div_ceil(8);
        let r = k - 8 * (m - 1);
        let bytes = if m == 1 {
            vec![w]
        } else {
            let bytes = self.hint(
                &[w],
                m,
                Box::new(move |v| {
                    let x = v[0].as_canonical_u64();
                    (0..m)
                        .map(|i| S::F::from_u64((x >> (8 * i)) & 0xff))
                        .collect()
                }),
            );
            let mut terms: Vec<(S::F, Wire)> = bytes
                .iter()
                .enumerate()
                .map(|(i, &b)| (S::F::from_u64(1 << (8 * i)), b))
                .collect();
            terms.push((S::F::NEG_ONE, w));
            self.assert_lin(&terms, S::F::ZERO);
            bytes
        };
        bytes.iter().for_each(|&b| self.range_byte(b));
        if r < 8 {
            let top = bytes[m - 1];
            let shifted = self.lin(&[(S::F::from_u64(1 << (8 - r)), top)], S::F::ZERO);
            self.range_byte(shifted);
        }
        bytes
    }

    /// Adds a deliberate bus fault that [`Self::build`] must refuse
    /// ([`LayoutFault`]; tests of the layout compiler only).
    #[cfg(any(test, feature = "test-config"))]
    #[doc(hidden)]
    pub fn inject_layout_fault(&mut self, fault: LayoutFault) {
        self.faults.push(fault);
    }

    /// Compiles the circuit into its AIR and layout.
    ///
    /// # Panics
    ///
    /// If a [`Self::public`] wire has no use; if a wire id of the bus has
    /// two sources or counts that do not sum to zero (an internal error or
    /// an injected `LayoutFault`); or if the LogUp multiplicity bound
    /// `Σ weight · height < p` fails at the zero-knowledge height `2h` (one
    /// bit of headroom over Plonky3's own check at `h`).
    pub fn build(self) -> Circuit<S> {
        #[cfg(any(test, feature = "test-config"))]
        let faults = self.faults;
        #[cfg(not(any(test, feature = "test-config")))]
        let faults: Vec<layout::LayoutFault> = Vec::new();
        layout::compile(self.program, &faults)
    }
}
