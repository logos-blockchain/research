//! The trace generator and the constraint and bus check.

use std::collections::HashMap;

use p3_air::{Air, AirBuilder, RowWindow, check_all_constraints};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_lookup::{Count, InteractionBuilder};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use pq_air::AirSuite;

use crate::Circuit;
use crate::builder::WireDef;
use crate::layout::{BYTE_BUS, BYTE_TABLE, MAIN, WIRE_BUS};

/// A main trace of a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace<F: Clone + Send + Sync> {
    /// The main trace: `height` rows of the circuit's main width.
    pub main: RowMajorMatrix<F>,
}

impl<F: Clone + Send + Sync + Copy> Trace<F> {
    /// The cell at `(row, column)`.
    pub fn get(&self, row: usize, column: usize) -> F {
        self.main.values[row * self.main.width + column]
    }

    /// Sets the cell at `(row, column)` (negative tests).
    pub fn set(&mut self, row: usize, column: usize, value: F) {
        let width = self.main.width;
        self.main.values[row * width + column] = value;
    }
}

/// A public or witness vector that does not fit the circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// The public vector's length is not the circuit's public count.
    PublicLength { expected: usize, got: usize },
    /// The witness vector's length is not the circuit's witness count.
    WitnessLength { expected: usize, got: usize },
    /// A hint returned the wrong number of values.
    HintArity {
        hint: usize,
        expected: usize,
        got: usize,
    },
}

/// Why a trace does not satisfy its circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// The public vector or the trace does not have the circuit's shape.
    Shape,
    /// The wire bus does not balance: a use cell differs from its source.
    Bus,
    /// The byte bus does not balance: a byte query outside `0..256`, or
    /// multiplicities that do not count the queries.
    Byte,
    /// A gate constraint fails on `row` (the first failing row).
    Constraint { row: usize },
}

impl<S: AirSuite> Circuit<S> {
    /// The main trace for `publics` and `witness`: every wire's value (hints
    /// evaluated in declaration order), the gate cells, and the byte
    /// multiplicities. A query outside `0..256` has no table entry to count
    /// it: the trace is produced and [`Self::check`] reports
    /// [`CheckError::Byte`].
    pub fn trace(&self, publics: &[S::F], witness: &[S::F]) -> Result<Trace<S::F>, WitnessError> {
        let program = &self.program;
        if publics.len() != program.n_public {
            return Err(WitnessError::PublicLength {
                expected: program.n_public,
                got: publics.len(),
            });
        }
        if witness.len() != program.n_witness {
            return Err(WitnessError::WitnessLength {
                expected: program.n_witness,
                got: witness.len(),
            });
        }

        let mut values: Vec<S::F> = Vec::with_capacity(program.wires.len());
        for def in &program.wires {
            match *def {
                WireDef::Public { index, .. } => values.push(publics[index]),
                WireDef::Constant(c) => values.push(c),
                WireDef::Witness(j) => values.push(witness[j]),
                // A hint's outputs are consecutive wires: all are pushed with
                // its first one. Its inputs are earlier wires, all known.
                WireDef::Hint { out, .. } if out > 0 => {}
                WireDef::Hint { hint, .. } => {
                    let h = &program.hints[hint];
                    debug_assert_eq!(h.first_output as usize, values.len());
                    let inputs: Vec<S::F> = h.inputs.iter().map(|w| values[w.index()]).collect();
                    let outputs = (h.f)(&inputs);
                    if outputs.len() != h.n_out {
                        return Err(WitnessError::HintArity {
                            hint,
                            expected: h.n_out,
                            got: outputs.len(),
                        });
                    }
                    values.extend(outputs);
                }
            }
        }

        let height = self.air.height();
        let mut main = RowMajorMatrix::new(vec![S::F::ZERO; height * MAIN.width], MAIN.width);
        for (r, gate_row) in program.rows.iter().enumerate() {
            for (k, w) in gate_row.wires.iter().enumerate() {
                if let Some(w) = w {
                    main.values[r * MAIN.width + MAIN.w.start + k] = values[w.index()];
                }
            }
        }
        let mut trace = Trace { main };
        self.fill_byte_multiplicities(&mut trace);
        Ok(trace)
    }

    /// The byte multiplicities of `trace`: the count of each table entry
    /// among the byte queries, read from the trace's own query cells. A
    /// query outside `0..256` has no entry to count it.
    fn fill_byte_multiplicities(&self, trace: &mut Trace<S::F>) {
        let width = trace.main.width;
        let mut mult = vec![0u64; BYTE_TABLE];
        for (r, gate_row) in self.program.rows.iter().enumerate() {
            if gate_row.range {
                let v = trace.main.values[r * width + MAIN.w.start];
                if let Some(m) = usize::try_from(v.as_canonical_u64())
                    .ok()
                    .and_then(|i| mult.get_mut(i))
                {
                    *m += 1;
                }
            }
        }
        for (r, m) in mult.into_iter().enumerate() {
            trace.main.values[r * width + MAIN.mult] = S::F::from_u64(m);
        }
    }

    /// Recomputes the byte multiplicities of a tampered `trace` from its
    /// query cells, as a cheating prover would (negative tests only).
    #[cfg(feature = "test-config")]
    #[doc(hidden)]
    pub fn recount_bytes(&self, trace: &mut Trace<S::F>) {
        self.fill_byte_multiplicities(trace);
    }

    /// Checks `trace` against the circuit with `publics`: the wire bus
    /// balance, the byte bus balance, then every constraint on every row
    /// (Plonky3's constraint checker), reporting the first failure in that
    /// order. A tampered cell usually breaks a gate as well; the buses come
    /// first so that a bus failure is reported as such. Fast: no proof.
    pub fn check(&self, trace: &Trace<S::F>, publics: &[S::F]) -> Result<(), CheckError> {
        let main = &trace.main;
        if publics.len() != self.program.n_public
            || main.width() != MAIN.width
            || main.height() != self.air.height()
        {
            return Err(CheckError::Shape);
        }
        let balances = bus_balances(&self.air, main, publics);
        for (bus, error) in [(WIRE_BUS, CheckError::Bus), (BYTE_BUS, CheckError::Byte)] {
            if balances
                .get(bus)
                .is_some_and(|tuples| tuples.values().any(|m| !m.is_zero()))
            {
                return Err(error);
            }
        }
        let report = check_all_constraints(&self.air, main, publics, Some(1));
        match report.failures.first() {
            Some(failure) => Err(CheckError::Constraint { row: failure.row }),
            None => Ok(()),
        }
    }
}

/// The net multiplicity of every tuple of every bus over the trace: each
/// row's interactions, as the AIR declares them, evaluated on the trace.
fn bus_balances<F: Field, A>(
    air: &A,
    main: &RowMajorMatrix<F>,
    publics: &[F],
) -> HashMap<String, HashMap<Vec<F>, F>>
where
    A: for<'a> Air<BalanceBuilder<'a, F>>,
{
    let prep = air.preprocessed_trace();
    let height = main.height();
    let mut balances = HashMap::new();
    for row in 0..height {
        let next = (row + 1) % height;
        let row_of = |m: &RowMajorMatrix<F>, r: usize| -> Vec<F> {
            m.values[r * m.width..(r + 1) * m.width].to_vec()
        };
        let (main_local, main_next) = (row_of(main, row), row_of(main, next));
        let (prep_local, prep_next) = match &prep {
            Some(p) => (row_of(p, row), row_of(p, next)),
            None => (Vec::new(), Vec::new()),
        };
        let mut builder = BalanceBuilder {
            main: RowWindow::from_two_rows(&main_local, &main_next),
            prep: RowWindow::from_two_rows(&prep_local, &prep_next),
            publics,
            row,
            height,
            balances: &mut balances,
        };
        air.eval(&mut builder);
    }
    balances
}

/// Evaluates one row's interactions on the trace and adds them to the bus
/// balances; ignores the constraints (checked separately).
struct BalanceBuilder<'a, F> {
    main: RowWindow<'a, F>,
    prep: RowWindow<'a, F>,
    publics: &'a [F],
    row: usize,
    height: usize,
    balances: &'a mut HashMap<String, HashMap<Vec<F>, F>>,
}

impl<'a, F: Field> AirBuilder for BalanceBuilder<'a, F> {
    type F = F;
    type Expr = F;
    type Var = F;
    type PreprocessedWindow = RowWindow<'a, F>;
    type MainWindow = RowWindow<'a, F>;
    type PublicVar = F;
    type PeriodicVar = F;

    fn main(&self) -> Self::MainWindow {
        self.main
    }

    fn preprocessed(&self) -> &Self::PreprocessedWindow {
        &self.prep
    }

    fn is_first_row(&self) -> F {
        F::from_bool(self.row == 0)
    }

    fn is_last_row(&self) -> F {
        F::from_bool(self.row + 1 == self.height)
    }

    fn is_transition(&self) -> F {
        F::from_bool(self.row + 1 < self.height)
    }

    fn assert_zero<I: Into<F>>(&mut self, _x: I) {}

    fn public_values(&self) -> &[F] {
        self.publics
    }

    fn periodic_values(&self) -> &[F] {
        &[]
    }
}

impl<F: Field> InteractionBuilder for BalanceBuilder<'_, F> {
    fn push_interaction<E: Into<F>>(
        &mut self,
        bus_name: &str,
        fields: impl IntoIterator<Item = E>,
        count: impl Into<Count<F>>,
    ) {
        let (count, _) = count.into().into_parts();
        if count.is_zero() {
            return;
        }
        let key: Vec<F> = fields.into_iter().map(Into::into).collect();
        *self
            .balances
            .entry(bus_name.to_string())
            .or_default()
            .entry(key)
            .or_insert(F::ZERO) += count;
    }

    fn push_local_interaction(&mut self, tuples: impl IntoIterator<Item = (Vec<F>, Count<F>)>) {
        // The statement AIR declares no local interaction.
        assert!(
            tuples.into_iter().next().is_none(),
            "unexpected local interaction"
        );
    }
}
