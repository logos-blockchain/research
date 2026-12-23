//! B's symbolic AIR builder: it runs a `pq-circuit` AIR's `eval` once and
//! records its constraints and bus interactions as expression trees
//! ([`Sym`]) over the row's inputs ([`Input`]). It implements Plonky3's
//! builder traits (`p3_air::AirBuilder`, `p3_lookup::InteractionBuilder`),
//! the AIR's interface, the way `pq-circuit`'s balance builder does;
//! everything behind them is B's own. [`crate::arith::Program::compile`]
//! turns the trees into a DAG.
//!
//! Constant folding is the only simplification: `c + c'`, `c − c'`, `−c`,
//! `c·c'` of constants, `x + 0`, `x − 0`, `0 − x`, `x·0`, `x·1`. A
//! constraint is kept even when it folds to a constant (the count of
//! constraints is the AIR's).

use core::fmt;
use core::iter::{Product, Sum};
use core::marker::PhantomData;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::Arc;

use p3_air::{AirBuilder, WindowAccess};
use p3_field::{Algebra, Dup, Field, PrimeCharacteristicRing};
use p3_lookup::{Count, InteractionBuilder};

/// An input of a constraint at a row: a trace cell, a public value or a
/// selector polynomial.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Input {
    /// Main column `c` on the current row.
    Main(usize),
    /// Main column `c` on the next row.
    Next(usize),
    /// Preprocessed column `c` on the current row.
    Prep(usize),
    /// Preprocessed column `c` on the next row.
    PrepNext(usize),
    /// Periodic column `c` (its value at the row).
    Periodic(usize),
    /// Public value `i`.
    Public(usize),
    /// The first-row selector `L_0(X)`: `1` on row 0, `0` on the others.
    First,
    /// The last-row selector `L_{N−1}(X)`: `1` on row `N − 1`, `0` on the
    /// others.
    Last,
    /// The transition selector `X − ω^{N−1}`: `0` on the last row only.
    Transition,
}

impl Input {
    /// The degree of the input as a multiple of the trace length `N`: `1`
    /// for a cell, a periodic column and a selector (a periodic column of
    /// period `p` has degree `N − N/p`; `X − ω^{N−1}` has degree `1 ≤ N`),
    /// `0` for a public value.
    pub fn degree(self) -> usize {
        match self {
            Self::Public(_) => 0,
            _ => 1,
        }
    }
}

/// A variable of the symbolic builder: one [`Input`].
pub struct SymVar<F> {
    /// The input.
    pub input: Input,
    _f: PhantomData<F>,
}

impl<F> SymVar<F> {
    const fn new(input: Input) -> Self {
        Self {
            input,
            _f: PhantomData,
        }
    }
}

impl<F> Clone for SymVar<F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<F> Copy for SymVar<F> {}

impl<F> fmt::Debug for SymVar<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.input.fmt(f)
    }
}

/// A symbolic expression: a tree over [`Input`]s and constants.
#[derive(Clone, Debug)]
pub enum Sym<F> {
    /// A constant.
    Const(F),
    /// An input.
    Input(Input),
    /// `x + y`.
    Add(Arc<Self>, Arc<Self>),
    /// `x − y`.
    Sub(Arc<Self>, Arc<Self>),
    /// `−x`.
    Neg(Arc<Self>),
    /// `x · y`.
    Mul(Arc<Self>, Arc<Self>),
}

impl<F: Field> Sym<F> {
    fn as_const(&self) -> Option<F> {
        match self {
            Self::Const(c) => Some(*c),
            _ => None,
        }
    }

    fn is(&self, c: F) -> bool {
        self.as_const() == Some(c)
    }

    fn add_sym(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_const(), rhs.as_const()) {
            return Self::Const(a + b);
        }
        if self.is(F::ZERO) {
            return rhs;
        }
        if rhs.is(F::ZERO) {
            return self;
        }
        Self::Add(Arc::new(self), Arc::new(rhs))
    }

    fn sub_sym(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_const(), rhs.as_const()) {
            return Self::Const(a - b);
        }
        if self.is(F::ZERO) {
            return rhs.neg_sym();
        }
        if rhs.is(F::ZERO) {
            return self;
        }
        Self::Sub(Arc::new(self), Arc::new(rhs))
    }

    fn neg_sym(self) -> Self {
        match self.as_const() {
            Some(c) => Self::Const(-c),
            None => Self::Neg(Arc::new(self)),
        }
    }

    fn mul_sym(self, rhs: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_const(), rhs.as_const()) {
            return Self::Const(a * b);
        }
        if self.is(F::ZERO) || rhs.is(F::ZERO) {
            return Self::Const(F::ZERO);
        }
        if self.is(F::ONE) {
            return rhs;
        }
        if rhs.is(F::ONE) {
            return self;
        }
        Self::Mul(Arc::new(self), Arc::new(rhs))
    }
}

impl<F: Field> From<F> for Sym<F> {
    fn from(c: F) -> Self {
        Self::Const(c)
    }
}

impl<F: Field> From<SymVar<F>> for Sym<F> {
    fn from(v: SymVar<F>) -> Self {
        Self::Input(v.input)
    }
}

impl<F: Field> Default for Sym<F> {
    fn default() -> Self {
        Self::Const(F::ZERO)
    }
}

impl<F: Field> Dup for Sym<F> {
    fn dup(&self) -> Self {
        self.clone()
    }
}

impl<F: Field, T: Into<Self>> Add<T> for Sym<F> {
    type Output = Self;
    fn add(self, rhs: T) -> Self {
        self.add_sym(rhs.into())
    }
}

impl<F: Field, T: Into<Self>> Sub<T> for Sym<F> {
    type Output = Self;
    fn sub(self, rhs: T) -> Self {
        self.sub_sym(rhs.into())
    }
}

impl<F: Field, T: Into<Self>> Mul<T> for Sym<F> {
    type Output = Self;
    fn mul(self, rhs: T) -> Self {
        self.mul_sym(rhs.into())
    }
}

impl<F: Field> Neg for Sym<F> {
    type Output = Self;
    fn neg(self) -> Self {
        self.neg_sym()
    }
}

impl<F: Field, T: Into<Self>> AddAssign<T> for Sym<F> {
    fn add_assign(&mut self, rhs: T) {
        *self = self.clone() + rhs;
    }
}

impl<F: Field, T: Into<Self>> SubAssign<T> for Sym<F> {
    fn sub_assign(&mut self, rhs: T) {
        *self = self.clone() - rhs;
    }
}

impl<F: Field, T: Into<Self>> MulAssign<T> for Sym<F> {
    fn mul_assign(&mut self, rhs: T) {
        *self = self.clone() * rhs;
    }
}

impl<F: Field, T: Into<Self>> Sum<T> for Sym<F> {
    fn sum<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.map(Into::into)
            .reduce(|a, b| a + b)
            .unwrap_or(Self::Const(F::ZERO))
    }
}

impl<F: Field, T: Into<Self>> Product<T> for Sym<F> {
    fn product<I: Iterator<Item = T>>(iter: I) -> Self {
        iter.map(Into::into)
            .reduce(|a, b| a * b)
            .unwrap_or(Self::Const(F::ONE))
    }
}

impl<F: Field> PrimeCharacteristicRing for Sym<F> {
    type PrimeSubfield = F::PrimeSubfield;

    const ZERO: Self = Self::Const(F::ZERO);
    const ONE: Self = Self::Const(F::ONE);
    const TWO: Self = Self::Const(F::TWO);
    const NEG_ONE: Self = Self::Const(F::NEG_ONE);

    fn from_prime_subfield(f: Self::PrimeSubfield) -> Self {
        Self::Const(F::from_prime_subfield(f))
    }
}

impl<F: Field> Algebra<F> for Sym<F> {}

impl<F: Field> Algebra<SymVar<F>> for Sym<F> {}

impl<F: Field, T: Into<Sym<F>>> Add<T> for SymVar<F> {
    type Output = Sym<F>;
    fn add(self, rhs: T) -> Sym<F> {
        Sym::from(self) + rhs
    }
}

impl<F: Field, T: Into<Sym<F>>> Sub<T> for SymVar<F> {
    type Output = Sym<F>;
    fn sub(self, rhs: T) -> Sym<F> {
        Sym::from(self) - rhs
    }
}

impl<F: Field, T: Into<Sym<F>>> Mul<T> for SymVar<F> {
    type Output = Sym<F>;
    fn mul(self, rhs: T) -> Sym<F> {
        Sym::from(self) * rhs
    }
}

/// The two rows a constraint reads of a trace (main or preprocessed).
pub struct Window<F> {
    local: Arc<[SymVar<F>]>,
    next: Arc<[SymVar<F>]>,
}

impl<F> Clone for Window<F> {
    fn clone(&self) -> Self {
        Self {
            local: Arc::clone(&self.local),
            next: Arc::clone(&self.next),
        }
    }
}

impl<F> Window<F> {
    fn new(width: usize, local: fn(usize) -> Input, next: fn(usize) -> Input) -> Self {
        Self {
            local: (0..width).map(|c| SymVar::new(local(c))).collect(),
            next: (0..width).map(|c| SymVar::new(next(c))).collect(),
        }
    }
}

impl<F> WindowAccess<SymVar<F>> for Window<F> {
    fn current_slice(&self) -> &[SymVar<F>] {
        &self.local
    }

    fn next_slice(&self) -> &[SymVar<F>] {
        &self.next
    }
}

/// A bus interaction as the AIR pushed it.
#[derive(Clone, Debug)]
pub struct SymInteraction<F> {
    /// The bus name.
    pub bus: String,
    /// The tuple.
    pub fields: Vec<Sym<F>>,
    /// The signed multiplicity.
    pub count: Sym<F>,
    /// The declared per-row bound of `|count|`.
    pub count_weight: u32,
}

/// The symbolic builder: the AIR's widths in, its constraints and
/// interactions out.
pub struct SymBuilder<F> {
    main: Window<F>,
    prep: Window<F>,
    publics: Vec<SymVar<F>>,
    periodic: Vec<SymVar<F>>,
    /// The constraints, in the order the AIR asserted them.
    pub constraints: Vec<Sym<F>>,
    /// The global interactions, in the order the AIR pushed them.
    pub interactions: Vec<SymInteraction<F>>,
}

impl<F> SymBuilder<F> {
    /// A builder for an AIR of these widths.
    pub fn new(main: usize, prep: usize, publics: usize, periodic: usize) -> Self {
        Self {
            main: Window::new(main, Input::Main, Input::Next),
            prep: Window::new(prep, Input::Prep, Input::PrepNext),
            publics: (0..publics)
                .map(|i| SymVar::new(Input::Public(i)))
                .collect(),
            periodic: (0..periodic)
                .map(|c| SymVar::new(Input::Periodic(c)))
                .collect(),
            constraints: Vec::new(),
            interactions: Vec::new(),
        }
    }
}

impl<F: Field> AirBuilder for SymBuilder<F> {
    type F = F;
    type Expr = Sym<F>;
    type Var = SymVar<F>;
    type PreprocessedWindow = Window<F>;
    type MainWindow = Window<F>;
    type PublicVar = SymVar<F>;
    type PeriodicVar = SymVar<F>;

    fn main(&self) -> Self::MainWindow {
        self.main.clone()
    }

    fn preprocessed(&self) -> &Self::PreprocessedWindow {
        &self.prep
    }

    fn is_first_row(&self) -> Sym<F> {
        Sym::Input(Input::First)
    }

    fn is_last_row(&self) -> Sym<F> {
        Sym::Input(Input::Last)
    }

    fn is_transition(&self) -> Sym<F> {
        Sym::Input(Input::Transition)
    }

    fn assert_zero<I: Into<Sym<F>>>(&mut self, x: I) {
        self.constraints.push(x.into());
    }

    fn public_values(&self) -> &[SymVar<F>] {
        &self.publics
    }

    fn periodic_values(&self) -> &[SymVar<F>] {
        &self.periodic
    }
}

impl<F: Field> InteractionBuilder for SymBuilder<F> {
    fn push_interaction<E: Into<Sym<F>>>(
        &mut self,
        bus_name: &str,
        fields: impl IntoIterator<Item = E>,
        count: impl Into<Count<Sym<F>>>,
    ) {
        let (count, count_weight) = count.into().into_parts();
        self.interactions.push(SymInteraction {
            bus: bus_name.to_owned(),
            fields: fields.into_iter().map(Into::into).collect(),
            count,
            count_weight,
        });
    }

    /// B proves global interactions only; the statement AIRs declare no
    /// local one.
    ///
    /// # Panics
    ///
    /// On a local interaction.
    fn push_local_interaction(
        &mut self,
        tuples: impl IntoIterator<Item = (Vec<Sym<F>>, Count<Sym<F>>)>,
    ) {
        assert!(
            tuples.into_iter().next().is_none(),
            "prover B: local interactions are not supported"
        );
    }

    /// B proves global interactions only; the statement AIRs declare no
    /// exclusive one (Plonky3's default would drop it silently).
    ///
    /// # Panics
    ///
    /// On an exclusive interaction.
    fn push_exclusive_interaction(
        &mut self,
        bus_name: &str,
        branches: impl IntoIterator<Item = (Sym<F>, Count<Sym<F>>, Vec<Sym<F>>)>,
    ) {
        assert!(
            branches.into_iter().next().is_none(),
            "prover B: exclusive interactions are not supported (bus {bus_name})"
        );
    }
}
