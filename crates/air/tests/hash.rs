//! Tests of the sponge and Jive AIR (spec §1.2, §1.4, §2.6 O4) on the four
//! suites: every derivation of the statements (spec §5.2) and the compression
//! give the native digest with the permutation count of the spec table, the
//! honest trace proves and verifies, and the negative tests N4 of spec §2.6:
//! a trace honest except for one lane that the hash definitions fix — the
//! capacity length or a tag lane, the initial rate, a zero-filled tail lane
//! of the last block, a Jive zero lane, a capacity lane carried between two
//! permutations, the lanes the digest is read from — is rejected by the
//! constraint check and yields no accepted proof.
//!
//! A lane is changed in one of two ways, as a prover would: in the
//! permutation input only (`Via::Input`, the absorbed cells unchanged), or in
//! the input and in the absorbed cells together (`Via::Absorbed`); the
//! permutation and the rest of the call are recomputed either way. Each
//! negative test pins the row and the constraint class that reject it
//! (`Class`, in the order of `HashAir::eval`), so an AIR without that class
//! would accept.
//!
//! The absorbed cells are held on every row of a permutation and the digest
//! on the `D` rows ending at a call's output row (the window), so that a
//! host AIR can read input lane `r` and digest element `e` on rows of their
//! own: held-cell and window tamper tests check both.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_air::symbolic::{AirLayout, get_max_constraint_degree};
use p3_air::{BaseAir, check_all_constraints};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use pq_air::config::{test_config_gl, test_config_kb};
use pq_air::{
    AirSuite, HashAir, HashCall, HashCallShape, ModeSelector, PermutationAir, PermutationWitness,
};
use pq_primitives::{Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Suite, dst_tag, limb_layout};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

/// A derivation of spec §5.2: its DST (`None` for the compression), its input
/// length `len(SE, D, L)`, and `(n, permutations, free tail lanes)` on
/// Goldilocks and KoalaBear (§5.2 "Permutation counts", §2.6 O4 table).
struct Derivation {
    name: &'static str,
    dst: Option<Dst>,
    len: fn(usize, usize, usize) -> usize,
    gl: (usize, usize, usize),
    kb: (usize, usize, usize),
}

/// The spec tables: §5.2 permutation counts, §2.6 O4 free tail lanes (the
/// compression's are its zero lanes `2D..W`).
#[rustfmt::skip]
const TABLE: [Derivation; 14] = [
    Derivation { name: "nullifier key",        dst: Some(Dst::NfKdfV1),               len: |se, _, _| se,             gl: (3, 1, 5),  kb: (6, 1, 9) },
    Derivation { name: "public key",           dst: Some(Dst::Kdf),                   len: |se, _, _| se,             gl: (3, 1, 5),  kb: (6, 1, 9) },
    Derivation { name: "note commitment",      dst: Some(Dst::NoteCmV1),              len: |_, d, l| l + 3 * d,       gl: (14, 2, 2), kb: (31, 3, 14) },
    Derivation { name: "note nullifier",       dst: Some(Dst::NoteNfV1),              len: |se, d, _| d + se,         gl: (7, 1, 1),  kb: (15, 1, 0) },
    Derivation { name: "eligible set leaf",    dst: Some(Dst::EligibleSetLeafV1),     len: |_, d, _| 2 * d,           gl: (8, 1, 0),  kb: (18, 2, 12) },
    Derivation { name: "nullifier IMT leaf",   dst: Some(Dst::NullifierImtLeafV1),    len: |_, d, _| 2 * d,           gl: (8, 1, 0),  kb: (18, 2, 12) },
    Derivation { name: "nonce seed",           dst: Some(Dst::NonceSeedV1),           len: |se, d, _| 4 * d + se,     gl: (19, 3, 5), kb: (42, 3, 3) },
    Derivation { name: "lottery ticket",       dst: Some(Dst::LeadV1),                len: |se, d, l| 2 * d + l + se, gl: (13, 2, 3), kb: (28, 2, 2) },
    Derivation { name: "entropy contribution", dst: Some(Dst::NonceContribV1),        len: |se, d, l| l + d + se,     gl: (9, 2, 7),  kb: (19, 2, 11) },
    Derivation { name: "reward nonce",         dst: Some(Dst::RewardNonceV1),         len: |se, _, l| l + se,         gl: (5, 1, 3),  kb: (10, 1, 5) },
    Derivation { name: "PoW ticket",           dst: Some(Dst::Empty),                 len: |se, d, _| se + d,         gl: (7, 1, 1),  kb: (15, 1, 0) },
    Derivation { name: "selection randomness", dst: Some(Dst::SelectionRandomnessV1), len: |se, d, _| se + 1 + d,     gl: (8, 1, 0),  kb: (16, 2, 14) },
    Derivation { name: "key nullifier",        dst: Some(Dst::KeyNullifierV1),        len: |_, d, _| d,               gl: (4, 1, 4),  kb: (9, 1, 6) },
    Derivation { name: "compression",          dst: None,                             len: |_, d, _| 2 * d,           gl: (8, 1, 4),  kb: (18, 1, 6) },
];

fn derivation(name: &str) -> &'static Derivation {
    TABLE
        .iter()
        .find(|row| row.name == name)
        .expect("a derivation of the table")
}

fn is_goldilocks<S: Suite>() -> bool {
    S::WIDTH == 12
}

/// `(n, permutations, free tail lanes)` of `row` for `S`, from the table.
fn expected<S: Suite>(row: &Derivation) -> (usize, usize, usize) {
    if is_goldilocks::<S>() { row.gl } else { row.kb }
}

/// The shape of `row` for `S`, its length from the formula.
fn shape<S: Suite>(row: &Derivation) -> HashCallShape {
    let l = limb_layout::<S::F>().0;
    let n = (row.len)(S::SECRET_LEN, S::DIGEST_LEN, l);
    match row.dst {
        Some(dst) => HashCallShape::Sponge { dst, len: n },
        None => HashCallShape::Jive,
    }
}

fn random_elems<S: Suite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

/// A call of `shape` on random inputs.
fn random_call<S: Suite>(rng: &mut SmallRng, shape: HashCallShape) -> HashCall<S::F> {
    match shape {
        HashCallShape::Sponge { dst, len } => HashCall::Sponge {
            dst,
            input: random_elems::<S>(rng, len),
        },
        HashCallShape::Jive => HashCall::Jive {
            left: random_elems::<S>(rng, S::DIGEST_LEN),
            right: random_elems::<S>(rng, S::DIGEST_LEN),
        },
    }
}

/// The native digest of `call`.
fn native<S: Suite>(call: &HashCall<S::F>) -> Digest<S::F> {
    match call {
        HashCall::Sponge { dst, input } => S::hash(*dst, input),
        HashCall::Jive { left, right } => {
            S::compress(&Digest(left.clone()), &Digest(right.clone()))
        }
    }
}

/// An instance of `shapes` and random calls of it.
fn instance<S: AirSuite>(
    shapes: Vec<HashCallShape>,
    seed: u64,
) -> (HashAir<S>, Vec<HashCall<S::F>>) {
    let mut rng = SmallRng::seed_from_u64(seed);
    let calls = shapes
        .iter()
        .map(|&s| random_call::<S>(&mut rng, s))
        .collect();
    (HashAir::new(shapes), calls)
}

/// The instance of every derivation of the table, in table order.
fn table_instance<S: AirSuite>(seed: u64) -> (HashAir<S>, Vec<HashCall<S::F>>) {
    instance(TABLE.iter().map(shape::<S>).collect(), seed)
}

fn satisfied<S: AirSuite>(air: &HashAir<S>, trace: &RowMajorMatrix<S::F>) -> bool {
    check_all_constraints(air, trace, &[], None).is_ok()
}

/// The constraint classes of the hash AIR, in the order `HashAir::eval`
/// asserts them (module documentation of `hash.rs`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Class {
    /// The permutation rows (`PermutationAir::eval_rows`).
    Permutation,
    /// The input of a call's first permutation: `x = [n, tag] ‖ 0 + a`.
    First,
    /// The carry and absorption into the next permutation of a call.
    Absorb,
    /// The absorbed cells outside the mask are zero.
    Mask,
    /// The absorbed cells held down to the output row.
    Hold,
    /// The digest cells: the digest on the output row, zero outside the
    /// window.
    Digest,
    /// The digest held inside the window.
    Window,
}

/// The class of every constraint of one row: the permutation's (counted on
/// a permutation instance), then `W` First, `W` Absorb, `W` Mask, `W` Hold,
/// `D` Digest and `D` Window constraints.
fn classes<S: AirSuite>() -> Vec<Class> {
    let perm = PermutationAir::<S>::new(1);
    let perm_trace = perm.generate_trace(&[vec![S::F::ZERO; S::WIDTH]]);
    // The standalone AIR's input block (kb-rpo: zero off row 0, the entry
    // check) is not the hash AIR's: its First and Absorb are.
    let p = check_all_constraints(&perm, &perm_trace, &[], None).total_constraints_per_row
        - 2 * PermutationAir::<S>::standalone_input_width();
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    [
        (Class::Permutation, p),
        (Class::First, w),
        (Class::Absorb, w),
        (Class::Mask, w),
        (Class::Hold, w),
        (Class::Digest, d),
        (Class::Window, d),
    ]
    .into_iter()
    .flat_map(|(class, n)| std::iter::repeat_n(class, n))
    .collect()
}

/// The `(row, class)` of every failing constraint.
fn failures<S: AirSuite>(
    air: &HashAir<S>,
    trace: &RowMajorMatrix<S::F>,
) -> BTreeSet<(usize, Class)> {
    let classes = classes::<S>();
    let report = check_all_constraints(air, trace, &[], None);
    assert_eq!(
        report.total_constraints_per_row,
        classes.len(),
        "{}: constraints per row",
        S::NAME
    );
    report
        .failures
        .iter()
        .map(|f| (f.row, classes[f.constraint]))
        .collect()
}

fn rows_per_permutation<S: AirSuite>() -> usize {
    PermutationAir::<S>::rows_per_permutation()
}

/// The first row of permutation `k` of the trace.
fn first_row<S: AirSuite>(k: usize) -> usize {
    k * rows_per_permutation::<S>()
}

/// The output row of permutation `k` of the trace.
fn output_row<S: AirSuite>(k: usize) -> usize {
    (k + 1) * rows_per_permutation::<S>() - 1
}

/// How a lane is changed: in the permutation input only, or in the input and
/// the absorbed cells together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Via {
    Input,
    Absorbed,
}

/// The trace of `calls` with permutation `k`'s witness changed by `edit`,
/// and the rest of that call recomputed as a prover would: each later
/// permutation's input is the previous output plus its absorbed cells, the
/// digest from the last output (`HashAir::trace_from_witness`).
fn retrace<S: AirSuite>(
    air: &HashAir<S>,
    calls: &[HashCall<S::F>],
    k: usize,
    edit: impl FnOnce(&mut PermutationWitness<S::F>),
) -> RowMajorMatrix<S::F> {
    let mut witness = air.witness(calls);
    edit(&mut witness[k]);
    let call = call_of(air, k);
    let end = air.first_permutation(call) + air.schedule[call].permutations::<S>();
    for j in k + 1..end {
        let mut out = witness[j - 1].input.clone();
        S::permute(&mut out);
        let next = &mut witness[j];
        next.input = out
            .iter()
            .zip(&next.absorbed)
            .map(|(&o, &a)| o + a)
            .collect();
    }
    air.trace_from_witness(&witness)
}

/// The trace of `calls` with lane `lane` of permutation `k`'s input
/// increased by one (and its absorbed cell, `Via::Absorbed`), the rest of
/// the call recomputed ([`retrace`]).
fn tampered<S: AirSuite>(
    air: &HashAir<S>,
    calls: &[HashCall<S::F>],
    k: usize,
    lane: usize,
    via: Via,
) -> RowMajorMatrix<S::F> {
    retrace(air, calls, k, |w| {
        w.input[lane] += S::F::ONE;
        if via == Via::Absorbed {
            w.absorbed[lane] += S::F::ONE;
        }
    })
}

/// The call of permutation `k`.
fn call_of<S: AirSuite>(air: &HashAir<S>, k: usize) -> usize {
    (0..air.schedule.len())
        .rev()
        .find(|&c| air.first_permutation(c) <= k)
        .expect("a call")
}

/// The expected rejection of a lane changed in permutation `k`: the absorbed
/// cell, held on every row of the permutation, is outside the mask on each
/// of them (`Via::Absorbed`), or the input is not the initial state plus the
/// absorbed cells (first permutation of a call) or the previous output plus
/// them (later permutations).
fn rejection<S: AirSuite>(air: &HashAir<S>, k: usize, via: Via) -> BTreeSet<(usize, Class)> {
    let first = air.first_permutation(call_of(air, k)) == k;
    match (via, first) {
        (Via::Absorbed, _) => (first_row::<S>(k)..=output_row::<S>(k))
            .map(|row| (row, Class::Mask))
            .collect(),
        (Via::Input, true) => BTreeSet::from([(first_row::<S>(k), Class::First)]),
        (Via::Input, false) => BTreeSet::from([(output_row::<S>(k - 1), Class::Absorb)]),
    }
}

/// Asserts that changing lane `lane` of permutation `k` (both ways) changes
/// the call's digest — a forgery, not a no-op — and is rejected exactly as
/// [`rejection`] says.
fn assert_lane_fixed<S: AirSuite>(
    air: &HashAir<S>,
    calls: &[HashCall<S::F>],
    k: usize,
    lane: usize,
    what: &str,
) {
    let call = call_of(air, k);
    let honest = air.digest(&air.generate_trace(calls), call);
    for via in [Via::Input, Via::Absorbed] {
        let trace = tampered(air, calls, k, lane, via);
        assert_ne!(
            air.digest(&trace, call),
            honest,
            "{}: {what}, lane {lane} of permutation {k} ({via:?}): digest unchanged",
            S::NAME
        );
        assert_eq!(
            failures(air, &trace),
            rejection(air, k, via),
            "{}: {what}, lane {lane} of permutation {k} ({via:?})",
            S::NAME
        );
    }
}

/// Every derivation of the table and the compression give the native digest
/// on random inputs, with the permutation count of the spec table, and the
/// table's free tail lanes are those of the zero-filled last block.
fn digests_match_native<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(1);
    let trace = air.generate_trace(&calls);
    assert_eq!(trace.height(), air.height(), "{}", S::NAME);
    assert!(trace.height().is_power_of_two());
    assert_eq!(trace.width(), HashAir::<S>::main_width());
    assert!(satisfied(&air, &trace), "{}: honest trace", S::NAME);
    let rate = S::WIDTH - S::DIGEST_LEN;
    let mut perms = 0;
    for (c, (row, call)) in TABLE.iter().zip(&calls).enumerate() {
        let (n, count, tail) = expected::<S>(row);
        let call_shape = air.schedule[c];
        assert_eq!(call_shape, shape::<S>(row), "{} {}", S::NAME, row.name);
        assert_eq!(call.shape(), call_shape);
        assert_eq!(
            call_shape.permutations::<S>(),
            count,
            "{} {}",
            S::NAME,
            row.name
        );
        assert_eq!(air.first_permutation(c), perms, "{} {}", S::NAME, row.name);
        perms += count;
        let free = match call_shape {
            HashCallShape::Sponge { len, .. } => {
                assert_eq!(len, n, "{} {}", S::NAME, row.name);
                count * rate - len
            }
            HashCallShape::Jive => {
                assert_eq!(2 * S::DIGEST_LEN, n, "{} {}", S::NAME, row.name);
                S::WIDTH - 2 * S::DIGEST_LEN
            }
        };
        assert_eq!(free, tail, "{} {}: free tail lanes", S::NAME, row.name);
        assert_eq!(
            air.digest(&trace, c),
            native::<S>(call),
            "{} {}",
            S::NAME,
            row.name
        );
    }
    assert_eq!(air.num_perms(), perms, "{}", S::NAME);
}

/// Every input length from 0 (one permutation) to `2R + 1` (three), with a
/// compression between two sponge calls: the native digests.
fn all_lengths<S: AirSuite>() {
    let rate = S::WIDTH - S::DIGEST_LEN;
    let mut shapes: Vec<HashCallShape> = (0..=2 * rate + 1)
        .map(|len| HashCallShape::Sponge {
            dst: Dst::NoteCmV1,
            len,
        })
        .collect();
    shapes.insert(3, HashCallShape::Jive);
    let (air, calls) = instance::<S>(shapes, 2);
    let trace = air.generate_trace(&calls);
    assert!(satisfied(&air, &trace), "{}", S::NAME);
    for (c, call) in calls.iter().enumerate() {
        assert_eq!(
            air.digest(&trace, c),
            native::<S>(call),
            "{} call {c}",
            S::NAME
        );
    }
    assert_eq!(
        HashCallShape::Sponge {
            dst: Dst::Empty,
            len: 0
        }
        .permutations::<S>(),
        1
    );
}

/// O4 (a): the length lane and every tag lane of the initial capacity of
/// every sponge derivation are fixed.
fn capacity_lanes_fixed<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(3);
    for (c, row) in TABLE.iter().enumerate() {
        if row.dst.is_none() {
            continue;
        }
        let k = air.first_permutation(c);
        for lane in 0..S::DIGEST_LEN {
            assert_lane_fixed(&air, &calls, k, lane, row.name);
        }
    }
}

/// O4 (b): the initial rate is zero, so the first block's rate lanes are the
/// absorbed cells: a rate lane of the first input other than its absorbed
/// cell is rejected (`Via::Input`; `Via::Absorbed` is another input, not a
/// forgery).
fn initial_rate_fixed<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(4);
    for (c, row) in TABLE.iter().enumerate() {
        if row.dst.is_none() {
            continue;
        }
        let k = air.first_permutation(c);
        for lane in S::DIGEST_LEN..S::WIDTH {
            let trace = tampered(&air, &calls, k, lane, Via::Input);
            assert_eq!(
                failures(&air, &trace),
                rejection(&air, k, Via::Input),
                "{} {}: rate lane {lane}",
                S::NAME,
                row.name
            );
        }
    }
}

/// O4 (c): every zero-filled tail lane of the last block of every sponge
/// derivation (the free tail lanes of the spec table, all of them) is fixed.
fn tail_lanes_fixed<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(5);
    let rate = S::WIDTH - S::DIGEST_LEN;
    let mut checked = 0;
    for (c, row) in TABLE.iter().enumerate() {
        if row.dst.is_none() {
            continue;
        }
        let (_, count, tail) = expected::<S>(row);
        let k = air.first_permutation(c) + count - 1;
        for lane in S::WIDTH - tail..S::WIDTH {
            assert_lane_fixed(&air, &calls, k, lane, row.name);
            checked += 1;
        }
        // The data lanes of the last block are the hash input: changing one
        // with its absorbed cell is another input, accepted.
        let data = rate - tail;
        if data > 0 {
            let lane = S::DIGEST_LEN + data - 1;
            let trace = tampered(&air, &calls, k, lane, Via::Absorbed);
            assert!(
                satisfied(&air, &trace),
                "{} {}: data lane {lane} rejected",
                S::NAME,
                row.name
            );
        }
    }
    let total: usize = TABLE[..13].iter().map(|r| expected::<S>(r).2).sum();
    assert_eq!(checked, total, "{}", S::NAME);
}

/// O4 (d): the lanes `2D..W` of a Jive input are zero.
fn jive_zero_lanes_fixed<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(6);
    let c = TABLE.len() - 1;
    assert_eq!(air.schedule[c], HashCallShape::Jive);
    let k = air.first_permutation(c);
    for lane in 2 * S::DIGEST_LEN..S::WIDTH {
        assert_lane_fixed(&air, &calls, k, lane, "compression");
    }
    // A data lane of the input other than its absorbed cell.
    for lane in [0, 2 * S::DIGEST_LEN - 1] {
        let trace = tampered(&air, &calls, k, lane, Via::Input);
        assert_eq!(
            failures(&air, &trace),
            rejection(&air, k, Via::Input),
            "{}: Jive data lane {lane}",
            S::NAME
        );
    }
}

/// O4 (h): in every multi-permutation derivation, the input of permutation
/// `j + 1` is the output of permutation `j` plus the absorbed block: every
/// capacity lane is carried, and a rate lane other than output plus block is
/// rejected.
fn state_carried<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(7);
    let mut multi = 0;
    for (c, row) in TABLE.iter().enumerate() {
        let count = expected::<S>(row).1;
        if count == 1 {
            continue;
        }
        multi += 1;
        let first = air.first_permutation(c);
        for k in first + 1..first + count {
            for lane in 0..S::DIGEST_LEN {
                assert_lane_fixed(&air, &calls, k, lane, row.name);
            }
            for lane in [S::DIGEST_LEN, S::WIDTH - 1] {
                let trace = tampered(&air, &calls, k, lane, Via::Input);
                assert_eq!(
                    failures(&air, &trace),
                    rejection(&air, k, Via::Input),
                    "{} {}: rate lane {lane} of permutation {k}",
                    S::NAME,
                    row.name
                );
            }
        }
    }
    // Spec §2.6 O4 (h): 4 multi-block hashes on Goldilocks, 7 on KoalaBear.
    assert_eq!(
        multi,
        if is_goldilocks::<S>() { 4 } else { 7 },
        "{}",
        S::NAME
    );
}

/// The input and carry constraints hold on every lane of the stored row-0
/// state, which for Poseidon2 is the image `E(x)`, not `x`: lane `lane` of
/// the row-0 state of every permutation of a multi-permutation call and of a
/// compression is increased by one — the input becomes `E⁻¹(E(x) + e_lane)`,
/// which moves several lanes of `x` at once — with the absorbed cells
/// unchanged, and is rejected at the call's first row (first permutation) or
/// at the carry into it (later ones). For RPO the image is `x` itself.
fn row0_state_lanes_fixed<S: AirSuite>() {
    let names = ["lottery ticket", "compression"];
    let shapes = names.iter().map(|n| shape::<S>(derivation(n))).collect();
    let (air, calls) = instance::<S>(shapes, 19);
    let inverse = PermutationAir::<S>::inverse_initial_layer();
    for k in 0..air.num_perms() {
        for lane in 0..S::WIDTH {
            let trace = retrace(&air, &calls, k, |w| match &inverse {
                None => w.input[lane] += S::F::ONE,
                Some(m) => {
                    for (x, row) in w.input.iter_mut().zip(m) {
                        *x += row[lane];
                    }
                }
            });
            assert_eq!(
                failures(&air, &trace),
                rejection(&air, k, Via::Input),
                "{}: row-0 state lane {lane} of permutation {k}",
                S::NAME
            );
        }
    }
}

/// The rows of call `c`'s digest window, ending at its digest row
/// (`HashAir::window_len`: `D`, 5 on kb-rpo).
fn window_rows<S: AirSuite>(air: &HashAir<S>, c: usize) -> std::ops::RangeInclusive<usize> {
    let row = air.digest_row(c);
    row + 1 - HashAir::<S>::window_len()..=row
}

/// The trace of `calls` with the digest cells of call `c` replaced by
/// `digest` on every row of its window.
fn with_digest<S: AirSuite>(
    air: &HashAir<S>,
    calls: &[HashCall<S::F>],
    c: usize,
    digest: &[S::F],
) -> RowMajorMatrix<S::F> {
    let mut trace = air.generate_trace(calls);
    let w = trace.width();
    let col = HashAir::<S>::digest_columns().start;
    for row in window_rows(air, c) {
        trace.values[row * w + col..row * w + col + S::DIGEST_LEN].copy_from_slice(digest);
    }
    trace
}

/// O4 (g), the reads: the digest cells hold `state[D..2D]` of the last output
/// (sponge) or the feed-forward sum of §1.4 (Jive); a digest read from other
/// lanes (on the whole window) is rejected at the digest row, and a digest
/// cell outside every window is zero. Each lane `i < D` is checked on its
/// own, on every digest row (where the window's hold into it fails too) and
/// on rows outside the windows.
fn digest_lanes_fixed<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(8);
    let trace = air.generate_trace(&calls);
    let d = S::DIGEST_LEN;
    for (c, row) in TABLE.iter().enumerate() {
        let k = air.first_permutation(c) + air.schedule[c].permutations::<S>() - 1;
        assert_eq!(air.digest_row(c), output_row::<S>(k), "{}", S::NAME);
        let out = PermutationAir::<S>::outputs(&trace, k);
        let mut wrong: Vec<(&str, Vec<S::F>)> = vec![
            ("state[0..D]", out[..d].to_vec()),
            ("state[D+1..2D+1]", out[d + 1..2 * d + 1].to_vec()),
        ];
        if row.dst.is_none() {
            let x = PermutationAir::<S>::inputs(&trace, k);
            wrong.push(("state[D..2D]", out[d..2 * d].to_vec()));
            wrong.push((
                "no feed-forward",
                (0..d).map(|i| out[i] + out[d + i]).collect(),
            ));
            wrong.push((
                "feed-forward of lanes D+1..",
                (0..d)
                    .map(|i| x[i] + out[i] + x[d + 1 + i] + out[d + 1 + i])
                    .collect(),
            ));
        } else {
            assert_eq!(air.digest(&trace, c).0, out[d..2 * d], "{}", S::NAME);
        }
        for (what, digest) in wrong {
            let bad = with_digest(&air, &calls, c, &digest);
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(air.digest_row(c), Class::Digest)]),
                "{} {}: digest read from {what}",
                S::NAME,
                row.name
            );
        }
    }
    // Each digest lane on its own: changed on every digest row, and set on
    // rows that are not digest rows.
    let w = trace.width();
    let col = HashAir::<S>::digest_columns().start;
    let digest_rows: Vec<usize> = (0..TABLE.len()).map(|c| air.digest_row(c)).collect();
    let windows: BTreeSet<usize> = (0..TABLE.len())
        .flat_map(|c| window_rows(&air, c))
        .collect();
    let other_rows = [
        0,
        1,
        output_row::<S>(air.first_permutation(2)),
        trace.height() - 1,
    ];
    assert!(other_rows.iter().all(|r| !windows.contains(r)));
    for i in 0..d {
        for &row in &digest_rows {
            let mut bad = trace.clone();
            bad.values[row * w + col + i] += S::F::ONE;
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(row - 1, Class::Window), (row, Class::Digest)]),
                "{}: digest lane {i} changed on row {row}",
                S::NAME
            );
        }
        for &row in &other_rows {
            let mut bad = trace.clone();
            bad.values[row * w + col + i] += S::F::ONE;
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(row, Class::Digest)]),
                "{}: digest lane {i} changed on row {row}",
                S::NAME
            );
        }
    }
}

/// Jive: the absorbed `l ‖ r` cells are held from the first row to the output
/// row, where the feed-forward reads them (`Hold`, as on every permutation).
/// Rows `r..` of the permutation holding another `l'`, `r'`, both, or another
/// value in one lane `i < 2D` alone (and the digest recomputed from them, on
/// its window) are rejected at the transition into row `r`, for every `r`.
fn jive_input_held<S: AirSuite>() {
    let (air, calls) = table_instance::<S>(9);
    let c = TABLE.len() - 1;
    let k = air.first_permutation(c);
    let honest = air.generate_trace(&calls);
    let mut rng = SmallRng::seed_from_u64(10);
    let other = random_elems::<S>(&mut rng, 2 * S::DIGEST_LEN);
    let (w, d) = (honest.width(), S::DIGEST_LEN);
    let a = HashAir::<S>::absorbed_columns().start;
    let dig = HashAir::<S>::digest_columns().start;
    let out = PermutationAir::<S>::outputs(&honest, k);
    // The blocks, then each lane on its own (a Hold constraint missing on one
    // lane is caught here).
    let blocks = [("l ‖ r", 0..2 * d), ("l", 0..d), ("r", d..2 * d)]
        .map(|(what, lanes)| (what.to_string(), lanes));
    let single = (0..2 * d).map(|i| (format!("lane {i}"), i..i + 1));
    for (what, lanes) in blocks.into_iter().chain(single) {
        let mut held = air.witness(&calls)[k].absorbed[..2 * d].to_vec();
        held[lanes.clone()].copy_from_slice(&other[lanes]);
        for r in 1..rows_per_permutation::<S>() {
            let mut bad = honest.clone();
            for row in first_row::<S>(k) + r..=output_row::<S>(k) {
                bad.values[row * w + a..row * w + a + 2 * d].copy_from_slice(&held);
            }
            // The digest recomputed from them, on the whole window.
            for row in window_rows(&air, c) {
                for i in 0..d {
                    bad.values[row * w + dig + i] = held[i] + held[d + i] + out[i] + out[d + i];
                }
            }
            assert_ne!(air.digest(&bad, c), air.digest(&honest, c));
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(first_row::<S>(k) + r - 1, Class::Hold)]),
                "{}: Jive input {what} replaced from row {r}",
                S::NAME
            );
        }
    }
}

/// No absorbed or digest cell is free: changing any one of them, on the
/// first, second, last-but-one and output rows of every permutation and on
/// the last row, is rejected.
fn no_free_cell<S: AirSuite>() {
    let shapes = vec![
        shape::<S>(derivation("lottery ticket")),
        HashCallShape::Jive,
        shape::<S>(derivation("note nullifier")),
    ];
    let (air, calls) = instance::<S>(shapes, 11);
    let trace = air.generate_trace(&calls);
    let rpp = rows_per_permutation::<S>();
    let mut rows = BTreeSet::from([trace.height() - 1]);
    for k in 0..air.num_perms() {
        rows.extend([0, 1, rpp - 2, rpp - 1].map(|r| first_row::<S>(k) + r));
    }
    let w = trace.width();
    let cols = HashAir::<S>::absorbed_columns().start..HashAir::<S>::digest_columns().end;
    for &row in &rows {
        for col in cols.clone() {
            let mut bad = trace.clone();
            bad.values[row * w + col] += S::F::ONE;
            assert!(
                !satisfied(&air, &bad),
                "{}: cell (row {row}, column {col}) changed and still accepted",
                S::NAME
            );
        }
    }
}

/// The preprocessed columns follow the schedule (module documentation of
/// `hash.rs`): the mask's selectors (on every row of a permutation, where
/// its absorbed cells are held) give the mask of the data lanes, the
/// initial capacity `[n, tag(dst)]` is on the first row of a sponge call,
/// and the mode selectors; no next-row selector (absorb, window; hold is
/// periodic) is set on the last permutation's output row (which may be the
/// trace's last row, wrapping to row 0), and every preprocessed cell of a
/// padding row is zero.
fn preprocessed_shape<S: AirSuite>() {
    let (air, _) = table_instance::<S>(12);
    let prep = air.preprocessed_trace().expect("preprocessed columns");
    assert_eq!(prep.width(), air.prep_width(), "{}", S::NAME);
    assert_eq!(air.preprocessed_width(), prep.width());
    assert_eq!(prep.height(), air.height());
    let (w, d) = (S::WIDTH, S::DIGEST_LEN);
    let rpp = rows_per_permutation::<S>();
    let rate = w - d;
    let sel = |s: ModeSelector| air.selector_column(s);
    let blocks = air.block_columns();
    let iv = air.iv_columns();
    let one = S::F::ONE;
    for row in 0..prep.height() {
        let v = prep.row_slice(row).expect("row").to_vec();
        let k = row / rpp;
        if k >= air.num_perms() {
            assert!(
                v.iter().all(|x| x.is_zero()),
                "{}: padding row {row}",
                S::NAME
            );
            continue;
        }
        let r = row % rpp;
        let c = call_of(&air, k);
        let j = k - air.first_permutation(c);
        let count = air.schedule[c].permutations::<S>();
        let (first, out) = (r == 0, r == rpp - 1);
        let (mut m, mut capacity) = (vec![S::F::ZERO; w], vec![S::F::ZERO; d]);
        let (sponge, jive) = match air.schedule[c] {
            HashCallShape::Sponge { dst, len } => {
                let data = len.saturating_sub(j * rate).min(rate);
                m[d..d + data].fill(one);
                if first && j == 0 {
                    capacity[0] = S::F::from_usize(len);
                    capacity[1..].copy_from_slice(&dst_tag::<S>(dst));
                }
                (true, false)
            }
            HashCallShape::Jive => {
                m[..2 * d].fill(one);
                (false, true)
            }
        };
        let mask: Vec<S::F> = (0..w)
            .map(|lane| {
                HashAir::<S>::mask_expr(
                    lane,
                    v[HashAir::<S>::jive_column()],
                    &v[blocks.clone()],
                    air.blocks(),
                )
            })
            .collect();
        assert_eq!(mask, m, "{} row {row}: mask", S::NAME);
        assert_eq!(
            v[HashAir::<S>::jive_column()],
            S::F::from_bool(jive),
            "{} row {row}: Jive",
            S::NAME
        );
        assert!(
            v[blocks.clone()].iter().filter(|x| !x.is_zero()).count()
                == usize::from(sponge && m.iter().any(|x| !x.is_zero())),
            "{} row {row}: one block selector",
            S::NAME
        );
        assert_eq!(v[iv.clone()], capacity, "{} row {row}: capacity", S::NAME);
        let last = j + 1 == count;
        let expected = [
            (ModeSelector::First, first && j == 0),
            (ModeSelector::Absorb, sponge && out && !last),
            (ModeSelector::SpongeDigest, sponge && out && last),
            (
                ModeSelector::DigestWindow,
                last && r + HashAir::<S>::window_len() >= rpp && !out,
            ),
        ];
        for (s, set) in expected {
            assert_eq!(
                v[sel(s)],
                S::F::from_bool(set),
                "{} row {row}: {s:?}",
                S::NAME
            );
        }
        if k == air.num_perms() - 1 && out {
            for s in [ModeSelector::Absorb, ModeSelector::DigestWindow] {
                assert!(v[sel(s)].is_zero(), "{}: {s:?}", S::NAME);
            }
        }
    }
    assert_eq!(
        1 + air.blocks().len() + d + 4,
        air.prep_width(),
        "{}: preprocessed width",
        S::NAME
    );
}

/// No round constant or round selector is preprocessed: the hash AIR's
/// preprocessed columns are the Jive and block selectors, the initial
/// capacity and the four mode selectors (schedule data), and its periodic
/// columns are the permutation AIR's (per-permutation data, one period per
/// permutation), then `Hold` and the output-row selector.
fn no_round_constant_in_preprocessed<S: AirSuite>() {
    let (air, _) = table_instance::<S>(22);
    let d = S::DIGEST_LEN;
    assert_eq!(
        air.prep_width(),
        1 + air.blocks().len() + d + 4,
        "{}",
        S::NAME
    );
    assert_eq!(
        air.block_columns(),
        1..1 + air.blocks().len(),
        "{}",
        S::NAME
    );
    assert_eq!(
        air.selector_column(ModeSelector::DigestWindow) + 1,
        air.prep_width()
    );
    assert_eq!(PermutationAir::<S>::prep_width(), 0, "{}", S::NAME);
    let rpp = rows_per_permutation::<S>();
    let mut periodic = PermutationAir::<S>::periodic_table();
    periodic.push((0..rpp).map(|r| S::F::from_bool(r + 1 < rpp)).collect());
    periodic.push((0..rpp).map(|r| S::F::from_bool(r + 1 == rpp)).collect());
    assert_eq!(HashAir::<S>::periodic_table(), periodic, "{}", S::NAME);
    assert_eq!(&*air.periodic_columns(), &periodic[..], "{}", S::NAME);
    assert_eq!(air.num_periodic_columns(), periodic.len(), "{}", S::NAME);
}

/// A schedule whose calls end mid-trace (three permutations, four
/// permutation slots): the padding slot holds the permutation of the zero
/// state, with every mode cell zero, and satisfies every constraint (the
/// periodic round constraints hold on it too); a padding row altered — its
/// state, an S-box cell, an absorbed or a digest cell — is rejected, and
/// only inside the padding permutation.
fn idle_padding_permutations_check<S: AirSuite>() {
    let shapes = vec![
        HashCallShape::Jive,
        shape::<S>(derivation("public key")),
        HashCallShape::Jive,
    ];
    let (air, calls) = instance::<S>(shapes, 23);
    assert_eq!(air.num_perms(), 3);
    let rpp = rows_per_permutation::<S>();
    assert_eq!(air.height(), 4 * rpp, "{}", S::NAME);
    let trace = air.generate_trace(&calls);
    assert!(satisfied(&air, &trace), "{}", S::NAME);
    let padding = 3 * rpp..4 * rpp;
    let w = trace.width();
    let mut zero = vec![S::F::ZERO; S::WIDTH];
    S::permute(&mut zero);
    assert_eq!(PermutationAir::<S>::outputs(&trace, 3), zero, "{}", S::NAME);
    assert_eq!(
        PermutationAir::<S>::inputs(&trace, 3),
        vec![S::F::ZERO; S::WIDTH]
    );
    for row in padding.clone() {
        let cells = &trace.values[row * w..(row + 1) * w];
        assert!(
            cells[HashAir::<S>::absorbed_columns().start..]
                .iter()
                .all(|v| v.is_zero()),
            "{}: padding row {row}: absorbed or digest cell",
            S::NAME
        );
    }
    let a = HashAir::<S>::absorbed_columns().start;
    let h = HashAir::<S>::digest_columns().start;
    let rows = [
        padding.start,
        padding.start + 1,
        padding.start + rpp / 2,
        padding.end - 1,
    ];
    for row in rows {
        for col in [0, S::WIDTH - 1, S::WIDTH, a, a + S::WIDTH - 1, h] {
            let mut bad = trace.clone();
            bad.values[row * w + col] += S::F::ONE;
            let failing: BTreeSet<usize> = failures(&air, &bad).iter().map(|f| f.0).collect();
            assert!(
                !failing.is_empty() && failing.iter().all(|r| padding.contains(r)),
                "{}: padding cell (row {row}, column {col}) changed: failures {failing:?}",
                S::NAME
            );
        }
    }
}

/// Sponge: the absorbed block is held on every row of its permutation, as a
/// Jive input is (a host AIR reads input lane `D + r` on row `r`). A data
/// lane of every permutation of the lottery ticket replaced from row `r` to
/// the output row is rejected at the transition into row `r`, for every
/// `r`; one middle-row cell alone is rejected at both transitions around
/// it.
fn sponge_absorbed_held<S: AirSuite>() {
    let shapes = vec![shape::<S>(derivation("lottery ticket"))];
    let (air, calls) = instance::<S>(shapes, 20);
    let honest = air.generate_trace(&calls);
    assert!(satisfied(&air, &honest), "{}", S::NAME);
    let (w, rpp) = (honest.width(), rows_per_permutation::<S>());
    let a = HashAir::<S>::absorbed_columns().start;
    let lane = S::DIGEST_LEN;
    for k in 0..air.num_perms() {
        // The honest block is on every row of the permutation.
        let block = air.witness(&calls)[k].absorbed.clone();
        for row in first_row::<S>(k)..=output_row::<S>(k) {
            assert_eq!(honest.values[row * w + a..row * w + a + S::WIDTH], block);
        }
        for r in 1..rpp {
            let mut bad = honest.clone();
            for row in first_row::<S>(k) + r..=output_row::<S>(k) {
                bad.values[row * w + a + lane] += S::F::ONE;
            }
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(first_row::<S>(k) + r - 1, Class::Hold)]),
                "{}: permutation {k}: absorbed lane {lane} replaced from row {r}",
                S::NAME
            );
        }
        let middle = first_row::<S>(k) + rpp / 2;
        let mut bad = honest.clone();
        bad.values[middle * w + a + lane] += S::F::ONE;
        assert_eq!(
            failures(&air, &bad),
            BTreeSet::from([(middle - 1, Class::Hold), (middle, Class::Hold)]),
            "{}: permutation {k}: one held cell changed",
            S::NAME
        );
    }
}

/// The digest is held on the `D` rows of the window ending at the digest row
/// (a host AIR reads element `e` on the window's row `e`) and zero outside:
/// one window cell changed (sponge and Jive) is rejected by the window hold
/// around it; the whole window but the digest row changed together, at the
/// last transition into the digest row; a digest cell on the row before the
/// window is non-zero, by the digest constraint.
fn digest_window_held<S: AirSuite>() {
    let names = ["note commitment", "compression"];
    let shapes = names.iter().map(|n| shape::<S>(derivation(n))).collect();
    let (air, calls) = instance::<S>(shapes, 21);
    let honest = air.generate_trace(&calls);
    let (w, d) = (honest.width(), S::DIGEST_LEN);
    let col = HashAir::<S>::digest_columns().start;
    for (c, call) in calls.iter().enumerate() {
        let window = window_rows(&air, c);
        let (start, end) = (*window.start(), *window.end());
        assert_eq!(end, air.digest_row(c));
        for row in window.clone() {
            assert_eq!(
                honest.values[row * w + col..row * w + col + d],
                native::<S>(call).0,
                "{}: window row {row}",
                S::NAME
            );
        }
        for i in 0..d {
            for row in start..end {
                let mut bad = honest.clone();
                bad.values[row * w + col + i] += S::F::ONE;
                let mut expected = BTreeSet::from([(row, Class::Window)]);
                if row > start {
                    expected.insert((row - 1, Class::Window));
                }
                assert_eq!(
                    failures(&air, &bad),
                    expected,
                    "{} {}: digest lane {i} changed on window row {row}",
                    S::NAME,
                    names[c]
                );
            }
            let mut bad = honest.clone();
            for row in start..end {
                bad.values[row * w + col + i] += S::F::ONE;
            }
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(end - 1, Class::Window)]),
                "{} {}: digest lane {i} changed on the window but the digest row",
                S::NAME,
                names[c]
            );
            let mut bad = honest.clone();
            bad.values[(start - 1) * w + col + i] = honest.values[start * w + col + i];
            assert_eq!(
                failures(&air, &bad),
                BTreeSet::from([(start - 1, Class::Digest)]),
                "{} {}: digest lane {i} set on the row before the window",
                S::NAME,
                names[c]
            );
        }
    }
}

/// Plonky3's symbolic evaluation reports degree 3 (RPO: 4, its round checks
/// and, on kb-rpo, the entry of round 0 into First and Absorb).
fn max_degree<S: AirSuite>() {
    let (air, _) = table_instance::<S>(13);
    let degree =
        get_max_constraint_degree::<S::F, _>(&air, AirLayout::from_air(&air), air.height());
    let expected = if S::INITIAL_LAYER.is_none() { 4 } else { 3 };
    assert_eq!(degree, expected, "{}", S::NAME);
}

/// Proves `trace` and verifies the proof; `Err` if the prover panics (its
/// debug constraint check) or the verifier rejects.
macro_rules! prove_verify {
    ($config:expr, $air:expr, $trace:expr) => {{
        let config = $config;
        let air = $air;
        let trace = $trace;
        let degree_bits = trace.height().trailing_zeros() as usize;
        // The verifier key comes from the AIR alone (its preprocessed trace),
        // never from the prover's trace.
        let (prover_data, vk) = setup_preprocessed(&config, air, degree_bits)
            .expect("preprocessing commitment")
            .expect("preprocessed columns");
        catch_unwind(AssertUnwindSafe(|| {
            prove_with_preprocessed(&config, air, trace, &[], Some(&prover_data))
        }))
        .map_err(|_| "prover panicked".to_string())
        .and_then(|proof| proof.map_err(|e| format!("prover: {e:?}")))
        .and_then(|proof| {
            verify_with_preprocessed(&config, air, &proof, &[], Some(&vk))
                .map_err(|e| format!("verifier: {e:?}"))
        })
    }};
}

/// Traces, each with what was changed.
type Named<F> = Vec<(String, RowMajorMatrix<F>)>;

/// The N4 traces of spec §2.6 for one instance, each honest but for one
/// lane: the length lane and a tag lane of the note nullifier; a tail lane of
/// the note nullifier (Goldilocks), the lottery ticket, the PoW ticket
/// (Goldilocks), the entropy contribution and the key nullifier; lane `2D` of
/// a compression (output nonce and Merkle node: the same call shape); one
/// capacity lane of the lottery ticket's second permutation input; the
/// digest of the note nullifier read from `state[0..D]`; a compression
/// whose held input is replaced on its output row.
fn n4_traces<S: AirSuite>() -> (HashAir<S>, Named<S::F>) {
    let names = [
        "note nullifier",
        "lottery ticket",
        "PoW ticket",
        "entropy contribution",
        "key nullifier",
        "compression",
    ];
    let shapes = names.iter().map(|n| shape::<S>(derivation(n))).collect();
    let (air, calls) = instance::<S>(shapes, 14);
    let call = |name: &str| names.iter().position(|n| *n == name).expect("a call");
    let mut traces = Vec::new();
    let mut push = |what: String, trace: RowMajorMatrix<S::F>| {
        assert!(!satisfied(&air, &trace), "{}: {what} accepted", S::NAME);
        traces.push((what, trace));
    };
    let nf = air.first_permutation(call("note nullifier"));
    push(
        "length lane".into(),
        tampered(&air, &calls, nf, 0, Via::Input),
    );
    push(
        "tag lane".into(),
        tampered(&air, &calls, nf, 1, Via::Absorbed),
    );
    for name in &names[..5] {
        let (_, count, tail) = expected::<S>(derivation(name));
        if tail == 0 {
            continue;
        }
        let k = air.first_permutation(call(name)) + count - 1;
        for via in [Via::Input, Via::Absorbed] {
            let trace = tampered(&air, &calls, k, S::WIDTH - 1, via);
            push(format!("{name}: tail lane ({via:?})"), trace);
        }
    }
    let jive = air.first_permutation(call("compression"));
    for via in [Via::Input, Via::Absorbed] {
        let trace = tampered(&air, &calls, jive, 2 * S::DIGEST_LEN, via);
        push(format!("Jive lane 2D ({via:?})"), trace);
    }
    let lead = air.first_permutation(call("lottery ticket"));
    for via in [Via::Input, Via::Absorbed] {
        let trace = tampered(&air, &calls, lead + 1, 1, via);
        push(
            format!("lottery ticket: capacity not carried ({via:?})"),
            trace,
        );
    }
    let honest = air.generate_trace(&calls);
    let out = PermutationAir::<S>::outputs(&honest, nf);
    let wrong = with_digest(&air, &calls, call("note nullifier"), &out[..S::DIGEST_LEN]);
    push("digest read from state[0..D]".into(), wrong);
    let mut held = honest.clone();
    let (w, row) = (held.width(), output_row::<S>(jive));
    held.values[row * w + HashAir::<S>::absorbed_columns().start] += S::F::ONE;
    held.values[row * w + HashAir::<S>::digest_columns().start] += S::F::ONE;
    push("Jive input not held".into(), held);
    (air, traces)
}

/// The tests every suite runs, in a module named after the suite.
macro_rules! suite_tests {
    ($module:ident, $suite:ty, $config:expr) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn digests_match_native() {
                super::digests_match_native::<S>();
            }

            #[test]
            fn all_lengths() {
                super::all_lengths::<S>();
            }

            #[test]
            fn capacity_lanes_fixed() {
                super::capacity_lanes_fixed::<S>();
            }

            #[test]
            fn initial_rate_fixed() {
                super::initial_rate_fixed::<S>();
            }

            #[test]
            fn tail_lanes_fixed() {
                super::tail_lanes_fixed::<S>();
            }

            #[test]
            fn jive_zero_lanes_fixed() {
                super::jive_zero_lanes_fixed::<S>();
            }

            #[test]
            fn state_carried() {
                super::state_carried::<S>();
            }

            #[test]
            fn row0_state_lanes_fixed() {
                super::row0_state_lanes_fixed::<S>();
            }

            #[test]
            fn digest_lanes_fixed() {
                super::digest_lanes_fixed::<S>();
            }

            #[test]
            fn jive_input_held() {
                super::jive_input_held::<S>();
            }

            #[test]
            fn no_free_cell() {
                super::no_free_cell::<S>();
            }

            #[test]
            fn preprocessed_shape() {
                super::preprocessed_shape::<S>();
            }

            #[test]
            fn no_round_constant_in_preprocessed() {
                super::no_round_constant_in_preprocessed::<S>();
            }

            #[test]
            fn idle_padding_permutations_check() {
                super::idle_padding_permutations_check::<S>();
            }

            #[test]
            fn sponge_absorbed_held() {
                super::sponge_absorbed_held::<S>();
            }

            #[test]
            fn digest_window_held() {
                super::digest_window_held::<S>();
            }

            #[test]
            fn max_degree() {
                super::max_degree::<S>();
            }

            /// The instance of every derivation proves and verifies.
            #[test]
            fn prove_verify() {
                let (air, calls) = table_instance::<S>(15);
                let trace = air.generate_trace(&calls);
                prove_verify!($config, &air, trace)
                    .unwrap_or_else(|e| panic!("honest {} proof: {e}", S::NAME));
            }

            /// N4: no accepted proof of any N4 trace (debug: the prover
            /// panics on its constraint check; release: the verifier
            /// rejects).
            #[test]
            fn n4_not_proven() {
                let (air, traces) = n4_traces::<S>();
                for (what, trace) in traces {
                    let result = prove_verify!($config, &air, trace);
                    assert!(result.is_err(), "{}: {what}: proof accepted", S::NAME);
                    #[cfg(not(debug_assertions))]
                    assert!(
                        matches!(&result, Err(e) if e.starts_with("verifier")),
                        "{}: {what}: expected a verifier rejection, got {result:?}",
                        S::NAME
                    );
                }
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, test_config_gl());
suite_tests!(kb_p2, KbP2, test_config_kb());
suite_tests!(gl_rpo, GlRpo, test_config_gl());
suite_tests!(kb_rpo, KbRpo, test_config_kb());

/// kb-p2's 32 rows per permutation fill a power of two exactly: four
/// permutations, the last two a two-permutation call, leave no padding row,
/// so the trace's last row is the output row of a call's last permutation
/// and wraps around to row 0. The honest trace satisfies the constraints and
/// proves.
#[test]
fn wraparound_without_padding() {
    let lead = shape::<KbP2>(derivation("lottery ticket"));
    let shapes = vec![
        HashCallShape::Jive,
        shape::<KbP2>(derivation("key nullifier")),
        lead,
    ];
    let (air, calls) = instance::<KbP2>(shapes, 16);
    assert_eq!(air.num_perms(), 4);
    assert_eq!(air.height(), 4 * rows_per_permutation::<KbP2>());
    let trace = air.generate_trace(&calls);
    assert_eq!(air.digest_row(2), trace.height() - 1);
    assert!(satisfied(&air, &trace));
    for (c, call) in calls.iter().enumerate() {
        assert_eq!(air.digest(&trace, c), native::<KbP2>(call));
    }
    prove_verify!(test_config_kb(), &air, trace).expect("honest proof");
}

#[test]
#[should_panic(expected = "the shape of call 1")]
fn calls_must_match_the_schedule() {
    let shapes = vec![
        HashCallShape::Jive,
        HashCallShape::Sponge {
            dst: Dst::Kdf,
            len: 3,
        },
    ];
    let (air, mut calls) = instance::<GlP2>(shapes, 17);
    calls[1] = HashCall::Sponge {
        dst: Dst::NfKdfV1,
        input: vec![<GlP2 as Suite>::F::ONE; 3],
    };
    let _ = air.generate_trace(&calls);
}

#[test]
#[should_panic(expected = "at least one call")]
fn empty_schedule_rejected() {
    let _ = HashAir::<GlP2>::new(Vec::new());
}

/// The witness of an honest instance is the native sponge's: the absorbed
/// cells are the zero-filled blocks, each input the previous output plus the
/// block (the first: `[n, tag] ‖ 0` plus it).
#[test]
fn witness_is_the_native_sponge() {
    type S = GlP2;
    let (air, calls) = table_instance::<S>(18);
    let witness: Vec<PermutationWitness<<S as Suite>::F>> = air.witness(&calls);
    let c = TABLE
        .iter()
        .position(|r| r.name == "nonce seed")
        .expect("row");
    let HashCall::Sponge { dst, input } = &calls[c] else {
        panic!("a sponge call");
    };
    let (d, rate) = (S::DIGEST_LEN, S::WIDTH - S::DIGEST_LEN);
    let mut state = vec![<S as Suite>::F::ZERO; S::WIDTH];
    state[0] = <S as Suite>::F::from_usize(input.len());
    state[1..d].copy_from_slice(&dst_tag::<S>(*dst));
    for (j, block) in input.chunks(rate).enumerate() {
        let k = air.first_permutation(c) + j;
        let mut absorbed = vec![<S as Suite>::F::ZERO; S::WIDTH];
        absorbed[d..d + block.len()].copy_from_slice(block);
        assert_eq!(witness[k].absorbed, absorbed);
        for (s, a) in state.iter_mut().zip(&absorbed) {
            *s += *a;
        }
        assert_eq!(witness[k].input, state);
        S::permute(&mut state);
    }
}

/// A host AIR that embeds a [`HashAir`] through its public hook
/// (`HashAir::eval_rows`, `HashAir::preprocessed_rows`,
/// `HashAir::periodic_columns`) at a column offset: `HOST` host main,
/// preprocessed and periodic columns before the hash AIR's, which the host
/// leaves unconstrained (filled with arbitrary values), and no constraint of
/// its own.
struct Embedded<S: AirSuite> {
    hash: HashAir<S>,
}

/// The host's own main and preprocessed columns, before the hash AIR's.
const HOST: usize = 2;

impl<S: AirSuite> BaseAir<S::F> for Embedded<S> {
    fn width(&self) -> usize {
        HOST + HashAir::<S>::main_width()
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        let (inner, height) = (self.hash.prep_width(), self.hash.height());
        let mut rows = self.hash.preprocessed_rows();
        rows.resize(height * inner, S::F::ZERO);
        let mut values = Vec::with_capacity(height * (HOST + inner));
        for (r, row) in rows.chunks_exact(inner).enumerate() {
            values.extend((0..HOST).map(|c| S::F::from_usize(7 * r + c + 3)));
            values.extend_from_slice(row);
        }
        Some(RowMajorMatrix::new(values, HOST + inner))
    }

    fn preprocessed_width(&self) -> usize {
        HOST + self.hash.prep_width()
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    /// The hash AIR's periodic columns, after `HOST` periodic columns of the
    /// host's own (arbitrary, unread).
    fn num_periodic_columns(&self) -> usize {
        HOST + self.hash.num_periodic_columns()
    }

    fn periodic_columns(&self) -> std::borrow::Cow<'_, [Vec<S::F>]> {
        let rpp = rows_per_permutation::<S>();
        let host = (0..HOST).map(|c| (0..rpp).map(|r| S::F::from_usize(3 * r + c)).collect());
        host.chain(self.hash.periodic_columns().iter().cloned())
            .collect::<Vec<_>>()
            .into()
    }
}

impl<S: AirSuite, AB: p3_air::AirBuilder<F = S::F>> p3_air::Air<AB> for Embedded<S> {
    fn eval(&self, builder: &mut AB) {
        use p3_air::WindowAccess;
        let main = builder.main();
        let prep = builder.preprocessed().clone();
        let periodic = builder.periodic_values().to_vec();
        let (local, next, prep) = (
            main.current_slice(),
            main.next_slice(),
            prep.current_slice(),
        );
        HashAir::<S>::eval_rows(
            builder,
            &local[HOST..],
            &next[HOST..],
            &prep[HOST..],
            &periodic[HOST..],
            self.hash.blocks(),
        );
    }
}

/// `trace` (a hash AIR trace) behind `HOST` host columns of arbitrary values.
fn embed<S: AirSuite>(trace: &RowMajorMatrix<S::F>) -> RowMajorMatrix<S::F> {
    let width = HOST + trace.width();
    let mut values = Vec::with_capacity(trace.height() * width);
    for (r, row) in trace.values.chunks_exact(trace.width()).enumerate() {
        values.extend((0..HOST).map(|c| S::F::from_usize(5 * r + c + 1)));
        values.extend_from_slice(row);
    }
    RowMajorMatrix::new(values, width)
}

/// The `(row, constraint)` of every failing constraint.
fn verdict<A, F: Field>(air: &A, trace: &RowMajorMatrix<F>) -> BTreeSet<(usize, usize)>
where
    A: for<'a> p3_air::Air<p3_air::DebugConstraintBuilder<'a, F>>,
{
    check_all_constraints(air, trace, &[], None)
        .failures
        .iter()
        .map(|f| (f.row, f.constraint))
        .collect()
}

/// The hash AIR embedded in a host through its public hook gives the hash
/// AIR's own verdict, constraint by constraint: none on the honest trace,
/// the same failures on every N4 trace.
fn embedding_same_verdicts<S: AirSuite>() {
    let (air, traces) = n4_traces::<S>();
    let calls = instance::<S>(air.schedule.clone(), 14).1;
    let host = Embedded {
        hash: HashAir::<S>::new(air.schedule.clone()),
    };
    let honest = air.generate_trace(&calls);
    assert!(verdict(&air, &honest).is_empty(), "{}: honest", S::NAME);
    assert!(
        verdict(&host, &embed::<S>(&honest)).is_empty(),
        "{}: embedded honest",
        S::NAME
    );
    for (what, trace) in traces {
        let own = verdict(&air, &trace);
        assert!(!own.is_empty(), "{}: {what}", S::NAME);
        assert_eq!(
            verdict(&host, &embed::<S>(&trace)),
            own,
            "{}: embedded {what}",
            S::NAME
        );
    }
}

#[test]
fn embedding_same_verdicts_all_suites() {
    embedding_same_verdicts::<GlP2>();
    embedding_same_verdicts::<GlRpo>();
    embedding_same_verdicts::<KbP2>();
    embedding_same_verdicts::<KbRpo>();
}
