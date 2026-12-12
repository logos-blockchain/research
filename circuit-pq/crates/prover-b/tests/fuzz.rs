//! A fuzzer over prover B's proof bytes (FRI, spec §12.4, §12.7): every
//! mutant of an honest proof is rejected, and the verifier never panics.
//!
//! For ZKTransfer, PoL and PoQ on each suite (PoQ in its core role only:
//! its three roles are one circuit, so one role covers its proof's
//! layout), an honest proof
//! is cut into its fields in the order of the encoding (the caps, the
//! proof-of-work witnesses, the values at `ζ` and `ζ·g`, FRI's caps,
//! witnesses, final polynomial and layer openings, the input trees'
//! multi-openings), and verified after:
//!
//! - **single-bit flips**: per field, 20 000 distinct flipped bits (every
//!   bit of a field of fewer bits);
//! - **structural mutations**: truncation (at every field boundary and at
//!   random lengths), appended bytes, a LEB128 length duplicated or changed
//!   by one, two multi-openings swapped (and two leaves of one), and an
//!   element set to `p` or to the largest integer of its width (each
//!   fixed-width element of the fixed fields, a sample of the openings').
//!
//! Every mutant must be rejected (`Err`) without a panic; the counts are
//! printed. Release builds, ignored by default:
//! `cargo test --release -p pq-prover-b --test fuzz -- --ignored --nocapture`.

mod common;

use std::collections::BTreeSet;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use common::{Instance, entropy, fri, params, statements};
use p3_field::{PrimeField64, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_prover_b::encode::{Writer, elem_bytes};
use pq_prover_b::field::{BExt, Gl3, Kb5};
use pq_prover_b::merkle::MultiOpening;
use pq_prover_b::stark::Prepared;
use pq_prover_b::{Batching, Fri};
use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use rayon::prelude::*;

/// Distinct single-bit flips per (field, statement).
const FLIPS: usize = 20_000;
/// Random truncation lengths per statement.
const TRUNCATIONS: usize = 2_000;
/// Elements set to `p` (and to the width's maximum) per opening field.
const OPENING_ELEMS: usize = 500;

/// A proof field: its name and byte ranges.
struct Field {
    name: String,
    ranges: Vec<Range<usize>>,
}

impl Field {
    fn bytes(&self) -> usize {
        self.ranges.iter().map(|r| r.len()).sum()
    }

    /// The byte of index `i` of the field's concatenated ranges.
    fn byte(&self, mut i: usize) -> usize {
        for r in &self.ranges {
            if i < r.len() {
                return r.start + i;
            }
            i -= r.len();
        }
        unreachable!("a byte of the field")
    }
}

/// A multi-opening's encoding: the whole, its two LEB128 counts and its
/// leaves.
struct OpeningLayout {
    whole: Range<usize>,
    lengths: [Range<usize>; 2],
    leaves: Vec<Range<usize>>,
}

/// The layout of a proof (spec §12.4): its fields, in order, and its
/// multi-openings.
struct Layout {
    fields: Vec<Field>,
    openings: Vec<OpeningLayout>,
    /// Every fixed-width element outside the multi-openings.
    elems: Vec<usize>,
}

/// Adds `range` to the field `name`, the field created if new.
fn add(fields: &mut Vec<Field>, name: &str, range: Range<usize>) {
    if !fields.iter().any(|f| f.name == name) {
        fields.push(Field {
            name: name.to_owned(),
            ranges: Vec::new(),
        });
    }
    let field = fields
        .iter_mut()
        .find(|f| f.name == name)
        .expect("the field");
    field.ranges.push(range);
}

fn leb_len(mut n: usize) -> usize {
    let mut bytes = 1;
    while n >= 0x80 {
        n >>= 7;
        bytes += 1;
    }
    bytes
}

/// Cuts `proof` into its fields.
fn layout<S: AirSuite, EF: BExt<S::F>>(prepared: &Prepared<S, EF, Fri>, proof: &[u8]) -> Layout
where
    S::F: TwoAdicField + Ord,
{
    let parts = prepared.parts(proof).expect("an honest proof decodes");
    let eb = elem_bytes::<S::F>();
    let db = S::DIGEST_LEN * eb;
    let k = EF::DIMENSION;
    let mut at = 0;
    let mut fields: Vec<Field> = Vec::new();
    let mut openings = Vec::new();
    let mut elems = Vec::new();
    let mut take = |fields: &mut Vec<Field>, name: &str, len: usize, elems: &mut Vec<usize>| {
        elems.extend((at..at + len).step_by(eb));
        add(fields, name, at..at + len);
        at += len;
    };
    let has_aux = parts.caps.len() == 3;
    take(
        &mut fields,
        "round-1 cap",
        parts.caps[0].len() * db,
        &mut elems,
    );
    take(&mut fields, "lookup pow", eb, &mut elems);
    if has_aux {
        take(
            &mut fields,
            "LogUp cap",
            parts.caps[1].len() * db,
            &mut elems,
        );
    }
    let q = parts.caps.last().expect("a quotient cap");
    take(&mut fields, "quotient cap", q.len() * db, &mut elems);
    take(&mut fields, "ood pow", eb, &mut elems);
    take(
        &mut fields,
        "values",
        parts.zeta_values.len() * k * eb,
        &mut elems,
    );
    take(&mut fields, "batch pow", eb, &mut elems);
    let fri = &parts.iopp;
    for round in &fri.rounds {
        if let Some(cap) = &round.cap {
            take(&mut fields, "FRI caps", cap.len() * db, &mut elems);
        }
        take(&mut fields, "FRI commit pows", eb, &mut elems);
    }
    take(
        &mut fields,
        "FRI final polynomial",
        fri.final_coeffs.len() * k * eb,
        &mut elems,
    );
    take(&mut fields, "FRI query pow", eb, &mut elems);

    let mut opening = |fields: &mut Vec<Field>, name: String, o: &MultiOpening<S>| {
        let start = at;
        let l1 = leb_len(o.rows.len());
        let mut leaves = Vec::new();
        let mut pos = start + l1;
        for (i, row) in o.rows.iter().enumerate() {
            let len = (row.len() + o.salts.get(i).map_or(0, Vec::len)) * eb;
            leaves.push(pos..pos + len);
            pos += len;
        }
        let l2 = leb_len(o.siblings.len());
        let end = pos + l2 + o.siblings.len() * db;
        let mut w = Writer::<S>::new();
        w.opening(o);
        assert_eq!(w.finish().len(), end - start, "{name}: encoded length");
        let field = if name.starts_with("FRI") {
            "FRI openings".to_owned()
        } else {
            name.clone()
        };
        add(fields, &field, start..end);
        openings.push(OpeningLayout {
            whole: start..end,
            lengths: [start..start + l1, pos..pos + l2],
            leaves,
        });
        at = end;
    };
    for (i, o) in fri.openings.iter().enumerate() {
        opening(&mut fields, format!("FRI layer {i} opening"), o);
    }
    if let Some(o) = &parts.prep {
        opening(&mut fields, "preprocessed opening".to_owned(), o);
    }
    opening(&mut fields, "round-1 opening".to_owned(), &parts.round1);
    if let Some(o) = &parts.aux {
        opening(&mut fields, "LogUp opening".to_owned(), o);
    }
    opening(&mut fields, "quotient opening".to_owned(), &parts.quotient);
    assert_eq!(at, proof.len(), "the layout covers the proof");
    Layout {
        fields,
        openings,
        elems,
    }
}

/// Mutant counts.
#[derive(Default)]
struct Counts {
    mutants: AtomicUsize,
    accepted: AtomicUsize,
    panicked: AtomicUsize,
}

impl Counts {
    /// Verifies each mutant `mutate(i)` for `i` in `0..n`, in parallel.
    fn run(
        &self,
        n: usize,
        mutate: impl Fn(usize) -> Vec<u8> + Sync,
        verify: impl Fn(&[u8]) -> bool + Sync,
    ) {
        (0..n).into_par_iter().for_each(|i| {
            let mutant = mutate(i);
            self.mutants.fetch_add(1, Ordering::Relaxed);
            match catch_unwind(AssertUnwindSafe(|| verify(&mutant))) {
                Ok(true) => {
                    self.accepted.fetch_add(1, Ordering::Relaxed);
                }
                Ok(false) => {}
                Err(_) => {
                    self.panicked.fetch_add(1, Ordering::Relaxed);
                }
            }
        });
    }

    fn get(&self) -> (usize, usize, usize) {
        (
            self.mutants.load(Ordering::Relaxed),
            self.accepted.load(Ordering::Relaxed),
            self.panicked.load(Ordering::Relaxed),
        )
    }
}

/// `n` distinct values of `0..max` (all of them if `max ≤ n`), sorted.
fn sample(rng: &mut StdRng, max: usize, n: usize) -> Vec<usize> {
    if max <= n {
        return (0..max).collect();
    }
    let mut set = BTreeSet::new();
    while set.len() < n {
        set.insert(rng.random_range(0..max));
    }
    set.into_iter().collect()
}

/// The fuzz totals of one suite: `(mutants, accepted, panicked)`.
fn fuzz<S: AirSuite, EF: BExt<S::F>>() -> (usize, usize, usize)
where
    S::F: TwoAdicField + Ord + PrimeField64,
{
    let mut b = params::<S>(Batching::Independent, 16);
    b.pow.commit = 1;
    let p = fri(1, 3, false);
    let eb = elem_bytes::<S::F>();
    let mut rng = StdRng::seed_from_u64(0x00f0_220f);
    let mut totals = (0, 0, 0);
    let insts: Vec<Instance<S>> = statements::<S>().into_iter().take(3).collect();
    for inst in insts {
        let t = Instant::now();
        let prepared = Prepared::<S, EF, Fri>::new(inst.id, (inst.circuit)(), b.clone(), p)
            .expect("configuration");
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove_with_entropy(&inst.publics, &inst.witness, &bytes, entropy(1))
            .expect("prove");
        let verify = |m: &[u8]| prepared.verify(&inst.publics, &bytes, m).is_ok();
        assert!(verify(&proof), "the honest proof");
        let lay = layout(&prepared, &proof);
        let mut rows: Vec<(String, (usize, usize, usize))> = Vec::new();

        // Single-bit flips, per field.
        for f in &lay.fields {
            let bits = sample(&mut rng, f.bytes() * 8, FLIPS);
            let c = Counts::default();
            c.run(
                bits.len(),
                |i| {
                    let mut m = proof.clone();
                    m[f.byte(bits[i] / 8)] ^= 1 << (bits[i] % 8);
                    m
                },
                verify,
            );
            rows.push((format!("flip {}", f.name), c.get()));
        }

        // Truncation: at every field boundary, and at random lengths.
        let mut cuts: BTreeSet<usize> = lay
            .fields
            .iter()
            .flat_map(|f| f.ranges.iter().flat_map(|r| [r.start, r.end]))
            .chain(
                lay.openings
                    .iter()
                    .flat_map(|o| o.leaves.iter().map(|r| r.start)),
            )
            .filter(|&c| c < proof.len())
            .collect();
        cuts.extend(sample(&mut rng, proof.len(), TRUNCATIONS));
        let cuts: Vec<usize> = cuts.into_iter().collect();
        let c = Counts::default();
        c.run(cuts.len(), |i| proof[..cuts[i]].to_vec(), verify);
        rows.push(("truncate".to_owned(), c.get()));

        // Appended bytes.
        let tails: Vec<Vec<u8>> = vec![
            vec![0],
            vec![1],
            vec![0xff],
            vec![0; eb],
            (0..64).map(|i| i as u8).collect(),
            proof.clone(),
        ];
        let c = Counts::default();
        c.run(
            tails.len(),
            |i| [proof.as_slice(), &tails[i]].concat(),
            verify,
        );
        rows.push(("append".to_owned(), c.get()));

        // A LEB128 length duplicated, or changed by one.
        let lengths: Vec<Range<usize>> = lay
            .openings
            .iter()
            .flat_map(|o| o.lengths.iter().cloned())
            .collect();
        let c = Counts::default();
        c.run(
            lengths.len() * 3,
            |i| {
                let r = lengths[i / 3].clone();
                let mut m = proof.clone();
                match i % 3 {
                    0 => {
                        let dup = proof[r.clone()].to_vec();
                        m.splice(r.end..r.end, dup);
                    }
                    1 => m[r.start] = m[r.start].wrapping_add(1),
                    _ => m[r.start] = m[r.start].wrapping_sub(1),
                }
                m
            },
            verify,
        );
        rows.push(("length duplicated or ±1".to_owned(), c.get()));

        // Two multi-openings swapped; two leaves of one swapped.
        let mut swaps: Vec<(Range<usize>, Range<usize>)> = Vec::new();
        for i in 0..lay.openings.len() {
            for j in i + 1..lay.openings.len() {
                swaps.push((lay.openings[i].whole.clone(), lay.openings[j].whole.clone()));
            }
            let leaves = &lay.openings[i].leaves;
            if leaves.len() >= 2 {
                swaps.push((leaves[0].clone(), leaves[leaves.len() - 1].clone()));
                swaps.push((leaves[0].clone(), leaves[1].clone()));
            }
        }
        let c = Counts::default();
        c.run(
            swaps.len(),
            |i| {
                let (a, b) = &swaps[i];
                [
                    &proof[..a.start],
                    &proof[b.clone()],
                    &proof[a.end..b.start],
                    &proof[a.clone()],
                    &proof[b.end..],
                ]
                .concat()
            },
            verify,
        );
        rows.push((format!("swap ({} openings)", lay.openings.len()), c.get()));

        // An element set to p, or to its width's maximum: every element of
        // the fixed fields, a sample of each opening's.
        let mut positions = lay.elems.clone();
        for o in &lay.openings {
            let inner: Vec<usize> = o
                .leaves
                .iter()
                .flat_map(|r| r.clone().step_by(eb))
                .chain((o.lengths[1].end..o.whole.end).step_by(eb))
                .collect();
            for i in sample(&mut rng, inner.len(), OPENING_ELEMS) {
                positions.push(inner[i]);
            }
        }
        let p_bytes = S::F::ORDER_U64.to_le_bytes();
        let c = Counts::default();
        c.run(
            positions.len() * 2,
            |i| {
                let at = positions[i / 2];
                let mut m = proof.clone();
                if i % 2 == 0 {
                    m[at..at + eb].copy_from_slice(&p_bytes[..eb]);
                } else {
                    m[at..at + eb].fill(0xff);
                }
                m
            },
            verify,
        );
        rows.push(("element = p or max".to_owned(), c.get()));

        let mut sum = (0, 0, 0);
        for (name, (n, a, pn)) in &rows {
            println!(
                "{} {}: {name}: {n} mutants, {a} accepted, {pn} panics",
                S::NAME,
                inst.name
            );
            sum = (sum.0 + n, sum.1 + a, sum.2 + pn);
        }
        println!(
            "{} {} ({} bytes): {} mutants, {} accepted, {} panics, {:.1} s",
            S::NAME,
            inst.name,
            proof.len(),
            sum.0,
            sum.1,
            sum.2,
            t.elapsed().as_secs_f64()
        );
        totals = (totals.0 + sum.0, totals.1 + sum.1, totals.2 + sum.2);
    }
    println!(
        "{}: {} mutants, {} accepted, {} panics",
        S::NAME,
        totals.0,
        totals.1,
        totals.2
    );
    totals
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty) => {
        mod $module {
            use super::*;

            #[test]
            #[ignore = "the proof fuzzer: release builds, run on demand"]
            fn every_mutant_rejected_without_panic() {
                let (_, accepted, panicked) = fuzz::<$s, $ef>();
                assert_eq!((accepted, panicked), (0, 0), "{}", stringify!($s));
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3);
suite!(gl_rpo, GlRpo, Gl3);
suite!(kb_p2, KbP2, Kb5);
suite!(kb_rpo, KbRpo, Kb5);
