//! Tests of the Merkle trees (spec §3): path convention, sparse tree of depth
//! 40, and the nullifier indexed Merkle tree. Every behavioural test runs for
//! all four suites.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, Imt, ImtError, KbP2, KbRpo, MerklePath, SparseTree, Suite, digest_lt,
    imt_leaf, path_root,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

const DEPTH: usize = 40;

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x5eed)
}

fn random_digest<S: Suite>(rng: &mut SmallRng) -> Digest<S::F> {
    Digest::new::<S>(
        (0..S::DIGEST_LEN)
            .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
            .collect(),
    )
}

fn zero<S: Suite>() -> Digest<S::F> {
    Digest::new::<S>(vec![S::F::ZERO; S::DIGEST_LEN])
}

/// `[x, 0, …, 0]`.
fn small<S: Suite>(x: u64) -> Digest<S::F> {
    let mut d = vec![S::F::ZERO; S::DIGEST_LEN];
    d[0] = S::F::from_u64(x);
    Digest::new::<S>(d)
}

// ---------------------------------------------------------------- paths

/// Depth 2, all four leaves set: the path convention written out by hand.
fn path_convention_by_hand<S: Suite>() {
    let mut rng = rng();
    let l: Vec<_> = (0..4).map(|_| random_digest::<S>(&mut rng)).collect();
    let mut t = SparseTree::<S>::new(2);
    for (i, leaf) in l.iter().enumerate() {
        t.set(i as u64, leaf.clone());
    }
    let n01 = S::compress(&l[0], &l[1]);
    let n23 = S::compress(&l[2], &l[3]);
    assert_eq!(t.root(), S::compress(&n01, &n23));

    // Index 2 = 0b10: sibling l3 on the right at level 0 (bit 0), sibling n01
    // on the left at level 1 (bit 1).
    let p = t.path(2);
    assert_eq!(p.nodes, vec![l[3].clone(), n01.clone()]);
    assert_eq!(p.selectors, vec![false, true]);
    assert_eq!(path_root::<S>(&l[2], &p), t.root());

    // Index 1 = 0b01.
    let p = t.path(1);
    assert_eq!(p.nodes, vec![l[0].clone(), n23]);
    assert_eq!(p.selectors, vec![true, false]);
    assert_eq!(path_root::<S>(&l[1], &p), t.root());
}

fn depth_40_paths_verify<S: Suite>() {
    let mut rng = rng();
    let mut t = SparseTree::<S>::new(DEPTH);
    let indices = [0u64, 1, 1 << 39, (1 << 40) - 1, 12_345, 1 << 20];
    let leaves: Vec<_> = indices
        .iter()
        .map(|&i| {
            let leaf = random_digest::<S>(&mut rng);
            t.set(i, leaf.clone());
            (i, leaf)
        })
        .collect();
    let root = t.root();
    assert_ne!(root, SparseTree::<S>::new(DEPTH).root());
    for (i, leaf) in &leaves {
        let p = t.path(*i);
        assert_eq!(p.nodes.len(), DEPTH);
        assert_eq!(p.selectors.len(), DEPTH);
        let bits: Vec<bool> = (0..DEPTH).map(|b| (i >> b) & 1 == 1).collect();
        assert_eq!(p.selectors, bits, "selectors are the index bits, index {i}");
        assert_eq!(path_root::<S>(leaf, &p), root, "index {i}");
    }
    // An unset leaf is the zero digest and has a valid path too.
    assert_eq!(path_root::<S>(&zero::<S>(), &t.path(2)), root);
    // A wrong leaf does not verify.
    assert_ne!(path_root::<S>(&zero::<S>(), &t.path(1)), root);
}

fn flipping_a_selector_changes_the_root<S: Suite>() {
    let mut rng = rng();
    let mut t = SparseTree::<S>::new(DEPTH);
    let i = (1u64 << 39) + 5;
    let leaf = random_digest::<S>(&mut rng);
    t.set(i, leaf.clone());
    t.set(3, random_digest::<S>(&mut rng));
    let p = t.path(i);
    for level in 0..DEPTH {
        let mut q = p.clone();
        q.selectors[level] = !q.selectors[level];
        assert_ne!(path_root::<S>(&leaf, &q), t.root(), "level {level}");
    }
}

fn empty_tree_root_is_folded_zero<S: Suite>() {
    let mut z = zero::<S>();
    for _ in 0..DEPTH {
        z = S::compress(&z, &z);
    }
    let t = SparseTree::<S>::new(DEPTH);
    assert_eq!(t.root(), z);
    assert_eq!(path_root::<S>(&zero::<S>(), &t.path((1 << 40) - 1)), z);
}

fn set_overwrites<S: Suite>() {
    let mut rng = rng();
    let (a, b) = (random_digest::<S>(&mut rng), random_digest::<S>(&mut rng));
    let mut t = SparseTree::<S>::new(DEPTH);
    t.set(7, a);
    t.set(7, b.clone());
    let mut u = SparseTree::<S>::new(DEPTH);
    u.set(7, b);
    assert_eq!(t.root(), u.root());
    assert_eq!(t.path(7), u.path(7));
    // Setting a leaf back to the zero digest gives the empty tree.
    t.set(7, zero::<S>());
    assert_eq!(t.root(), SparseTree::<S>::new(DEPTH).root());
}

// ---------------------------------------------------------------- IMT

fn imt_leaf_is_tagged_hash<S: Suite>() {
    let mut rng = rng();
    let (nf, next) = (random_digest::<S>(&mut rng), random_digest::<S>(&mut rng));
    let input: Vec<_> = nf.0.iter().chain(&next.0).copied().collect();
    assert_eq!(
        imt_leaf::<S>(&nf, &next),
        S::hash(Dst::NullifierImtLeafV1, &input)
    );
}

fn empty_imt_holds_only_the_sentinel<S: Suite>() {
    let imt = Imt::<S>::new(DEPTH);
    let mut t = SparseTree::<S>::new(DEPTH);
    t.set(0, imt_leaf::<S>(&zero::<S>(), &zero::<S>()));
    assert_eq!(imt.root(), t.root());
    // Any non-zero nullifier has the sentinel as low leaf, next = none.
    let nf = random_digest::<S>(&mut rng());
    assert_eq!(imt.low_leaf(&nf), Ok((0, zero::<S>(), zero::<S>())));
}

/// Insertion order, the low leaf's `next` update and the appended leaf, as in
/// Mantle: the root equals a sparse tree built from the expected leaves.
fn insert_updates_low_leaf_and_appends<S: Suite>() {
    let (n5, n2, n9, n7) = (small::<S>(5), small::<S>(2), small::<S>(9), small::<S>(7));
    let z = zero::<S>();
    let mut imt = Imt::<S>::new(DEPTH);
    for nf in [&n5, &n2, &n9, &n7] {
        imt.insert(nf.clone()).unwrap();
    }
    // Leaves in insertion order: sentinel → 2 → 5 → 7 → 9 → none.
    let expected = [(&z, &n2), (&n5, &n7), (&n2, &n5), (&n9, &z), (&n7, &n9)];
    let mut t = SparseTree::<S>::new(DEPTH);
    for (i, (nf, next)) in expected.into_iter().enumerate() {
        t.set(i as u64, imt_leaf::<S>(nf, next));
    }
    assert_eq!(imt.root(), t.root());

    assert_eq!(
        imt.low_leaf(&small::<S>(6)),
        Ok((1, n5.clone(), n7.clone()))
    );
    assert_eq!(imt.low_leaf(&small::<S>(1)), Ok((0, z.clone(), n2.clone())));
    assert_eq!(
        imt.low_leaf(&small::<S>(10)),
        Ok((3, n9.clone(), z.clone()))
    );
    // The order uses every element: [5, 1, 0, …] lies between 5 and 7.
    let mut d = n5.clone();
    d.0[1] = S::F::ONE;
    assert_eq!(imt.low_leaf(&d), Ok((1, n5, n7)));
}

/// `len` counts the sentinel; `leaf(i)` is `(nf, next)` of used leaf `i`.
fn imt_len_and_leaf<S: Suite>() {
    let z = zero::<S>();
    let mut imt = Imt::<S>::new(DEPTH);
    assert_eq!(imt.len(), 1);
    assert_eq!(imt.leaf(0), Some((z.clone(), z.clone())));
    assert_eq!(imt.leaf(1), None);
    let (n5, n2, n9) = (small::<S>(5), small::<S>(2), small::<S>(9));
    for nf in [&n5, &n2, &n9] {
        imt.insert(nf.clone()).unwrap();
    }
    assert_eq!(imt.len(), 4);
    let expected = [(&z, &n2), (&n5, &n9), (&n2, &n5), (&n9, &z)];
    for (i, (nf, next)) in expected.into_iter().enumerate() {
        assert_eq!(imt.leaf(i as u64), Some((nf.clone(), next.clone())));
        assert_eq!(
            path_root::<S>(&imt_leaf::<S>(nf, next), &imt.path(i as u64)),
            imt.root()
        );
    }
    assert_eq!(imt.leaf(4), None);
}

fn random_imt<S: Suite>(rng: &mut SmallRng, n: usize) -> (Imt<S>, Vec<Digest<S::F>>) {
    let mut imt = Imt::<S>::new(DEPTH);
    let nfs: Vec<_> = (0..n).map(|_| random_digest::<S>(rng)).collect();
    for nf in &nfs {
        imt.insert(nf.clone()).unwrap();
    }
    (imt, nfs)
}

fn low_leaf_of_fresh_nullifier<S: Suite>() {
    let mut rng = rng();
    let (imt, _) = random_imt::<S>(&mut rng, 50);
    let root = imt.root();
    for _ in 0..50 {
        let nf = random_digest::<S>(&mut rng);
        let (i, low, next) = imt.low_leaf(&nf).unwrap();
        assert!(digest_lt(&low, &nf));
        assert!(next == zero::<S>() || digest_lt(&nf, &next));
        assert_eq!(
            path_root::<S>(&imt_leaf::<S>(&low, &next), &imt.path(i)),
            root
        );
    }
}

fn inserting_twice_is_already_present<S: Suite>() {
    let mut rng = rng();
    let (mut imt, nfs) = random_imt::<S>(&mut rng, 10);
    let root = imt.root();
    for nf in &nfs {
        assert_eq!(imt.low_leaf(nf), Err(ImtError::AlreadyPresent));
        assert_eq!(imt.insert(nf.clone()), Err(ImtError::AlreadyPresent));
    }
    // The sentinel's zero is present from the start.
    assert_eq!(imt.insert(zero::<S>()), Err(ImtError::AlreadyPresent));
    assert_eq!(imt.root(), root, "a failed insert changes nothing");
}

fn greatest_nullifier_has_no_next<S: Suite>() {
    let mut rng = rng();
    let (imt, nfs) = random_imt::<S>(&mut rng, 20);
    let max = nfs
        .iter()
        .fold(&nfs[0], |m, x| if digest_lt(m, x) { x } else { m });
    let mut above = max.clone();
    // Just above the greatest: bump the last element (cannot wrap: random
    // elements below p − 1 with overwhelming probability).
    let last = S::DIGEST_LEN - 1;
    above.0[last] += S::F::ONE;
    assert_ne!(above.0[last], S::F::ZERO, "the bump wrapped at p − 1");
    assert!(digest_lt(max, &above));
    let (i, low, next) = imt.low_leaf(&above).unwrap();
    assert_eq!(&low, max);
    assert_eq!(next, zero::<S>());
    assert_eq!(
        path_root::<S>(&imt_leaf::<S>(&low, &next), &imt.path(i)),
        imt.root()
    );
}

fn smallest_nullifier_has_sentinel_low_leaf<S: Suite>() {
    let mut rng = rng();
    let (imt, nfs) = random_imt::<S>(&mut rng, 20);
    let min = nfs
        .iter()
        .fold(&nfs[0], |m, x| if digest_lt(x, m) { x } else { m });
    let below = small::<S>(1);
    assert!(digest_lt(&below, min));
    let (i, low, next) = imt.low_leaf(&below).unwrap();
    assert_eq!((i, &low, &next), (0, &zero::<S>(), min));
    assert_eq!(
        path_root::<S>(&imt_leaf::<S>(&low, &next), &imt.path(0)),
        imt.root()
    );
}

fn full_when_all_leaves_used<S: Suite>() {
    let mut imt = Imt::<S>::new(2);
    for x in 1..=3 {
        imt.insert(small::<S>(x)).unwrap();
    }
    let root = imt.root();
    assert_eq!(imt.insert(small::<S>(4)), Err(ImtError::Full));
    assert_eq!(imt.root(), root);
    assert_eq!(imt.insert(small::<S>(2)), Err(ImtError::AlreadyPresent));
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn path_convention_by_hand() { super::path_convention_by_hand::<$S>() }
            #[test] fn depth_40_paths_verify() { super::depth_40_paths_verify::<$S>() }
            #[test] fn flipping_a_selector_changes_the_root() { super::flipping_a_selector_changes_the_root::<$S>() }
            #[test] fn empty_tree_root_is_folded_zero() { super::empty_tree_root_is_folded_zero::<$S>() }
            #[test] fn set_overwrites() { super::set_overwrites::<$S>() }
            #[test] fn imt_leaf_is_tagged_hash() { super::imt_leaf_is_tagged_hash::<$S>() }
            #[test] fn empty_imt_holds_only_the_sentinel() { super::empty_imt_holds_only_the_sentinel::<$S>() }
            #[test] fn insert_updates_low_leaf_and_appends() { super::insert_updates_low_leaf_and_appends::<$S>() }
            #[test] fn low_leaf_of_fresh_nullifier() { super::low_leaf_of_fresh_nullifier::<$S>() }
            #[test] fn inserting_twice_is_already_present() { super::inserting_twice_is_already_present::<$S>() }
            #[test] fn greatest_nullifier_has_no_next() { super::greatest_nullifier_has_no_next::<$S>() }
            #[test] fn smallest_nullifier_has_sentinel_low_leaf() { super::smallest_nullifier_has_sentinel_low_leaf::<$S>() }
            #[test] fn full_when_all_leaves_used() { super::full_when_all_leaves_used::<$S>() }
            #[test] fn imt_len_and_leaf() { super::imt_len_and_leaf::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
}

// ---------------------------------------------------------------- panics

#[test]
#[should_panic(expected = "path_root: nodes and selectors must have the same length")]
fn path_root_rejects_length_mismatch() {
    let z = Digest(vec![Goldilocks::ZERO; 4]);
    let p = MerklePath {
        nodes: vec![z.clone(); 2],
        selectors: vec![false],
    };
    let _ = path_root::<GlP2>(&z, &p);
}

#[test]
#[should_panic(expected = "SparseTree: index out of range")]
fn set_rejects_index_out_of_range() {
    SparseTree::<GlP2>::new(DEPTH).set(1 << 40, Digest(vec![Goldilocks::ZERO; 4]));
}

#[test]
#[should_panic(expected = "SparseTree: index out of range")]
fn path_rejects_index_out_of_range() {
    let _ = SparseTree::<GlP2>::new(DEPTH).path(1 << 40);
}

#[test]
#[should_panic(expected = "imt_leaf: nf must have DIGEST_LEN elements")]
fn imt_leaf_rejects_short_nf() {
    let z = Digest(vec![Goldilocks::ZERO; 4]);
    let _ = imt_leaf::<GlP2>(&Digest(vec![Goldilocks::ZERO; 3]), &z);
}

#[test]
#[should_panic(expected = "imt_leaf: next must have DIGEST_LEN elements")]
fn imt_leaf_rejects_long_next() {
    let z = Digest(vec![Goldilocks::ZERO; 4]);
    let _ = imt_leaf::<GlP2>(&z, &Digest(vec![Goldilocks::ZERO; 5]));
}

#[test]
#[should_panic(expected = "Imt: nf must have DIGEST_LEN elements")]
fn low_leaf_rejects_wrong_length() {
    let _ = Imt::<GlP2>::new(DEPTH).low_leaf(&Digest(vec![Goldilocks::ONE; 3]));
}

#[test]
fn imt_error_displays() {
    assert!(!ImtError::AlreadyPresent.to_string().is_empty());
    assert_ne!(
        ImtError::AlreadyPresent.to_string(),
        ImtError::Full.to_string()
    );
}
