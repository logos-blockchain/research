//! Hash calls in a circuit: tagged sponges ([`CircuitBuilder::hash`]),
//! compressions ([`CircuitBuilder::compress`]) and Merkle paths
//! ([`CircuitBuilder::merkle_root`]), carried by the plan 2a `HashAir` in
//! the hash part of every row (layout module).
//!
//! # Calls and their order
//!
//! The calls are the `HashAir` schedule, in declaration order: call `c`'s
//! permutations follow call `c − 1`'s, each in
//! `PermutationAir::rows_per_permutation()` rows. A Merkle path is one Jive
//! call per level, scheduled right after the call of its leaf.
//!
//! # Lane bindings (handover 3)
//!
//! A hash data lane is a free hash input by design: every one is bound
//! ([`LaneBinding`]):
//!
//! - **Port**: the lane is a cell of its wire on the wire bus — a use, or
//!   the source of a witness or hint wire whose first cell it is. Each lane
//!   and the bit have a fixed input port and row in every permutation
//!   (periodic selectors; layout module): a sponge's input element `j·R + r`
//!   (rate lane `D + r` of permutation `j`) on row `r`, a Jive lane `l` at
//!   slot `(l − D) mod W`, a Merkle level's `bit` at slot `W`.
//! - **Witness**: the lane is the only cell of a witness or hint wire (a
//!   free input, nothing else reads it), or a Merkle sibling lane (free
//!   witness by definition).
//! - **Link**: a Merkle level's accumulator lanes, equal to the previous
//!   call's digest by the Link constraints (air module).
//!
//! A constant input (O4 (e), (f)) is a port use of its constant wire, whose
//! source is the row-0 tuple of the literal.
//!
//! # Digests (O4 (g))
//!
//! Call `c`'s digest element `e` is a wire whose source is the port on row
//! `e` of the call's digest window (`HashAir`: the `D` rows ending at its
//! digest row). Only the elements with a use get a port: the others are
//! never read (the nullifier key reads elements `0..SE`).

use pq_air::{AirSuite, HashCallShape};
use pq_primitives::Dst;

use crate::Wire;
use crate::builder::{CircuitBuilder, WireDef};

/// The output of a hash call: its digest wires (`DIGEST_LEN` of them) and
/// the call's index in the schedule.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HashOut {
    /// The digest, element by element.
    pub digest: Vec<Wire>,
    pub(crate) call: usize,
}

impl HashOut {
    /// The call's index in the schedule (negative tests,
    /// [`Circuit::hash_call_rows`](crate::Circuit::hash_call_rows)).
    pub fn call(&self) -> usize {
        self.call
    }
}

/// What binds a data lane of a hash call (module documentation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LaneBinding {
    /// A cell of its wire on the wire bus.
    Port,
    /// A Merkle accumulator lane, bound to the previous call's digest.
    Link,
    /// The only cell of this wire, or a Merkle sibling lane: a free witness.
    Witness(Wire),
}

/// The kind of a hash call, with its input wires.
#[derive(Clone, Debug)]
pub(crate) enum CallKind {
    /// `hash(dst, input)`.
    Sponge { dst: Dst, input: Vec<Wire> },
    /// `compress(left, right)`.
    Compress { left: Vec<Wire>, right: Vec<Wire> },
    /// A Merkle level: `compress(acc, sibling)` for `bit = 0`,
    /// `compress(sibling, acc)` for `bit = 1`, `acc` the previous call's
    /// digest.
    MerkleLevel { sibling: Vec<Wire>, bit: Wire },
}

/// A recorded hash call.
#[derive(Clone, Debug)]
pub(crate) struct HashCallRec {
    pub(crate) kind: CallKind,
    /// `Link` on the call's digest row: the next call is a Merkle level of
    /// which it is the accumulator.
    pub(crate) link_next: bool,
}

impl HashCallRec {
    /// The call's shape in the `HashAir` schedule.
    pub(crate) fn shape(&self) -> HashCallShape {
        match &self.kind {
            CallKind::Sponge { dst, input } => HashCallShape::Sponge {
                dst: *dst,
                len: input.len(),
            },
            CallKind::Compress { .. } | CallKind::MerkleLevel { .. } => HashCallShape::Jive,
        }
    }

    /// The data lanes bound to wires (ports or the only cell of their wire),
    /// as `(call lane, wire)`: a sponge's input `i` is lane `i`, a
    /// compression's `l ‖ r` lanes `0..2D`, a Merkle level's bit lane `2D`.
    pub(crate) fn wire_lanes(&self, d: usize) -> Vec<(usize, Wire)> {
        match &self.kind {
            CallKind::Sponge { input, .. } => input.iter().copied().enumerate().collect(),
            CallKind::Compress { left, right } => {
                left.iter().chain(right).copied().enumerate().collect()
            }
            CallKind::MerkleLevel { bit, .. } => vec![(2 * d, *bit)],
        }
    }
}

impl<S: AirSuite> CircuitBuilder<S> {
    /// Records a call; `with_digest`: its digest wires (a Merkle level but
    /// the last has none: its digest is only linked into the next level).
    fn push_call(&mut self, kind: CallKind, with_digest: bool) -> HashOut {
        let call = self.program.calls.len();
        let digest: Vec<Wire> = if with_digest {
            (0..S::DIGEST_LEN)
                .map(|elem| self.new_wire(WireDef::Digest { call, elem }))
                .collect()
        } else {
            Vec::new()
        };
        self.program.labels.call();
        self.program.calls.push(HashCallRec {
            kind,
            link_next: false,
        });
        HashOut { digest, call }
    }

    /// `hash(dst, input)` (spec §1.2): a tagged sponge of `input.len()`
    /// elements, `max(1, ⌈n/R⌉)` permutations. Each input wire is bound to
    /// its absorbed lane (module documentation).
    pub fn hash(&mut self, dst: Dst, input: &[Wire]) -> HashOut {
        input.iter().for_each(|&w| self.assert_wire(w));
        self.push_call(
            CallKind::Sponge {
                dst,
                input: input.to_vec(),
            },
            true,
        )
    }

    /// `compress(left, right)` (spec §1.4): Jive_2 of two digests of
    /// `DIGEST_LEN` wires each, one permutation.
    pub fn compress(&mut self, left: &[Wire], right: &[Wire]) -> HashOut {
        let d = S::DIGEST_LEN;
        assert!(
            left.len() == d && right.len() == d,
            "compress: two inputs of DIGEST_LEN wires"
        );
        left.iter().chain(right).for_each(|&w| self.assert_wire(w));
        self.push_call(
            CallKind::Compress {
                left: left.to_vec(),
                right: right.to_vec(),
            },
            true,
        )
    }

    /// `path_root(leaf, path)` (spec §3.1) with `siblings[i]` the sibling at
    /// level `i` and `bits[i]` its selector (`1`: the sibling is on the
    /// left): one Jive call per level, scheduled right after `leaf`'s call,
    /// each level's accumulator lanes linked to the previous call's digest
    /// (`Link`), each bit boolean. The sibling wires are laid out as their
    /// lanes: they must be witness or hint wires with no other use (checked
    /// by [`Self::build`]).
    ///
    /// # Panics
    ///
    /// If `leaf` is not the last hash call so far ("the leaf must be the
    /// last hash call"), if the path is empty, or on lengths other than
    /// `bits.len()` siblings of `DIGEST_LEN` wires.
    pub fn merkle_root(
        &mut self,
        leaf: &HashOut,
        siblings: &[Vec<Wire>],
        bits: &[Wire],
    ) -> HashOut {
        let d = S::DIGEST_LEN;
        assert_eq!(
            leaf.call + 1,
            self.program.calls.len(),
            "merkle_root: the leaf must be the last hash call"
        );
        assert!(!bits.is_empty(), "merkle_root: an empty path");
        assert_eq!(
            siblings.len(),
            bits.len(),
            "merkle_root: one sibling per bit"
        );
        for sibling in siblings {
            assert_eq!(
                sibling.len(),
                d,
                "merkle_root: siblings of DIGEST_LEN wires"
            );
            sibling.iter().for_each(|&w| self.assert_wire(w));
        }
        bits.iter().for_each(|&w| self.assert_wire(w));
        let depth = bits.len();
        let mut out = None;
        for (level, (sibling, &bit)) in siblings.iter().zip(bits).enumerate() {
            let previous = self.program.calls.len() - 1;
            self.program.calls[previous].link_next = true;
            let n = self.program.labels.push(&format!("level {level}"));
            out = Some(self.push_call(
                CallKind::MerkleLevel {
                    sibling: sibling.clone(),
                    bit,
                },
                level + 1 == depth,
            ));
            self.program.labels.pop(n);
        }
        out.expect("a non-empty path")
    }
}
