//! The mutation inventory (`pq_circuit::mutations`) on the four suites: its
//! names are unique and cover the named list (Link, Hold, byte-range, the
//! single-wire sweeps, the statement negatives); every sweep case on a bus
//! cell is rejected (a cell off the bus is not pinned: an honest
//! alternative witness may hold it). The statement negatives' verdicts are
//! asserted by their own tests (`tests/transfer.rs`, `tests/pol.rs`,
//! `tests/poq.rs`), Link and Hold by `tests/hash.rs`, byte-range by
//! `tests/core.rs`. The statements' sweeps (a full check per wire) run in
//! release builds only.

use std::collections::HashSet;

use pq_air::AirSuite;
use pq_circuit::mutations::{assert_mutation, inventory};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};

fn names_unique_and_complete<S: AirSuite>() {
    let list = inventory::<S>();
    let names: HashSet<&str> = list.iter().map(|m| m.name).collect();
    assert_eq!(names.len(), list.len(), "unique names");
    for name in [
        "link",
        "hold",
        "byte-range",
        "sweep/path",
        "sweep/transfer",
        "sweep/pol",
        "sweep/poq",
    ] {
        assert!(names.contains(name), "{name}");
    }
    for statement in ["transfer", "pol", "poq"] {
        let negatives = list
            .iter()
            .filter(|m| m.statement == statement && !m.name.starts_with("sweep/"))
            .count();
        assert!(negatives > 0, "{statement}: negatives");
    }
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn names_unique_and_complete() {
                super::names_unique_and_complete::<S>();
            }

            #[test]
            fn sweep_path_rejected() {
                assert_mutation::<S>("sweep/path");
            }

            #[test]
            #[cfg_attr(
                debug_assertions,
                ignore = "a full check per wire: release builds only"
            )]
            fn sweep_transfer_rejected() {
                assert_mutation::<S>("sweep/transfer");
            }

            #[test]
            #[cfg_attr(
                debug_assertions,
                ignore = "a full check per wire: release builds only"
            )]
            fn sweep_pol_rejected() {
                assert_mutation::<S>("sweep/pol");
            }

            #[test]
            #[cfg_attr(
                debug_assertions,
                ignore = "a full check per wire: release builds only"
            )]
            fn sweep_poq_rejected() {
                assert_mutation::<S>("sweep/poq");
            }
        }
    };
}

suite_tests!(gl_p2, GlP2);
suite_tests!(kb_p2, KbP2);
suite_tests!(gl_rpo, GlRpo);
suite_tests!(kb_rpo, KbRpo);
