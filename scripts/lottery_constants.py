#!/usr/bin/env python3
"""Lottery constants of the PQ Logos circuits (spec/pq-statements.md §4).

For VRF_order = p^k of each field (Goldilocks p^2, KoalaBear p^4), prints

    t0_constant = floor(-VRF_order * ln(1 - f))
    t1_constant = floor(VRF_order * ln(1 - f)^2 / 2)

with f = 1/30, computed with 512-bit reals (mpmath), and asserts that they equal
the constants pinned in crates/primitives/src/lottery.rs. Then prints the
order-1 / order-2 relative error table (real-valued, independent of VRF_order)
for f = 1/30, inferred_total_stake = 23.5e9 and stakes 5 %..100 %.

Run: python3 scripts/lottery_constants.py
"""

import re
from pathlib import Path

from mpmath import mp, mpf, floor, log, exp

mp.prec = 512

GOLDILOCKS_P = 2**64 - 2**32 + 1
KOALABEAR_P = 2**31 - 2**24 + 1

# The Rust pins of the Goldilocks and KoalaBear constants.
LOTTERY_RS = Path(__file__).resolve().parent.parent / "crates/primitives/src/lottery.rs"

F = mpf(1) / mpf(30)
INFERRED_TOTAL_STAKE = 23_500_000_000

ORDERS = [
    ("Goldilocks p^2", GOLDILOCKS_P**2),
    ("KoalaBear p^4", KOALABEAR_P**4),
]


def constants(vrf_order: int, f=F) -> tuple[int, int]:
    ln = log(1 - f)
    t0 = int(floor(-mpf(vrf_order) * ln))
    t1 = int(floor(mpf(vrf_order) * ln**2 / 2))
    return t0, t1


def rust_pinned(name: str) -> tuple[int, int]:
    """The `(t0_constant, t1_constant)` hex pair `name` of lottery.rs."""
    m = re.search(
        rf'const {name}: \(&str, &str\) = \(\s*"([0-9a-f]+)",\s*"([0-9a-f]+)",?\s*\);',
        LOTTERY_RS.read_text(),
    )
    assert m, f"{name} not found in {LOTTERY_RS}"
    return int(m.group(1), 16), int(m.group(2), 16)


def error_table(f, total_stake: int):
    """Rows (percent, order-1 error %, order-2 error %), error = 100 (est - real) / real."""
    ln = log(1 - f)
    rows = []
    for pct in range(5, 101, 5):
        stake = mpf(total_stake) * pct / 100
        x = stake / total_stake
        real = 1 - exp(x * ln)
        order1 = -x * ln
        order2 = x * (-ln - ln**2 * x / 2)
        rows.append((pct, 100 * (order1 - real) / real, 100 * (order2 - real) / real))
    return rows


def main() -> None:
    print("f = 1/30, 512-bit precision")
    for name, order in ORDERS:
        t0, t1 = constants(order)
        print(f"{name}")
        print(f"  VRF_order   = {order:#x}")
        print(f"  t0_constant = {t0:#x}")
        print(f"  t1_constant = {t1:#x}")

    assert constants(GOLDILOCKS_P**2) == rust_pinned("GOLDILOCKS_HEX"), (
        "Goldilocks constants differ from crates/primitives/src/lottery.rs"
    )
    assert constants(KOALABEAR_P**4) == rust_pinned("KOALA_BEAR_HEX"), (
        "KoalaBear constants differ from crates/primitives/src/lottery.rs"
    )
    print("Rust check: the Goldilocks and KoalaBear constants equal lottery.rs")

    print()
    print(f"Error table, f = 1/30, inferred_total_stake = {INFERRED_TOTAL_STAKE}")
    print("| stake (%) | order 1 error | order 2 error |")
    print("| --- | --- | --- |")
    for pct, e1, e2 in error_table(F, INFERRED_TOTAL_STAKE):
        print(f"| {pct}% | {float(e1):.2f}% | {float(e2):.5f}% |")


if __name__ == "__main__":
    main()
