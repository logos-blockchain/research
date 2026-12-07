#!/usr/bin/env python3
"""Lottery constants of the PQ Logos circuits (spec/pq-statements.md §4).

For each VRF_order, prints

    t0_constant = floor(-VRF_order * ln(1 - f))
    t1_constant = floor(VRF_order * ln(1 - f)^2 / 2)

with f = 1/30, computed with 512-bit reals (mpmath), as the logos-lips spec
`cryptarchia-proof-of-leadership.md` § "Lottery Approximation" does with sage.
The BN254 row is a check: it must equal that spec's constants. The Goldilocks
and KoalaBear rows must equal the constants pinned in
crates/primitives/src/lottery.rs (asserted). Then prints the
order-1 / order-2 relative error table (real-valued, independent of VRF_order)
for inferred_total_stake = 23.5e9 and stakes 5 %..100 %, for f = 1/30 and, as a
check of the logos-lips table (which matches f = 1/20), for f = 1/20.

Run: python3 scripts/lottery_constants.py
"""

import re
from pathlib import Path

from mpmath import mp, mpf, floor, log, exp

mp.prec = 512

GOLDILOCKS_P = 2**64 - 2**32 + 1
KOALABEAR_P = 2**31 - 2**24 + 1
BN254_P = 0x30644E72E131A029B85045B68181585D2833E84879B9709143E1F593F0000001

# logos-lips master, cryptarchia-proof-of-leadership.md, "Lottery Approximation".
BN254_T0_SPEC = 0x1A3FB997FD5838F2A1585EE090A95C88129AB25CC4D2E2D28F1A95F81D85465
BN254_T1_SPEC = 0x71E790B4199113A9A00298D823C5716DDAC764A110A45FE3B770BBB3E8A57

# The Rust pins of the Goldilocks and KoalaBear constants.
LOTTERY_RS = Path(__file__).resolve().parent.parent / "crates/primitives/src/lottery.rs"

F = mpf(1) / mpf(30)
INFERRED_TOTAL_STAKE = 23_500_000_000

ORDERS = [
    ("Goldilocks p^2", GOLDILOCKS_P**2),
    ("KoalaBear p^4", KOALABEAR_P**4),
    ("BN254 p (check)", BN254_P),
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

    t0, t1 = constants(BN254_P)
    assert t0 == BN254_T0_SPEC, "BN254 t0_constant differs from the logos-lips spec"
    assert t1 == BN254_T1_SPEC, "BN254 t1_constant differs from the logos-lips spec"
    print("BN254 check: t0_constant and t1_constant equal the logos-lips spec")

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

    # The logos-lips error table is this table for f = 1/20, not 1/30 (its 95 %
    # row reads -0.0406 % where f = 1/20 gives -0.0401 %).
    print()
    print("logos-lips table check: the same table for f = 1/20")
    print("| stake (%) | order 1 error | order 2 error |")
    print("| --- | --- | --- |")
    for pct, e1, e2 in error_table(mpf(1) / mpf(20), INFERRED_TOTAL_STAKE):
        print(f"| {pct}% | {float(e1):.2f}% | {float(e2):.4f}% |")


if __name__ == "__main__":
    main()
