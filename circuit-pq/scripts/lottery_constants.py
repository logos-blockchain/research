#!/usr/bin/env python3
"""Lottery constants of the PQ Logos circuits (spec/pq-statements.md §4).

For VRF_order = p^k of each field (Goldilocks p^3, KoalaBear p^5), prints

    t0_constant = floor(-VRF_order * ln(1 - f))
    t1_constant = floor(VRF_order * ln(1 - f)^2 / 2)

with f = 1/30, computed with 512-bit reals (mpmath), and asserts that they equal
the constants pinned in crates/primitives/src/lottery.rs. Then prints

- the order-1 / order-2 relative error table (real-valued, independent of S and
  VRF_order) for f = 1/30 and relative stakes alpha = 5 %..100 %;
- for each field, the relative error of the integer threshold
  (v * t0 - v^2 * floor(t1_constant / S^2)) / VRF_order against
  phi_f(alpha) = 1 - (1 - f)^alpha, at realistic inferred_total_stake S in LEPTA
  (1 LOGOS = 1e9 LEPTA, hard cap 1e19, staking target 3e18), with the integer
  floor(t1_constant / S^2) and the wrap point t0 / floor(t1_constant / S^2) / S.
  It asserts that the error at alpha = 1/20 is at most 1e-6 at every S.

Requires mpmath (pip install mpmath). Run: python3 scripts/lottery_constants.py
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

# VRF_order = p^k: k = 3 (Goldilocks), 5 (KoalaBear), so that the order-2 term
# does not floor to 0 at realistic stake.
GOLDILOCKS_ORDER = GOLDILOCKS_P**3
KOALABEAR_ORDER = KOALABEAR_P**5
ORDERS = [
    ("Goldilocks p^3", GOLDILOCKS_ORDER),
    ("KoalaBear p^5", KOALABEAR_ORDER),
]

# inferred_total_stake in LEPTA: 1e17, 1e18, the staking target 3e18, the hard
# cap 1e19 (logos-lips overview-cryptoeconomics.md, block-rewards.md).
REALISTIC_STAKES = [10**17, 10**18, 3 * 10**18, 10**19]
ALPHAS = [(mpf(1) / 20, "1/20"), (mpf(1) / 10, "1/10"), (mpf(1), "1")]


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


def error_table(f):
    """Rows (percent, order-1 error %, order-2 error %), error = 100 (est - real) / real,
    for the relative stake x = percent / 100."""
    ln = log(1 - f)
    rows = []
    for pct in range(5, 101, 5):
        x = mpf(pct) / 100
        real = 1 - exp(x * ln)
        order1 = -x * ln
        order2 = x * (-ln - ln**2 * x / 2)
        rows.append((pct, 100 * (order1 - real) / real, 100 * (order2 - real) / real))
    return rows


def integer_error_table(vrf_order: int, f=F):
    """Rows (S, floor(t1_constant/S^2), wrap point / S, [error at each alpha]):
    error = (threshold / VRF_order - phi_f(alpha)) / phi_f(alpha), v = floor(alpha S),
    threshold of spec §4.2 computed with exact integers."""
    ln = log(1 - f)
    t0c, t1c = constants(vrf_order, f)
    rows = []
    for stake in REALISTIC_STAKES:
        t0, t1 = t0c // stake, t1c // stake**2
        errors = []
        for alpha, _ in ALPHAS:
            v = int(floor(alpha * stake))
            threshold = (v * t0 - v * v * t1) % vrf_order
            real = 1 - exp(mpf(v) / stake * ln)
            errors.append((mpf(threshold) / vrf_order - real) / real)
        rows.append((stake, t1, mpf(t0) / t1 / stake, errors))
    return rows


def main() -> None:
    print("f = 1/30, 512-bit precision")
    for name, order in ORDERS:
        t0, t1 = constants(order)
        print(f"{name}")
        print(f"  VRF_order   = {order:#x}")
        print(f"  t0_constant = {t0:#x}")
        print(f"  t1_constant = {t1:#x}")

    assert constants(GOLDILOCKS_ORDER) == rust_pinned("GOLDILOCKS_HEX"), (
        "Goldilocks constants differ from crates/primitives/src/lottery.rs"
    )
    assert constants(KOALABEAR_ORDER) == rust_pinned("KOALA_BEAR_HEX"), (
        "KoalaBear constants differ from crates/primitives/src/lottery.rs"
    )
    print("Rust check: the Goldilocks and KoalaBear constants equal lottery.rs")

    print()
    print("Error table, f = 1/30, real-valued (independent of S and VRF_order)")
    print("| stake (%) | order 1 error | order 2 error |")
    print("| --- | --- | --- |")
    for pct, e1, e2 in error_table(F):
        print(f"| {pct}% | {float(e1):.2f}% | {float(e2):.5f}% |")

    print()
    print("Integer threshold error, f = 1/30, S = inferred_total_stake in LEPTA")
    header = " | ".join(f"alpha = {name}" for _, name in ALPHAS)
    print(f"| field | S | floor(t1_constant / S^2) | wrap point | {header} |")
    print("| --- | --- | --- | --- |" + " --- |" * len(ALPHAS))
    for name, order in ORDERS:
        for stake, t1, wrap, errors in integer_error_table(order):
            assert t1 > 0, f"{name}: t1 floors to 0 at S = {stake}"
            assert abs(errors[0]) <= mpf(10) ** -6, f"{name}: S = {stake}: {errors[0]}"
            cells = " | ".join(f"{float(e):.4e}" for e in errors)
            print(
                f"| {name.split()[0]} | {stake:.0e} | {t1} | {float(wrap):.6f} S | {cells} |"
            )
    print("Check: t1 > 0 and |error at alpha = 1/20| <= 1e-6 at every S")


if __name__ == "__main__":
    main()
