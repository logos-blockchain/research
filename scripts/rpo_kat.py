#!/usr/bin/env python3
"""Independent known-answer vectors for the RPO suites (spec/pq-statements.md §1.1).

A from-the-definition implementation of Rescue-Prime Optimized in Python integers:
round constants from SHAKE-256 (hashlib), the circulant MDS from its first row, the
S-box x^alpha and its inverse x^(1/alpha) = x^(alpha^-1 mod p-1). It shares no code
with Plonky3 or with the crate under test.

The round of RPO (eprint 2022/1577; RPO-M31, eprint 2024/1635):

    MDS, + ARK1, x^alpha, MDS, + ARK2, x^(1/alpha)

repeated n times; the instances with a concluding linear step (CLS) then apply
MDS, + ARK3 once more. The constants are the SHAKE-256 output of the seed, read in
chunks of ceil(log2 p / 8) + 1 bytes, each chunk a little-endian integer reduced
mod p: 2*W*n of them, plus W for the CLS.

Checks, on input [0, 1, ..., W-1]:

1. The model against the upstream instances: Plonky3's RpoKoalaBear (7 rounds, CLS,
   seed "RPO-KB:p=2130706433,m=24,c=8,n=7") and RpoGoldilocks (7 rounds, no CLS,
   seed "RPO(p,12,4,128)", the Miden-crypto vector quoted by Plonky3).
2. The kb-rpo suite (8 rounds, CLS, seed "RPO(2130706433,24,9,128)"): its output is
   printed and asserted equal to the pin in crates/primitives/tests/hashing.rs, and
   to the pin of gl-rpo there.

Run: python3 scripts/rpo_kat.py
"""

import hashlib
import re
from pathlib import Path

GOLDILOCKS_P = 2**64 - 2**32 + 1
KOALABEAR_P = 2**31 - 2**24 + 1

HASHING_RS = Path(__file__).resolve().parent.parent / "crates/primitives/tests/hashing.rs"

# First rows of the circulant MDS matrices, M[i][j] = row[(j - i) mod W].
# KoalaBear width 24: Plonky3 koala-bear/src/mds.rs (MATRIX_CIRC_MDS_24, from
# Haböck's database). Goldilocks width 12: eprint 2022/1577.
KB_MDS_24_ROW = [
    0x2D0AAAAB, 0x64850517, 0x17F5551D, 0x04ECBEB5, 0x6D91A8D5, 0x60703026, 0x18D6F3CA,
    0x729601A7, 0x77CDA9E2, 0x3C0F5038, 0x26D52A61, 0x0360405D, 0x68FC71C8, 0x2495A71D,
    0x5D57AFC2, 0x1689DD98, 0x3C2C3DBE, 0x0C23DC41, 0x0524C7F2, 0x6BE4DF69, 0x0A6E572C,
    0x5C7790FA, 0x17E118F6, 0x0878A07F,
]
GL_MDS_12_ROW = [7, 23, 8, 26, 13, 10, 9, 7, 6, 22, 21, 8]


def round_constants(p, seed, width, rounds, cls):
    per = (p.bit_length() + 7) // 8 + 1  # ceil(log2 p / 8) + 1
    count = 2 * width * rounds + (width if cls else 0)
    stream = hashlib.shake_256(seed.encode()).digest(per * count)
    return [int.from_bytes(stream[i * per:(i + 1) * per], "little") % p for i in range(count)]


def rpo(p, alpha, row, seed, rounds, cls, state):
    w = len(row)
    rcs = round_constants(p, seed, w, rounds, cls)
    inv_alpha = pow(alpha, -1, p - 1)

    def mds(s):
        return [sum(row[(j - i) % w] * s[j] for j in range(w)) % p for i in range(w)]

    def ark(s, k):
        return [(x + c) % p for x, c in zip(s, rcs[k * w:(k + 1) * w])]

    s = list(state)
    for r in range(rounds):
        s = [pow(x, alpha, p) for x in ark(mds(s), 2 * r)]
        s = [pow(x, inv_alpha, p) for x in ark(mds(s), 2 * r + 1)]
    if cls:
        s = ark(mds(s), 2 * rounds)
    return s


def kb_rpo(seed, rounds, state):
    return rpo(KOALABEAR_P, 3, KB_MDS_24_ROW, seed, rounds, True, state)


def gl_rpo(state):
    seed = f"RPO({GOLDILOCKS_P},12,4,128)"
    return rpo(GOLDILOCKS_P, 7, GL_MDS_12_ROW, seed, 7, False, state)


# The kb-rpo suite instance (spec §1.1).
KB_RPO_ROUNDS = 8
KB_RPO_SEED = f"RPO({KOALABEAR_P},24,9,128)"

# Plonky3 rescue/src/rpo/koala_bear.rs, rpo_koalabear_test_vector (input 0..23).
UPSTREAM_KB_RPO_7 = [
    1407896285, 1062342513, 1822322044, 864303338, 510786778, 1251794877, 757025745,
    547176545, 675022842, 1465657099, 1078871545, 1998725156, 1434537809, 1874670136,
    1612157256, 891444931, 965969718, 275772368, 221105388, 770314268, 912214035,
    63895892, 1738877181, 1622784127,
]
# Plonky3 rescue/src/rpo/goldilocks.rs, rpo_goldilocks_width12_test_vector (input 0..11),
# quoted there from Miden-crypto.
UPSTREAM_GL_RPO = [
    15056646954853821376, 594518210294093573, 10395398226526937664, 3903707756219396109,
    7670128982698747483, 4249514323476682720, 16506822133651532340, 10593868791806571942,
    9413309068803954142, 15946782832277734471, 7904287043744270535, 16548919317472389167,
]


def rust_pin(test_fn):
    """The integers of the `expected` array of `fn <test_fn>()` in tests/hashing.rs."""
    src = HASHING_RS.read_text()
    body = src[src.index(f"fn {test_fn}()"):]
    array = body[body.index("let expected"):]
    array = array[array.index("[") + 1:array.index("]")]
    return [int(m.replace("_", "")) for m in re.findall(r"\b(\d[\d_]*)(?:u\d+)?\b", array)]


def main():
    assert kb_rpo("RPO-KB:p=2130706433,m=24,c=8,n=7", 7, range(24)) == UPSTREAM_KB_RPO_7
    print("model == Plonky3 RpoKoalaBear (7 rounds, c = 8 seed): ok")
    assert gl_rpo(range(12)) == UPSTREAM_GL_RPO
    print("model == Plonky3 RpoGoldilocks / Miden-crypto vector: ok")

    out = kb_rpo(KB_RPO_SEED, KB_RPO_ROUNDS, range(24))
    print(f"kb-rpo ({KB_RPO_ROUNDS} rounds, seed {KB_RPO_SEED!r}) on 0..23:")
    print(out)
    assert out != UPSTREAM_KB_RPO_7
    assert out != kb_rpo(KB_RPO_SEED, 7, range(24)), "8 rounds must differ from 7"

    assert rust_pin("kb_rpo_permutation_kat") == out, "pin in tests/hashing.rs differs"
    assert rust_pin("gl_rpo_permutation_kat") == UPSTREAM_GL_RPO
    print("pins in crates/primitives/tests/hashing.rs: ok")


if __name__ == "__main__":
    main()
