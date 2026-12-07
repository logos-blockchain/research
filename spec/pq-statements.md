# PQ statements of the Logos circuits

Normative specification of the post-quantum (hash-based STARK) counterparts of the
Logos circuits. Security target: 128-bit classical for every commitment, nullifier and
Merkle node. Only Poseidon2 and Rescue-Prime Optimized (RPO) are used as hashes.
Reference implementation: `crates/primitives`.

## 1. Suites and hashing

### 1.1 Suites

A *suite* fixes a prime field `F_p`, a permutation `P` of `F_p^W`, and the derived
sponge (§1.2) and compression (§1.4). `D` is the digest length; it is also the sponge
capacity. `R = W − D` is the sponge rate.

| Suite | Field, `p` | Permutation | `α` | `W` | `R` | `D` | `SECRET_LEN` | `TICKET_LIMBS` | Rounds | Instance and source of the rounds |
|---|---|---|---|---|---|---|---|---|---|---|
| `gl-p2`  | Goldilocks, `2^64 − 2^32 + 1` | Poseidon2 | 7 | 12 | 8  | 4 | 2 | 2 | `R_F = 8`, `R_P = 22` | Plonky3 `default_goldilocks_poseidon2_12`. `R_P`: interpolation bound `⌈64/log2 7⌉ + ⌈log_7 12⌉ − 5 = 20`, +7.5% → 22; `R_F`: statistical bound 6, +2. |
| `gl-rpo` | Goldilocks, `2^64 − 2^32 + 1` | RPO       | 7 | 12 | 8  | 4 | 2 | 2 | 7 | Plonky3 `RpoGoldilocks::from_standard_constants` = RPO of eprint 2022/1577 with `(c = 4, λ = 128)`; interoperable with Miden-crypto. |
| `kb-p2`  | KoalaBear, `2^31 − 2^24 + 1`  | Poseidon2 | 3 | 24 | 15 | 9 | 5 | 4 | `R_F = 8`, `R_P = 23` | Plonky3 `default_koalabear_poseidon2_24`. `R_P`: Gröbner bound `20.23`, +7.5% → 23; `R_F`: statistical bound 6, +2. |
| `kb-rpo` | KoalaBear, `2^31 − 2^24 + 1`  | RPO (with concluding linear step) | 3 | 24 | 15 | 9 | 5 | 4 | 7 | Plonky3 `RpoKoalaBear::from_standard_constants`, seed `"RPO-KB:p=2130706433,m=24,c=8,n=7"`, layout of RPO-M31 (eprint 2024/1635) with the smallest valid S-box of KoalaBear. Built for capacity 8; used at capacity 9 (argument below). |

All four instances are the upstream Plonky3 instances at revision
`0d803737b681774186cd283b1fd2d8e493655c82`, unmodified; the test suite pins each to an
upstream known-answer vector.

Sizes:

- Digest `D`: `4 · log2 p ≈ 256` bits (Goldilocks), `9 · log2 p ≈ 278.9` bits (KoalaBear).
  Eight KoalaBear elements would give only 247.9 bits, i.e. ~124-bit collision security.
- `SECRET_LEN` (secrets and randomness): 2 elements ≈ 128 bits (Goldilocks), 5 elements
  ≈ 154.9 bits (KoalaBear).
- `TICKET_LIMBS = k`: the lottery works modulo `VRF_order = p^k` (defined with the lottery).

**Round numbers and the capacity.** The Poseidon2 round numbers depend on the
security level, `p`, `W` and `α` only (statistical, interpolation and Gröbner-basis
bounds of the Poseidon/Poseidon2 papers); the capacity does not enter, so they hold for
the capacities used here.

For RPO the Rescue-Prime round search (reference script `get_number_of_rounds` of the
Marvellous repository) returns `⌈1.5 · max(5, l1)⌉`, where `l1` is the least `N` with
`binom(v(N) + d(N), v(N))^2 > 2^128`, `v(N) = W(N−1) + R`, `d(N) = ⌊(α−1)·W·(N−1)/2⌋ + 2`.
The capacity enters only through the rate `R`. For `kb-rpo`:

| `R` (`c`) | `N = 2` | `N = 3` | `l1` | `max(5, l1)` |
|---|---|---|---|---|
| 16 (`c = 8`, as built) | `2^121.0` | `2^218.0` | 3 | 5 |
| 15 (`c = 9`, as used)  | `2^119.6` | `2^216.4` | 3 | 5 |

(squared binomials). A smaller rate lowers the Gröbner estimate slightly, but `l1`
stays 3 and the 5-round floor is the binding term in both cases, so capacity 9 needs no
more rounds than capacity 8: the 7 rounds keep the same 40% margin over the floor
(`7 = 1.4 · 5`) as the instance was built with. The same computation for `gl-rpo`
(`W = 12`, `R = 8`, `α = 7`) gives `l1 = 3`, floor 5, 7 rounds. Meanwhile the generic
sponge bound improves with the capacity (§1.2).

*Caveat*: no published third-party cryptanalysis of RPO over KoalaBear with `α = 3`
exists; its parameters are Plonky3's, following RPO-M31.

### 1.2 Tagged sponge

State layout: `state[0..D]` is the capacity, `state[D..W]` the rate.

`hash(dst, x)` for `x ∈ F_p^n`, `n < p`:

1. `state = [n, tag(dst)_0, …, tag(dst)_{D−2}, 0, …, 0]` (capacity = length and tag,
   rate zero).
2. Absorb: split `x` into blocks of `R` elements, the last one zero-filled. For each
   block, add it into `state[D..W]` and apply `P`. If `n = 0`, apply `P` once.
3. Squeeze: the digest is `state[D..2D]` (`R ≥ D` in every suite, so one block).

This is the SAFE-style construction: the IO pattern (here the single length `n`) and
the domain separator are bound into the capacity at initialisation instead of being
absorbed, so a hash costs `max(1, ⌈n/R⌉)` permutations. No padding is needed: for a
fixed `n` the zero-filled blocks determine `x`, and `n` is fixed by the capacity.

**Security.** For each pair `(n, dst)` the sponge is a sponge with a fixed initial
capacity; distinct pairs give distinct initial capacities (`n < p` is encoded exactly
and the 13 tags are pairwise distinct, §1.3). In the ideal-permutation model the sponge
is indifferentiable from a random oracle up to `≈ q²/p^D` for `q` permutation queries
(Bertoni et al., EUROCRYPT 2008), i.e. `≈ 2^-256` and `2^-278.9` per query pair, giving
128-bit (Goldilocks) and 139-bit (KoalaBear) collision security; preimage security is
higher. Collisions across `(n, dst)` pairs are inner collisions of the same bound.

### 1.3 DST tags

`Dst` lists the circom domain-separation constants by their ASCII names
(`misc/constants.circom`): `""` (`Empty`), `KDF`, `NF_KDF_V1`, `NOTE_CM_V1`,
`NOTE_NF_V1`, `ELIGIBLE_SET_LEAF_V1`, `NULLIFIER_IMT_LEAF_V1`, `NONCE_SEED_V1`,
`REWARD_NONCE_V1`, `LEAD_V1`, `NONCE_CONTRIB_V1`, `SELECTION_RANDOMNESS_V1`,
`KEY_NULLIFIER_V1`.

`tag(dst) ∈ F_p^{D−1}`:

1. Encode the ASCII name as field elements: little-endian chunks of 7 bytes if
   `p > 2^56` (Goldilocks), else 3 bytes (KoalaBear); the last chunk may be short
   (`bytes_to_elems`).
2. Absorb these elements as in §1.2 step 2, from the all-zero state (capacity zero,
   no length).
3. The tag is `state[D..2D−1]`, the first `D − 1` squeezed elements.

The tags are constants of the suite (computed once). The derivation has no length
encoding; it is only applied to the 13 fixed names, none of which ends in a NUL byte,
and the resulting tags are checked pairwise distinct and non-zero for every suite. A
non-zero tag also separates the main sponge (capacity `[n, tag]`) from the tag
derivation itself (capacity zero).

### 1.4 Jive compression

`compress(l, r)` for `l, r ∈ F_p^D` is Jive_2 (Bouvier et al., "New design techniques
for efficient arithmetization-oriented hash functions: Anemoi permutations and Jive
compression mode", CRYPTO 2023) on the zero-padded state:

1. `x = l ‖ r ‖ 0^{W−2D}`, `y = P(x)`.
2. Output `i < D`: `(x + y)[i] + (x + y)[D + i]`.

It is used for 2-to-1 Merkle nodes; it is not symmetric in `(l, r)`.

**Security.** Jive_2 is proven for a permutation of exactly `2D` elements; here the
`W − 2D` extra lanes (4 for Goldilocks, 6 for KoalaBear) are fixed to zero on input and
discarded on output. With `P` an ideal permutation and `q` forward/inverse queries:

- A forward query on a fresh `x` returns `y` uniform on the not-yet-used values of
  `F_p^W`, so `y[0..D] + y[D..2D]` is uniform on `F_p^D` up to `q/p^W`; the output
  `l + r + y[0..D] + y[D..2D]` is then uniform, and a collision among `q` compressions
  has probability `≤ q²/(2p^D)`.
- An inverse query yields an input of the compression domain (last `W − 2D` lanes zero)
  with probability `≤ 1/(p^{W−2D} − q)`.

Collision advantage `≲ q²/(2p^D) + q/p^{W−2D} + q²/p^W`: 128 bits (Goldilocks,
`p^{W−2D} ≈ 2^256`) and 139 bits (KoalaBear, `p^{W−2D} ≈ 2^186`); preimage advantage
`≲ q/p^D + q/p^{W−2D}`.

**Separation from the sponge.** Both modes use `P`. For the same permutation input `x`
the sponge outputs `y[D..2D]` and the compression `l + r + y[0..D] + y[D..2D]`; they
agree only if `y[0..D] = −(l + r)`, probability `p^{−D}` per query. Cross-mode
collisions on different inputs are generic collisions with the bounds above.
