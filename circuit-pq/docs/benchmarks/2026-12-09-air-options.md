# AIR optimization options

> Figures computed with calculator v1 (rev `02faf7e`); superseded by calculator v2, see the [2026-12-10 document](2026-12-10-prover-a-fast.md#calculator-v2).

> **Options, not results.** Every byte figure here is the calculator's expected size (`pq_security::size`), not a measured proof. Each option's shape is derived from the circuit layout by hand, and the calculator re-tunes it at the FRI shapes the matrix found smallest. Nothing in this memo is implemented. The size model is within −1.6 … +2.93 % of the real proofs on the matrix's 506 configurations. The differences between options are computed inside the model, on shapes of the same kind.

The [benchmark matrix](2026-12-09-prover-a-matrix.md) shows where the bytes of the smallest zero-knowledge proofs go: Merkle paths are 52–61 % of them, opened rows and salts most of the rest. Each committed column costs one base element per query. Each halving of the trace removes one level from every Merkle path. This memo lists AIR changes that cut those bytes without changing any statement: spec §2.6 obligations O1–O6 and the statement semantics stay as they are. Only the suites' own permutations (Poseidon2, RPO) appear, the extensions are GL³, GL⁵, KB⁵ and KB⁸, and every configuration reaches 128 classical bits.

## Method

**The winning shapes.** These are the smallest ZKTransfer and PoL rows of the matrix's extended FRI sweep. Every one uses folding arity 8, a final polynomial of length 128, Merkle cap 0, 16 bits of query proof of work and at most 16 bits on any other grinding site.

| regime | suite, extension | blowup | queries | expected bytes (ZKTransfer = PoL) | measured mean (ZKTransfer / PoL) |
|---|---|---:|---:|---:|---:|
| proven-UDR | kb-rpo KB⁵ | 16 | 123 | 468 085 | 468 273 / 467 931 |
| proven-JB | gl-rpo GL³ | 128 | 33 | 178 470 | 177 763 / 178 155 |
| conjectured | kb-rpo KB⁵ | 128 | 17 | 99 420 | 99 517 / 98 950 |

gl-rpo GL³ is the close second in conjectured (100 597 B expected). kb-rpo KB⁵ in proven-JB is infeasible at this grinding cap: its batch term needs 41 bits. The FRI shape stays fixed per regime throughout; only the AIR shape changes.

**Today's shapes.** Both RPO suites have height 4096 in every statement, committed at 8192 in zero knowledge.

| suite | rows per permutation | hash rows ZKTransfer / PoL | gate rows ZKTransfer / PoL | main | preprocessed | LogUp fraction columns | quotient chunks (ZK) |
|---|---:|---:|---:|---:|---:|---:|---:|
| gl-rpo | 16 | 3312 / 2800 | 360 / 1240 | 70 | 45 | 4 | 8 |
| kb-rpo | 16 | 3504 / 2880 | 563 / 1867 | 87 | 64 | 5 | 8 |

**How each estimate is made.**
1. Start from the zero-knowledge instance of the real circuit (`Instance::from_circuit`).
2. Replace its committed height, main and preprocessed widths and LogUp fraction columns with the option's.
3. Count those from the layout: main = gate and byte part (5) + permutation columns + absorbed cells `W` + digest `D` + Merkle bit. Preprocessed = 17 + the hash schedule (`W + D + 6`) + 2 per port + `link`, `jive_row`. The LogUp columns follow Plonky3's greedy packing at the zero-knowledge budget of degree 4. A degree-2 port tuple sits alone in its column; three degree-1 tuples share one.
4. Run `tune` at the regime's fixed FRI shape (fewest queries, then least grinding), `assess` with the D4 zero-knowledge check, then `size`.

Every estimate below passed D4.

**A fact the options use: in zero knowledge the AIR may have degree 4 at no cost.** Plonky3 sizes the quotient as `log2_ceil(degree + is_zk − 1)`. With zero knowledge this gives 4 chunks, doubled to the 8 committed, for degree 3 and for degree 4 alike; degree 5 would double them again. The LogUp columns are already packed to degree 4 under that budget, so the instance the calculator sees has degree 4 today. An AIR constraint of degree 4 changes neither the quotient, the packing nor any soundness term. Only the non-zero-knowledge configuration notices: there, degree 4 takes the quotient from 2 to 4 chunks.

## Options ranked by bytes saved

Expected bytes saved at the winning shape of each regime. A row's figure is taken on top of the options above it, in this order. Each figure is the saving over the best shape of the regime after the rows above, whichever suite that is. ZKTransfer and PoL differ only where an option changes the preprocessed width per circuit (option D).

| # | option | suites | proven-UDR | proven-JB | conjectured | risk, size |
|---|---|---|---:|---:|---:|---|
| A | RPO: one round per row, degree 4 (height halves) | gl-rpo, kb-rpo | −38.0 kB (−8.1 %) | −11.7 kB (−6.6 %) | −5.5 kB (−5.5 %) | high; the permutation and hash AIRs |
| D | compress the schedule's preprocessed columns | all | −11.8 / −10.2 kB | −3.2 / −2.6 kB | −2.0 / −1.8 kB | low–medium; hash AIR, layout |
| F | degree-1 port values | kb-rpo | −4.8 kB | 0 (gl-rpo wins) | −1.0 kB | low; layout, statement AIR |
| E | share the absorbed cells of Jive and sponge | gl-rpo | 0 (kb-rpo wins) | −1.2 kB | 0 (kb-rpo wins) | medium; hash AIR |
| A2 | RPO: four rows per permutation (ZKTransfer only) | kb-rpo | −9.7 kB ZKTransfer, PoL worse | −0.8 kB ZKTransfer (kb-rpo takes the lead) | −0.1 kB | high; needs A, and C for PoL |
| C | two gate lanes | all | 0 | 0 | 0 | medium; enabler only |

(D: ZKTransfer / PoL.)

All of A, D, F and E together give these expected bytes:

| regime | today | after A, D, F, E | saved |
|---|---:|---:|---:|
| proven-UDR (kb-rpo KB⁵) | 468 085 | 413 477 ZKTransfer / 415 013 PoL | −54.6 kB (−11.7 %) / −53.1 kB (−11.3 %) |
| proven-JB (gl-rpo GL³) | 178 470 | 162 318 ZKTransfer / 162 894 PoL | −16.2 kB (−9.1 %) / −15.6 kB (−8.7 %) |
| conjectured (kb-rpo KB⁵) | 99 420 | 90 948 ZKTransfer / 91 212 PoL | −8.5 kB (−8.5 %) / −8.2 kB (−8.3 %) |

Every regime stays at 128.00 classical bits, and the binding term stays the hash's commitment-collision term. None of A, D, F and E changes the winners' number of queries (123, 33, 17).

### A. RPO: one round per row, at degree 4

**The change.** Today the RPO permutation AIR checks one half-round per row: 14 half-rounds in 16 rows on gl-rpo, 8 forward/inverse pairs in 16 rows on kb-rpo (the paired layout). That keeps every constraint at degree 3. Checking a whole round per row halves the hash rows:
- ZKTransfer: 1656 on gl-rpo, 1752 on kb-rpo.
- PoL: 1400 and 1440.

Every RPO circuit of ZKTransfer and PoL then fits in height 2048, committed at 4096 in zero knowledge. The gate part stays below 2048: its largest, kb-rpo PoL, has 1867 rows. With `u = M·x + c_fwd` and `x'` the next row's state, a round is `x'^α = M·u^α + c_inv`, and the degree-4 budget allows it with few columns.

- **gl-rpo (α = 7): 36 permutation columns instead of 48.** The columns are the state `x`, `p = u³` and `q = x³`. The unselected constraints `p − u³` and `q − x³` have degree 3. The selected round check `sel · (q'²·x' − M·(p²·u) − c_inv)` has degree 4. The 7 rounds take rows 0–6, and row 7 holds the output. `x'` is the unique 7th root because `gcd(7, p − 1) = 1`, as today.
- **kb-rpo (α = 3): 24 permutation columns instead of 48.**
  - Row `r` holds `s_{r+1}`, the output of round `r`. The round check `sel · (s'³ − M·(M·s + c_fwd)³ − c_inv)` has degree 4 and needs no S-box column.
  - The permutation's input is never stored. Round 0 moves into the hash AIR's two input constraints:
    - `First · (s³ − M·(M·x₀ + c₀)³ − c₀') = 0` on a call's row 0, with `x₀ = c ‖ 0 + a` from the preprocessed capacity and the absorbed cells;
    - `Absorb · (s'³ − M·(M·(o + a') + c₀)³ − c₀') = 0` on an output row, with `o = M·s + c_fin` the output.

    Both have degree 4. Eight rounds fit in eight rows, and the paired layout's `M⁻¹` read-back disappears.
- **Ports.** A permutation of 8 rows exposes fewer lanes, one per row and port:
  - gl-rpo needs 2 input ports (13 slots) and 1 output port;
  - kb-rpo needs 4 input ports (25 slots) and 2 output ports. Its digest has `D = 9 > 8` elements, so two output ports expose two digest elements per row over a 5-row window.

  Each port adds 2 preprocessed columns, and each degree-2 port tuple adds a LogUp column.

| suite | height (committed) | main | preprocessed | LogUp columns | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|---:|---:|---:|---:|
| gl-rpo, today | 4096 (8192) | 70 | 45 | 4 | 502 452 | **178 470** | 100 597 |
| gl-rpo, A | 2048 (4096) | 58 | 47 | 5 | 459 827 | **166 734** | 94 365 |
| kb-rpo, today | 4096 (8192) | 87 | 64 | 5 | **468 085** | infeasible | **99 420** |
| kb-rpo, A | 2048 (4096) | 63 | 70 | 8 | **430 041** | 172 557 | **93 944** |

The regime winners are in bold. The degree-3 variants of A cost more and show what degree 4 buys:
- gl-rpo at degree 3: the in-row cube chains of both half-rounds, 48 columns. It gives 472 211 / 170 478 / 96 573 B.
- kb-rpo at degree 3: the state and the round output in-row, 48 columns. It gives 442 809 / 176 877 / 96 536 B.

- **Prover time.** Expected 40–50 % less prove time. Every committed matrix and every FRI layer has half the rows, and the proof hash over Merkle leaves and nodes dominates the prove time. The hash-AIR table shows ×1.8–2.0 prove time per doubling of the height on both RPO suites. The main rows are also narrower: −17 % on gl-rpo, −28 % on kb-rpo. Witness generation computes the same S-boxes, including the inverse roots. kb-rpo's round check cubes two width-24 vectors per row, but on half the rows. Verification gets one Merkle level fewer per path. Step 3 measures it.
- **Soundness and zero knowledge.** By the calculator:
  - The level stays at 128.00 bits in every regime, still bound by the hash term, with the same queries (123 / 33 / 17).
  - The smaller LDE helps the algebraic terms. kb-rpo conjectured needs 2 bits of batch grinding instead of 3. kb-rpo proven-JB becomes feasible at the 16-bit cap (35 queries; batch 16, commit 10, lookup 1).
  - The zero-knowledge total rises by 0.9 bit (kb-rpo proven-UDR 135.0 → 135.9; gl-rpo proven-JB 169.0 → 169.9), since `log2 L` falls by one. The salts and the masking budget pass.
  - Degree 4 changes nothing the calculator sees (above). The round relations are those of the native permutation, checked against it as today.
- **Implementation.** The largest option. Two commits, one per suite; either alone gives its suite's savings.
  - `pq-air`: new RPO layouts in `permutation.rs`, and in `hash.rs` the output as an expression and kb-rpo's round 0 inside `First` and `Absorb`. The standalone permutation AIR of the hash-cost benchmark needs its own input row for kb-rpo.
  - `pq-circuit`: several output ports in `layout.rs` and `air.rs`, the circuit digest, and the cost tables.
  - Spec AIR-layout text, §2.6 O6:
    - item 1 also counts output ports;
    - item 5 drops kb-rpo's `M⁻¹` and binds its round-0 constants;
    - the obligations are unchanged.
  - Tests that assert degree 3 move to 4 for the RPO suites (`air/tests/costs.rs`, `circuit/tests/{core,hash,gadgets,transfer,pol,poq}.rs`). The permutation-AIR negative tests that tamper the S-box cells are rewritten. The 2b negative tests that go through the hash-column accessors stay.
  - Goldens: `circuit_digest` of the three statements on both RPO suites (statement-ID version rule); the non-zero-knowledge `proof_bytes.rs` pins on the RPO suites; the hash-AIR and statement-AIR cost tables regenerated.
- **Dependencies.** None needed. It adds ports, which F then makes cheaper. On kb-rpo it conflicts with E: the folded round 0 needs the permutation input at degree 1. PoQ on kb-rpo has 2574 gate rows, so it stays at height 4096 under A (466 369 B in proven-UDR) unless C halves its gate rows (444 657 B). PoQ on gl-rpo has 1747 gate rows and halves with A.

### D. Compress the schedule's preprocessed columns

**The change.** Several preprocessed columns hold what a few selectors or a periodic column can hold:
- **The mask (`W` columns).** A permutation's mask is one of a few patterns: Jive lanes `0..2D`, or sponge rate lanes `D..D + k` for the block lengths `k` the schedule uses. Today's circuits use 4–6 lengths on gl-rpo and 4–7 on kb-rpo. The mask becomes `m_i = jive_row · [i < 2D] + Σ_k P_k · [D ≤ i < D + k]`, with one preprocessed selector `P_k` per block length present. `jive_row` already exists. The mask goes from 12 columns to at most 6 on gl-rpo, and from 24 to at most 7 on kb-rpo.
- **`Hold` is periodic.** It is 1 on every row of a permutation but its output row, padding included: the held cells are zero there.
- **`JiveDigest` is `jive_row` times the periodic output-row selector.** Its constraint goes from degree 2 to 3.
- **The byte table is a periodic column of period 256.** It enters the circuit digest with the other periodic columns.

These save 9 preprocessed columns on gl-rpo and 20 on kb-rpo for PoL; ZKTransfer uses fewer block lengths and saves 11 and 23. The other selectors do not compress: the initial capacity is `[n, tag(dst)]` over 5–9 distinct `(dst, n)` pairs per circuit, and selectors would not beat `D` columns.

| shape | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|
| kb-rpo, today → D | 468 085 → 456 309 / 457 845 | infeasible | 99 420 → 97 396 / 97 660 |
| gl-rpo, today → D | 502 452 → 491 364 / 493 380 | 178 470 → 175 302 / 175 878 | 100 597 → 98 837 / 99 157 |
| kb-rpo, A → A + D | 430 041 → 418 265 / 419 801 | 172 557 → 168 877 / 169 357 | 93 944 → 91 920 / 92 184 |
| gl-rpo, A → A + D | 459 827 → 448 739 / 450 755 | 166 734 → 163 566 / 164 142 | 94 365 → 92 605 / 92 925 |

(ZKTransfer / PoL.)

- **Prover time.** Negligible. The verifier key's commitment is narrower and a few preprocessed values are no longer opened.
- **Soundness and zero knowledge.** No change. The selectors stay preprocessed, fixed by the verifier key as the mask is today, and spec §2.6 O4 (a)–(d) holds through the same constraint 3, `(1 − m_i)·a_i = 0`. The pattern lengths become constraint constants and go into the circuit digest (spec §2.6 O6, item 6 of the circuit digest serialization). By the calculator, every figure is unchanged but the bytes. Preprocessed salts are public and carry no zero-knowledge term.
- **Implementation.** `pq-air` `hash.rs`: the mask, `Hold`, `JiveDigest` and the accessors the negative tests use. `pq-circuit` `layout.rs` and `air.rs`: the periodic byte table and the digest's item 6. It applies to all four suites, so the `circuit_digest` goldens of every statement and suite and the non-zero-knowledge `proof_bytes.rs` pins are bumped. The O4 negative tests stay.
- **Dependencies.** Independent, and it adds to A unchanged. A adds 6 preprocessed port columns on kb-rpo, and D removes more than that.

### F. Degree-1 port values (kb-rpo)

**The change.** Today a port reads `Σ_l sel_l · a_l`, a degree-2 value, so each port tuple sits alone in a LogUp fraction column. Each port can instead get one main column `v` with:
- `sel_l · (v − a_l) = 0` for every lane `l`;
- `(1 − Σ_l sel_l) · v = 0`.

The tuple `(id, v)` then has degree 1, and three tuples share a fraction column. Under A, kb-rpo's 6 ports cost 6 main columns and save 3 LogUp columns (8 → 5, the byte bus included). An extension column on KB⁵ is 5 base elements per query and point, a main column one.

| shape | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|
| kb-rpo, A + D → A + D + F | 418 265 → 413 477 / 415 013 | 168 877 → 167 257 / 167 737 | 91 920 → 90 948 / 91 212 |
| kb-rpo, today → F | 468 085 → 467 021 | infeasible | 99 420 → 99 204 |
| gl-rpo, A → A + F | 459 827 → 459 827 | 166 734 → 166 734 | 94 365 → 94 365 |

On GL³ an extension column is 3 base elements, and the trade nets zero bytes, so F is for kb-rpo.

- **Prover time.** Negligible. There is less extension arithmetic in the LogUp trace and a few more base columns.
- **Soundness and zero knowledge.** No change. `v` is fixed by the selected lane wherever the port can be on the bus, and it is a private main column, randomized and salted like the others.
- **Implementation.** `pq-circuit` `layout.rs` and `air.rs`, the port tests, and the kb-rpo goldens.
- **Dependencies.** It pays mainly with A, which gives kb-rpo 6 ports instead of 3.

### E. Share the absorbed cells of Jive and sponge (gl-rpo)

**The change.** Today the absorbed cells have one column per lane, `W` of them. A Jive permutation uses lanes `0..2D` and a sponge permutation lanes `D..W`. On gl-rpo, `R = 2D = 8`, so 8 columns can carry both, selected by `jive_row`. That saves 4 main columns, and the slots go from 13 to 9, still 2 input ports at 8 rows. On kb-rpo, `2D = 18 > R = 15` would save 6 columns. But A's folded round 0 needs the permutation input at degree 1, and the selection makes it degree 2, so E stays on gl-rpo.

| shape | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|
| gl-rpo, today → E | 502 452 → 498 324 | 178 470 → 177 222 | 100 597 → 99 861 |
| gl-rpo, A + D → A + D + E | 448 739 → 444 611 / 450 755 → 446 627 | 163 566 → 162 318 / 164 142 → 162 894 | 92 605 → 91 869 / 92 925 → 92 189 |

- **Prover time.** Negligible.
- **Soundness and zero knowledge.** No change, as long as the lane maps are right. O4 (a)–(d) and the Jive feed-forward read the remapped cells, and the selection is preprocessed.
- **Implementation.** `pq-air` `hash.rs`: constraints 1–4 and the Jive digest. `pq-circuit` `layout.rs`: slots. The gl-rpo goldens.
- **Dependencies.** gl-rpo only (conflicts with A on kb-rpo). It is small: it only helps proven-JB.

### A2. RPO: four rows per permutation (kb-rpo ZKTransfer)

**The change.** Two rounds per row with the folded round 0: one in-row round at degree 3 and one round across rows at degree 4. That takes kb-rpo to 4 rows per permutation and 48 permutation columns, with 7 input and 3 output ports. ZKTransfer's 876 hash rows then fit in height 1024. On gl-rpo the same step needs 72 permutation columns and 4 input ports, and it is larger than A (477 825 / 173 072 / 98 653 B), so it is left out.

| shape | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|
| kb-rpo ZKTransfer, A + D + F → A2 + D + F | 413 477 → 403 800 | 167 257 → 161 481 | 90 948 → 90 865 |
| kb-rpo PoL, A + D + F → A2 + C + D + F | 415 013 → 417 292 | 167 737 → 165 717 | 91 212 → 93 333 |

PoL's 1867 gate rows need C (two gate lanes) to fit in 1024, and the extra columns then cost more than the halving saves. kb-rpo ZKTransfer would win proven-JB, by 0.8 kB over gl-rpo with A, D and E.

- **Prover time.** About 40–50 % less again for ZKTransfer.
- **Soundness and zero knowledge.** As A (calculator: 128.00 bits, 34 queries in proven-JB).
- **Implementation.** On top of A: a second RPO layout for one statement, 10 ports, or one layout per statement. That is high complexity for −9.7 kB in proven-UDR on ZKTransfer only.
- **Dependencies.** It needs A, and C for PoL and PoQ. Not recommended now.

### C. Two gate lanes

**The change.** Each row carries two gates instead of one: 4 more main columns, 14 more preprocessed columns, and 2 more LogUp columns. The gate rows halve. That changes nothing for ZKTransfer and PoL under A, whose gate rows fit. It is the enabler for PoQ on kb-rpo under A, from 4096 to 2048: 466 369 → 444 657 B in proven-UDR. It is also what A2 needs for PoL.

### Beyond the AIR (not ranked)

One more tree could go, but not through the AIR. In the hiding PCS, the randomizer polynomial is committed in its own tree, right after the quotient chunks and before `ζ` (Plonky3's batch-STARK prover, quotient phase). Committing it in the quotient's tree would remove one multi-proof and one salt per query: an expected 38.8 kB in proven-UDR, 14.6 kB in proven-JB and 9.0 kB in conjectured at the shapes of A, about 9 % each. That is a change to Plonky3's prover, verifier and transcript layout (spec §1.5, §2.6 O6), not to the AIR, and the matrix runs an unpatched Plonky3. It is listed for scale only.

### Considered and set aside

- **Removing the LogUp bus.** It would save a whole input tree and its opened rows, more than the randomizer tree above. But every wire would need a hand-placed layout, a rewrite of the circuit compiler.
- **Removing the preprocessed matrix.** The schedule and the gate selectors are irregular; only the verifier key can fix them.
- **AIR degree 5 or more.** The quotient goes from 8 to 16 chunks in zero knowledge.
- **AIR degree 2.** The quotient would go to 4 chunks, but the LogUp packing budget would fall to 2, giving every interaction its own column.
- **Several Poseidon2 rounds per row.** Partial rounds are cheap to stack, since the state stays linear in the S-box outputs. But 8 full rounds of `W` S-boxes keep a Poseidon2 permutation wider than RPO's at the same rows. It would help prove time, not bytes against the RPO winners.
- **Folding the byte table into an existing column.** Its only committed cost is the `table` column, which D makes periodic. The multiplicity column and the byte bus remain.

## Capacity at equal proof size

`(MAX_INPUTS, MAX_OUTPUTS) = (4, 8)` is fixed by the logos-lips spec `zkTransfer(4, 8, 40)`, so any change here is a spec proposal. The slot counts are now circuit parameters (`TransferShape`, `transfer_circuit_for`) with `(4, 8)` as the default, and the default changes only if the spec does.

**Measured on the final shape.** The figures below are measured on the circuits after A, D and F, built at each `(I, O)`; C5's carry range is `[−O, −O + 2^w)`, `w = ⌈log2(I + O)⌉` (below). The hash part sets the height. Every RPO suite now has 8 rows per permutation and height 2048; the Poseidon2 suites keep 32 rows and 8192. In every case the height holds 256 permutations, as before A, so the permutation budget did not move. The gate budget halved, to 2048 on the RPO suites, and stays far above ZKTransfer's gate rows. D and F changed neither the permutations nor the gate rows. The permutations and gate rows are the same for Poseidon2 and RPO within a field.

**Permutations per input and output.**

| | gl-rpo, gl-p2 (`D = 4`, `R = 8`, `SE = 3`) | kb-rpo, kb-p2 (`D = 9`, `R = 15`, `SE = 6`) |
|---|---|---|
| per input | 45: `nf_key` 1, `pk` 1, `cm` 2 (14 elements), path 40, `nf` 1 | 46: `nf_key` 1, `pk` 1, `cm` 3 (31 elements), path 40, `nf` 1 |
| per output | 3: nonce compression 1, `cm'` 2 | 4: nonce compression 1, `cm'` 3 |
| nonce seed, `⌈(I·D + SE) / R⌉` | `I = 4`: 19 elements, 3; `I = 5`: 23, 3; `I = 6`: 27, 4 | `I = 4`: 42 elements, 3; `I = 5`: 51, 4 |
| `(4, 8)` | 207 of 256 (49 spare) | 219 of 256 (37 spare) |

**The largest shapes at the same height.** Inputs ≥ 4, outputs ≥ 8. The last column is the LogUp multiplicity budget `Σ count weight · 2h` at the zero-knowledge height `2h = 4096` (it must stay below `p`; the circuit build checks it), on gl-rpo and kb-rpo.

Goldilocks (gl-rpo, gl-p2):

| `(I, O)` | permutations | height (gl-rpo) | gate rows | C2 pairs | C5 carry range, bits | LogUp weight × 2h |
|---|---:|---:|---:|---:|---|---:|
| (4, 8) | 207 | 2048 | 360 | 6 | `[−8, 8)`, 4 | 1.27 · 10⁶ |
| (5, 8) | 252 | 2048 | 428 | 10 | `[−8, 8)`, 4 | 1.53 · 10⁶ |
| **(5, 9)** | 255 | 2048 | 448 | 10 | `[−9, 7)`, 4 | 1.60 · 10⁶ |
| (5, 10) | 258 | 4096 | 468 | 10 | | |
| (6, 8) | 298 | 4096 | 506 | 15 | | |
| **(4, 24)** | 255 | 2048 | 680 | 6 | `[−24, 8)`, 5 | 2.38 · 10⁶ |
| (4, 25) | 258 | 4096 | 700 | 6 | | |

KoalaBear (kb-rpo, kb-p2):

| `(I, O)` | permutations | height (kb-rpo) | gate rows | C2 pairs | C5 carry range, bits | LogUp weight × 2h |
|---|---:|---:|---:|---:|---|---:|
| (4, 8) | 219 | 2048 | 563 | 6 | `[−8, 8)`, 4 | 2.56 · 10⁶ (9.7 bits of margin) |
| (5, 8) | 266 | 4096 | 688 | 10 | | |
| (4, 16) | 251 | 2048 | 787 | 6 | `[−16, 16)`, 5 | 3.71 · 10⁶ |
| **(4, 17)** | 255 | 2048 | 814 | 6 | `[−17, 15)`, 5 | 3.85 · 10⁶ (9.1 bits of margin) |
| (4, 18) | 259 | 4096 | 843 | 6 | | |

- **Goldilocks.** Up to (5, 9), or up to (4, 24). One more input takes 45 of the 49 spare permutations and leaves room for one more output.
- **KoalaBear.** Up to (4, 17). An input costs 47 permutations at `I = 5`, the seed taking a fourth, which is more than the 37 spare.
- **C2.** The pairs grow as `I(I − 1)/2`, each one distinctness gadget of gate rows.
- **C5.**
  - Each column's honest carry lies in `[−O, I − 1]`. The circuit now enforces `[−O, −O + 2^w)` with `w = ⌈log2(I + O)⌉`: at `(4, 8)` exactly the former `[−8, 7]` (the default circuit is unchanged), at `O ≥ 9` the wider range the honest carries need. It costs the same rows up to `w = 8`, i.e. `I + O ≤ 256`.
  - The column bound: the two sides of a column differ by less than `(3(I + O) + 3) · 2^b`, asserted when the circuit is built. That is under `2^39` on Goldilocks (`b = 32`) and under `2^23` on KoalaBear (`b = 16`) for every shape above, far below `p`.
- **LogUp.** The KoalaBear multiplicity budget keeps at least 9 bits of margin at the largest shape.
- **Tests.** An honest instance with every slot active passes the constraint and bus checks at the largest shape of each field in every suite, at the spec shape's height; one more output doubles the height. One non-default instance per field, (5, 9) on gl-rpo GL³ and (4, 17) on kb-rpo KB⁵, is proven in zero knowledge and verified with a key rebuilt from the circuit.

**Against the next-lower power of two.** Height 1024 under A holds 128 permutations. `(4, 8)` needs 207 or 219, so no shape with at least 4 inputs reaches it. The largest that fit, measured, are (2, 12) on Goldilocks (128 permutations, 334 gate rows) and (2, 8) on KoalaBear (126, 371): a spec change in the other direction. At the same columns, that height would save (the memo's estimate, on A's columns before D and F):

| suite | proven-UDR | proven-JB | conjectured |
|---|---:|---:|---:|
| gl-rpo, A at 2048 → 1024 | 459 827 → 430 449 (−29.4 kB) | 166 734 → 158 816 (−7.9 kB) | 94 365 → 90 285 (−4.1 kB) |
| kb-rpo, A at 2048 → 1024 | 430 041 → 398 712 (−31.3 kB) | 172 557 → 159 597 (−13.0 kB) | 93 944 → 89 593 (−4.4 kB) |

So the choice at fixed bytes is between two moves:
- **More capacity:** +1 input and +1 output, or +16 outputs, on Goldilocks; +9 outputs on KoalaBear.
- **Fewer inputs and smaller proofs:** at most 2 inputs, for 4–7 % fewer bytes.

A2 is the only way to height 1024 at `(4, 8)`. Its 4 rows per permutation keep the same 256-permutation budget, so (4, 17) on KoalaBear would fit there too, its 814 gate rows under 1024.

## Recommendation

The top 3, by bytes saved at the winning shapes and by risk:

1. **A, RPO one round per row at degree 4.** It is the only option that halves the height. That saves 38.0 kB in proven-UDR, 11.7 kB in proven-JB and 5.5 kB in conjectured, and should cut prove time by 40–50 %. Degree 4 is free in zero knowledge, so it costs nothing the calculator sees. It also makes kb-rpo KB⁵ feasible in proven-JB at the 16-bit grinding cap. It is the riskiest change, in the core permutation and hash AIRs, so implement it as two commits, kb-rpo first: kb-rpo wins proven-UDR and conjectured, gl-rpo proven-JB.
2. **D, compress the schedule's preprocessed columns.** It saves another 10.2–11.8 kB in proven-UDR, 2.6–3.2 kB in proven-JB and 1.8–2.0 kB in conjectured. The risk is low and it is independent of A. It applies to every suite.
3. **F, degree-1 port values on kb-rpo.** It saves another 4.8 kB in proven-UDR and 1.0 kB in conjectured. The risk is low. It recovers most of the LogUp columns A's extra ports cost on kb-rpo.

Together they cut 53–55 kB (11–12 %) in proven-UDR, 14.3–14.9 kB (8 %) in proven-JB and 8.2–8.5 kB (8 %) in conjectured. E would add 1.2 kB in proven-JB on gl-rpo and is the next candidate. If A is counted as two options, one per suite, D completes the three and F moves to fourth. A2 and C are not worth their complexity for ZKTransfer and PoL now, and the randomizer-tree merge, though larger than D, F and E, needs a patched Plonky3.
