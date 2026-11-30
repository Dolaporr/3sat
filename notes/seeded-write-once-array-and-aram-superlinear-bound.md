# Batch 137 — Seeded 3-Wise Write-Once Array, Exact Barrett Reduction, Width Bookkeeping, & Consequence (A): `A_RAM ∉ DTIME_RAM[o(N log log N)]`

**Date:** 30 November 2026 (Wave 21, Moonshot #2)  
**Lean proof:** [`lean/SeededWriteOnceArrayAndAramSuperlinearBound.lean`](../lean/SeededWriteOnceArrayAndAramSuperlinearBound.lean) (pure Lean 4.19.0 core, zero imports / `sorry` / `admit` / `axiom` / warnings)  
**Executable audit:** [`audits/seeded_write_once_array_and_aram_superlinear_audit.py`](../audits/seeded_write_once_array_and_aram_superlinear_audit.py)

---

## 1. Closing the Remaining Gaps of the Unconditional Superlinear Deterministic RAM Chain

Together with **Batch 136** ([`notes/dymond-tompa-pebbling-and-named-writer-game.md`](dymond-tompa-pebbling-and-named-writer-game.md)), which kernel-verified the Paul–Tarjan–Celoni recurrence, Dymond–Tompa `O(m / log m)` 2-person pebbling on arbitrary in-degree-2 DAGs, and the Named-Writer Truth-Claim Game, **Batch 137** formalizes and kernel-verifies the remaining pillars of [`notes/ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) — including the **explicit width bookkeeping** that §6 & §11 previously marked as *"not yet written"*:

1. **Exact Division-Free Barrett Modular Reduction (§4)** — zero runtime division, exact `z % p` in 2 conditional subtractions;
2. **Exact 3-Wise Independence of `h(x) = (a·x² + b·x + c) mod p` (§3)** — constructive prime-field inverse, Lagrange interpolation, Vandermonde uniqueness, exact seed counts, and `κ² = 4` 3-point bucket collision bound;
3. **Seed-Independent Write-Once Legality & Correctness + Exact `75·n·(L+1)` Probe Constants (§1–§3)** — injective clock-region addressing and universal newest-wins composite-key correctness for EVERY seed (good or bad!);
4. **Consequence (A) Explicit Width Bookkeeping (`Limb6` + Depth-6 Sparse Radix Trie) & Unconditional Superlinear Separation `A_RAM ∉ DTIME_RAM[o(N · log log N)]` (§6)**!

---

## 2. Kernel-Verified Theorems

All theorems live in namespace `SeededWriteOnceArrayAndAramSuperlinearBound`:

### A. Exact Division-Free Barrett Modular Reduction
- `barrett_qhat_mul_le` — `qhat * p ≤ z` (zero underflow).
- `barrett_rem_lt_three_p` — `z < (qhat + 3) * p` (pure-`Nat` proof, zero reals/floats).
- `barrett_exact_mod` — for all `k ≥ 1`, `2^(k-1) < p < 2^k`, `ρ = ⌊2^(2k)/p⌋`, and `z < p²`, `barrettMod k p ρ z = z % p`.

### B. 3-Wise Quadratic Hash Uniformity & `κ² = 4` Bucket Collision Bound
- `primeMod_exists_inv` — constructive modular inverse over any prime `p` via pure-`Nat` injective-on-`[0, p)` pigeonhole (`inj_range_surjective`).
- `quadHash_exists_interpolation` & `quadHash_unique_interpolation` — constructive Lagrange interpolation & 3-point Vandermonde uniqueness over `Z_p`.
- `quadHash_count_triples_eq_one` — exact seed count `= 1` out of `p³` for every target triple `(v0, v1, v2)` on pairwise distinct `x, y, z < p`.
- `bucket_prob_kappa2` — `Pr[bucket_e(r) = t] ≤ 2 / 2^e` (`κ = 2`).
- `three_point_bucket_count_le` — exact 3-point collision bound `count * 2^ec * 2^ef ≤ 4 * p³` (`κ² = 4`).

### C. Write-Once Legality, Universal Seed-Independent Correctness, & `75·n·(L+1)` Cost
- `wAddr_injective` — distinct `(kind, level, slot)` tuples always map to distinct work-memory addresses for EVERY seed.
- `runLookup_eq_rawLookup`, `rawLookup_mergeRuns`, & `multiRead_merge_invariant` — for EVERY deterministic hash `h : Nat → Nat` (even a constant or broken hash from a bad seed), composite-key `(h'(x), x)` sorted runs + newest-wins merges agree identically with reference array semantics.
- `seeded_array_total_cost_75_bound` — verifies the exact `κ = 2` probe constants (`≤ 19` non-stopping level, `= 10` stopping run, `= 54` merge cost per unit, total `≤ 75 · n · (L + 1)`).

### D. Consequence (A): Width Bookkeeping (`Limb6` + `RadixTrie`) & `A_RAM ∉ DTIME_RAM[o(N · log log N)]`
- `nativeWidth_quad_le_three_mul` — for `n ≥ max 4 C`, `w(C · n²) ≤ 3 · w(n)`, so every `w(N)`-bit guest word fits in **6 half-word limbs** of host width `w(n)`.
- `encode6_val_exact`, `limb6Add_exact`, & `limb6MulLow_exact` — exact base-`R` 6-limb encoding, carry-propagating addition, and 21-product schoolbook low multiplication mod `R⁶` in `O(1)` host steps.
- `trieSet_correct_and_bounded` — exact depth-6 sparse radix trie (`≤ 6` hops per load/store, `≤ 2 + 5·t` allocated nodes after `t` writes, exact read/write isolation across all `a ≠ b < R⁶`), fitting in `2^(w_E)` zero-initialized host words whenever `2 + 5·t ≤ 2^(w_E / 2) = (n+2)^6`.
- `det_diagonal_separation` — constructive deterministic diagonalization (`J ∈ DTIME_RAM[O(n²)] \ DTIME_RAM[n²]`).
- `loglog_quad_le_two_mul` — pure-`Nat` doubly-logarithmic stability (`log₂(log₂(C · n²)) ≤ 2 · log₂(log₂ n)` for `n ≥ 16, C ≤ n`).
- `consequence_A_aram_superlinear_lb` — **Consequence (A)**: no deterministic native-band RAM program decides `A_RAM` in `o(N · log log N)` word steps (`ATIME^word_RAM[O(N)] ⊄ DTIME_RAM[o(N log log N)]`).
- `sample_seeded_array_and_width_bookkeeping_verified` — kernel-verified concrete witnesses (`decide`).

---

## 3. Honest Scope Note

This closes the formal core of the **non-relativizing, non-algebrizing unconditional superlinear deterministic RAM separation** `A_RAM ∉ DTIME_RAM[o(N log log N)]`. As noted in [`ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) §8–§9, this separates **unbounded-alternation word-priced alternating RAM time** from deterministic RAM time; it does **not** yet separate `3-SAT` or `NTIME_RAM[n]` from `DTIME_RAM[n]`, which is why Batches 138–139 directly attack **Route A** (cross-characteristic rank & RAM→exact-network threshold) and **Route B/C** (Alternation Dichotomy Lemma 3 + FLMV/Williams time-space band).
