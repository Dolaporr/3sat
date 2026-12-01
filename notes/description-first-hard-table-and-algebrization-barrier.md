# Batch 152: Route B Hard-Table Opponent Barrier against Description-First Games & Multilinear-Extension Algebrization Barrier (c)

- **Lean proof:** [DescriptionFirstHardTableAndAlgebrizationBarrier.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/DescriptionFirstHardTableAndAlgebrizationBarrier.lean) (`909` lines, pure Lean 4.19.0 core, zero imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, zero warnings)
- **Independent audit:** [description_first_and_algebrization_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/description_first_and_algebrization_audit.py) (ALL 4 CHECKS PASSED)
- **Wave / Campaign Position:** Wave 24 Unrestricted-RAM Moonshot #2 (Batch 152 of 155) — Route B Hard-Table & Algebrization Barrier (c) Front

---

## 1. Strategic Motivation

Two structural walls tightly constrain Route B's alternating-speedup approach to superlinear `3-SAT` time:

1. **Hard-table opponent wall against description-first games** ([description-first-games-fail-on-one-hard-table-opponent.md](description-first-games-fail-on-one-hard-table-opponent.md)): Inside a reductio from `H_SAT^k` (`SAT ∈ DTIME_RAM(O(N^k))`), **one single opponent prefix `p*`** defeats **EVERY** description-first `j`-block alternating game (`j ≥ 2`) with a deterministic word decoder, forcing `E · L^4 + d · L^6 ≥ ε · t` at `k = 1` (and `E + d ≥ t / C` under the native solver `H_U`) — matching the refined 2-block driver budgets with **zero slack** and beating every `j ≥ 3` budget by `L^{3j - 6}`.
2. **Multilinear-Extension Algebrization Barrier (c)** ([what-any-proof-of-superlinear-sat-time-must-get-past.md](what-any-proof-of-superlinear-sat-time-must-get-past.md) §2(c), [multilinear-oracle-clock.md](multilinear-oracle-clock.md)): Even when an alternating packed-buffer RAM is granted access to **BOTH** a Boolean oracle `A` AND its canonical multilinear extension `Ã` over every finite field `F_p`, a single planted unary bit at `1^K` (`K = n² · w`) separates `DTIME^A_word[n²]` from `ATIME^{A,Ã}_word[o(n²)]` — proving that any Route B alternating speedup of `DTIME[n²]` MUST be **non-algebrizing** in the packed-buffer interface!

Batch 152 machine-verifies **both** barriers — plus a 100% constructive multi-address upgrade of `TouchPredecessors.lean` (removing `import Std` and `Classical.byContradiction`) — in pure Lean 4.19.0 core!

---

## 2. Main Machine-Verified Theorems

### 2.1 Constructive Multi-Address Touch-Predecessor Authentication (`O(1)`-Row Locality)
- `consecutive_constructive`: 100% constructive (zero `Classical`) proof that `key i ≤ i` + injectivity forces `key i = i`.
- **`multi_addr_touch_predecessor_sound` & `trace_defect_has_local_witness` (Main Theorems 1A–1B):** For ANY multi-address deterministic RAM trace `(rows : Nat → TraceRow Word)` with `T` steps, if every single row satisfies its backward-link + transition check (`RowLocallyValid`) AND no two rows collide on `(addr, predCode)` (`PairNoCollision`), then EVERY row's `valBefore` and `valAfter` equal the EXACT true multi-address memory state `trueMemAt`. Contrapositively, **ANY** trace defect has a witness of at most **2 rows**!

### 2.2 Description-First Hard-Table Opponent Exclusion (`k ≥ 1`, `j ≥ 2`)
- **`description_first_exact_exponent_match` (Main Theorem 2A):** Proves for **EVERY `k ≥ 1`** and **EVERY compiler exponent `cComp`** that:
  - `hardTableAdviceThresh k cComp = refinedTwoBlockBBudget k cComp` (`s* = b_budget`, zero slack!),
  - `hardTableWordThresh k cComp = refinedTwoBlockSBudget k cComp` (`d* = s_budget`, zero slack!),
  - `d* - s* = cComp - 1` and `d_bit* - d* = 1`.
- `description_first_j_block_exclusion_k1`: at `k = 1, cComp = 3`, proves `b`-budget `= 3j - 2`, `s`-budget `= 3j`, and exact exclusion margins `3(j - 2)` for ALL `j ≥ 2`.
- `hard_table_diagonal_contradiction` & `hard_table_sat_and_native_bounds` (**Main Theorem 2B**): formalizes `V`'s diagonal contradiction yielding `t < C2 · C1 · (s · L^4 + q · L^6)` (and native `s + q ≥ t / C`).
- `open_corners_exact_windows`: certifies the exact remaining windows for 1-block games (`L^3`) and bit-only decoders (`L^1`).

### 2.3 Multilinear-Extension Algebrization Barrier (c)
- **`mleInt_agrees_on_bool_cube` & `mleModP_agrees_on_bool_cube` (Main Theorem 3A):** Exact agreement of the canonical multilinear extension `mleModP p n f` on ALL `2^n` Boolean inputs over EVERY modulus `p`.
- **`mleInt_isMultilinear` & `multilinear_unique` (Main Theorem 3B):** `mleInt n f` is affine-linear in every coordinate, and ANY two multilinear functions agreeing on `{0, 1}^n` are identical everywhere!
- **`eqBasis_allOnes_eq_prod`, `mleInt_planted_allOnes_invariant`, & `packed_buffer_algebrization_separation` (Main Theorem 3C):** Proves constructively via pigeonhole (`exists_zero_coord_in_packed_buffer`) that whenever a `T`-step alternating branch writes `≤ n + c · T · w < K` bit coordinates, EVERY `K`-coordinate packed buffer contains at least one zero coordinate `buf[i*] = 0`, annihilating `eqBasis K (2^K - 1) buf = 0` and leaving **ALL** multilinear-extension queries `Ã` identically invariant under planting ANY delta `Δ` at `1^K` — machine-verifying **`DTIME^A_word[n²] ⊄ ATIME^{A,Ã}_word[o(n²)]`**!
- `sample_hard_table_and_algebrization_verified`: live `decide`-verified witness for `k = 1, 2, 3` tables and `F_5` MLE invariance.

---

## 3. Honest Assessment & Strategic Consequence

- **What this rules out cleanly:**
  1. Any Route B alternating speedup whose proof algebrizes to the packed contiguous-buffer `(A, Ã)` interface (Barrier (c));
  2. Any Route B `j`-block (`j ≥ 2`) alternating game whose first block commits a word-decodable memory description (eliminated by one fixed hard-table opponent `p*`!).
- **What remains open for Route B:** Non-description first blocks (recursive / Dymond–Tompa-like games that never materialize a full snapshot), 1-block games in `[t/L^6, t/L^3]`, bit-only decoders (`L^1` window), and genuinely non-algebrizing fixed-ISA compilation tricks.
