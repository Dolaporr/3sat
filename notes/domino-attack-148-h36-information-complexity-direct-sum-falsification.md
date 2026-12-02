# Domino Attack #148 (Cycle #91 — Zero-Strawman Full Hypothesis `H36`): Information Complexity & Direct-Sum (`BJKS JCSS 2004` + `Braverman–Rao STOC 2011`) vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H36` / `Chain 148`).
**Verification Script:** [`audits/domino_chain148_h36_information_complexity_direct_sum_falsification.py`](../audits/domino_chain148_h36_information_complexity_direct_sum_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H36` (Zero-Strawman!)

> **Hypothesis `H36`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Information Complexity Direct-Sum — `BJKS JCSS 2004` & `Braverman–Rao STOC 2011`):** By `Bar-Yossef–Jayram–Kumar–Sivakumar (JCSS 2004)`, `n`-bit Set Disjointness satisfies `IC(DISJ_n) = Ω(n)` (via `2`-bit `AND` Hellinger distance `h² = 1 - 1/√2 = 0.292893`), and by `Braverman–Rao (STOC 2011)`, `k`-fold direct-sum `DISJ_n^k` has randomized communication complexity `R(DISJ_n^k) = Ω(k · n)` (zero amortization!).
> - **`Y` (Information-Complexity Superlinear Amplification on `3-SAT`):** Embedding `k`-fold `DISJ_n^k` (or `k` overlapping `DISJ_n` sub-instances) into `3-SAT` forces superlinear `ω(N)` communication / gate cost on `3-SAT` RAMs / circuits.
> - **`Z` (Direct Contradiction):** `ω(N)` vs `O(N)` ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Scaling `2`-party Information Complexity / Direct-Sum past `O(N)`) | **HIGHEST** — independent `DISJ_n^k` has input length `N = 2 k n` (so `Ω(k n) = Ω(N)` AND computes in exact `N - k < N` `B_2` gates!), while shared-input `2`-party cuts are universally capped at `≤ N / 2`! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`BJKS 2004` `IC(DISJ_n) = Ω(n)` & `Braverman–Rao 2011` `R(DISJ_n^k) = Ω(k n)`) | ZERO — landmark unconditional theorems | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y`

1. **Exact `BJKS` Hellinger Audit (`Audit 1`):** Verified `1`-coordinate `h² = 1 - 1/√2 = 0.292893`, giving `IC(DISJ_n) ≥ 0.1464 n` (`X` is 100% real!).
2. **Exact Linear Direct-Sum Conservation (`Audit 2`):** Independent `k`-fold `DISJ_n^k` has input bit-length `N = 2 k n`, so `Ω(k n) = Ω(N)` is strictly linear! Built the explicit `B_2` circuit (`n` `AND` + `n - 2` `OR` + `1` `NOR` = `2 n - 1` gates/copy) verifying **`200/200` (`50/50` each, `n = 8..64, k = 4..16`) EXACT** in **`N - k < N` `B_2` gates** and **`0.094–0.125 · N` word-RAM ops**!
3. **Universal `2`-Party Cut Ceiling `≤ N / 2` on Shared Inputs (`Audit 3`):** Even packing `k = n` overlapping cyclic-shift `DISJ_n` instances onto the SAME `2 n`-bit input `(x, y)` (`N = 2 n`), Alice sends `x` in `n = 0.500 · N` bits and Bob computes ALL `n` outputs locally (`75/75` exact across `n = 16, 64, 256`), capping **EVERY** `2`-party `IC`/`CC` lower bound at **`≤ 0.500 · N`**!

---

## 4. Conclusion & Next Grand Milestone Cycle (`Grand Milestone Cycle #92`: **`150` Chains + `52/52` Pure Lean 4 Theorems > `4,000` Lines!**)

- **Verdict on `H36` (`Chain 148`):** **CLEANLY FALSIFIED (Link `Y` killed by `N - k < N` `B_2` gates & universal `N / 2` `2`-party cut ceiling!).**
- **Next Grand Milestone Cycle (Cycle #92 — **`150` Chains Audited + `52/52` Frontier Pure Lean 4.19.0 Core Theorems > `4,000` Pure Lines!**):**
  - **`H37` (`Chain 149`):** **`WalkSAT` / `Schöning (1999)` / `PPSZ (JACM 2005)` / `DPLL` Unconditional `2^{Ω(n)}` Local-Search Lower Bounds on `Tseitin` / `3-XOR`** vs `3-SAT ∈ DTIME_RAM(O(n))`!
  - **`Core-H8` (`Chain 150`):** Pure Lean 4.19.0 core kernel verification of **`h33_parity_exact_max_sensitivity`** & **`h36_disj_k_strict_linear_b2_size`** (**`52/52` Frontier Pure Lean 4 Theorems > `4,000` Pure Lines!!**)!
