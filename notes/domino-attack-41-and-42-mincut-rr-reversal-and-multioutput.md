# Domino Attack #41 & #42 (Cycle #18 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Razborov–Rudich Reversal Fano/Packing Wall (`MC-5`) & Multi-Output `μ_AND` Reduction-Back (`MC-6`)

**Audit script:** [`audits/domino_chain41_and_42_mincut_attack.py`](../audits/domino_chain41_and_42_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 41` / `MC-5`):** Exploit `3-SAT ∈ DTIME_RAM(O(n))` itself (`P = NP` destroys ALL PRFs and gives an `O(M log⁶ M)` `P`-natural property / `MCSP` + `O(s² log s)` Occam PAC learner) via **CIKK (2016) / Fortnow–Klivans (2009) / Oliveira–Santhanam (2018)** learning-to-lower-bounds to force a self-destructing contradiction with `DTIME_RAM(T) ⊆ SIZE(O(T log⁴ T))`!
- **Min-Cut Target #2 (`Chain 42` / `MC-6`):** Escape `MC-3`'s single-output `N - 1` `μ_AND` ceiling via **multi-output** `F_inv(e, b) = (I + E(e))^{-1} b` or **direct-sum `3-SAT^K`** against unrestricted-workspace `DTIME_RAM(O(n))`!

---

## 1. Chain 41 (`MC-5`) — Unconditional Fano / Packing Obstruction to Razborov–Rudich Reversal

1. **What `3-SAT ∈ DTIME_RAM(O(n))` Supplies:**
   - Using Cycle #16's `Σ_2` circuit-verification reduction (`∃ C ∀ y ∈ [M], C(y) = Y[y]`), `MCSP(Y, S)` for ANY $S \le M / (4 \log M)$ is solvable in **`DTIME_RAM(O(M log⁶ M))`** — an almost-Lupanov-tight `P`-natural property against `SIZE(M / (4 log M))`!
   - Both CIKK (2016) (NW reconstruction) and Occam's Razor (`O(s² log s)`) yield `poly(s)`-time membership-query PAC learners for `SIZE(s)`.
2. **Why Learning-to-Lower-Bounds Unconditionally Fails to Close the Loop:**
   - Fortnow–Klivans (2009) / Oliveira–Santhanam (2018) turns a `T_learn`-time learner for `SIZE(s)` into a diagonalizer $D \in \mathrm{DTIME}(O(T_{\mathrm{learn}})) \setminus \mathrm{SIZE}(s)$.
   - To contradict `DTIME_RAM(T) ⊆ SIZE(O(T log⁴ T))`, the learner MUST satisfy:
     $$T_{\mathrm{learn}}(n) = o\!\left(\frac{s(n)}{\log^4 s(n)}\right).$$
   - **Unconditional Packing Lower Bound:** Construct an explicit `O(s)`-gate mux tree indexing a rate-`1/4` linear ECC `[4 k, k, ≥ k]` (verified explicitly for `k = 4`: `2^4` functions in `≤ 32` gates, min rel dist `0.250`; `k = 8`: `2^8` functions in `≤ 64` gates, min rel dist `0.281`). This gives $2^{s/8}$ Boolean functions in `SIZE(s)` at pairwise Hamming distance $\ge 1/4$.
   - By **Fano's Inequality / Packing**, EVERY adaptive randomized membership-query PAC learner (even with `P = NP`!) MUST make $Q \ge s / 8$ queries $\implies T_{\mathrm{learn}} \ge s / 8$, unconditionally missing the required $o(s / \log^4 s)$ by at least **`Ω(log⁴ s)`** (`8,192×` at `n = 2^{16}`, `3.36 × 10^7×` at `n = 2^{128}`)!

---

## 2. Chain 42 (`MC-6`) — Multi-Output `μ_AND` & Direct-Sum `3-SAT^K` Reduction-Back Theorem

1. **Exact Multi-Output Affine-Quotient Span Bound:**
   - For any $K$-output map $F = (f_1, \dots, f_K)$, $\mu_{\mathrm{AND}}(F) \ge \dim_{\mathbb{F}_2}(\mathrm{span}\{f_1 \bmod L, \dots, f_K \bmod L\})$.
   - Verified on cyclic `F_inv(e, b) = (I + E(e))^{-1} b`: achieves full rank `3/3` (`M = 3`) and `4/4` (`M = 4`) — yet `dim(span mod L)` is **ALWAYS `≤ K`** (`≤ 1` `AND` gate per output!).
2. **Downstream Reduction-Back-to-Single-Output:**
   - Because `3-SAT` is a **1-bit decision oracle**:
     - **Shared-input `K` outputs** (e.g. `F_inv(e, b)` on `4 M` bits): `3-SAT ∈ O(n)` only implies `O(K · M log⁵ M)` gates (`O(M² log⁵ M)` for `K = M`, whereas Wiedemann already achieves `O(M²)` `AND` gates!).
     - **Disjoint-input `3-SAT^K`** (`N = K m` bits, `K` outputs): `3-SAT ∈ O(n)` implies `O(K · m log⁴(K m))` gates, requiring **`ω(m log⁴(K m))` gates PER OUTPUT** (strictly harder than single-output `ω(m log⁴ m)`!).
   - Thus multi-output `μ_AND` cannot bypass the single-output superlinear circuit barrier.

---

## 3. Next Top-Down Min-Cut Targets (Cycle #19 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 43 (`MC-7` — Closing or Tipping the Surviving `(2^n/(4 n^8), o(2^n/n))` Sliver of `MC-1` via `K^t`-Hard Witnesses + `Σ_2` Schwartz–Zippel!):** Test whether 1-call `coNP` `K^t`-hard witnesses (`K^t(w) > M - 10`, only `n^3` logs!) + Cycle #1 `Σ_2`-SZ (`O(T log T log log T)`) either tip `MC-1` or slam the Easy-Witness window shut to `(2^n / n^4, o(2^n / n))`!
- **Chain 44 (`MC-8` — White-Box Word-RAM Local Information Flow & Cell-Probe Lifting on Unrestricted-Workspace `3-SAT`!):** Attack the ONLY remaining unexploited non-algebrizing primitive (Primitive #6: White-Box Word-RAM semantics, fan-in `2` per step, `w = O(log n)`-bit words) via **Larsen / Pătraşcu cell-probe & information-flow bottlenecks** on one-shot `3-SAT` (`f_G` / `OV` / `Perm`)!
