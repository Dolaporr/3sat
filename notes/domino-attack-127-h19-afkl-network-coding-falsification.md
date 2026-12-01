# Domino Attack #127 (Cycle #74 — Zero-Strawman Full Hypothesis `H19`): Afshani–Freksen–Kamma–Larsen (`STOC 2019`) Network Coding Conjecture (`Li–Li 2004`) vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H19` / `Chain 127`).
**Verification Script:** [`audits/domino_chain127_h19_afkl_network_coding_falsification.py`](../audits/domino_chain127_h19_afkl_network_coding_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H19` (Zero-Strawman!)

> **Hypothesis `H19`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (`Li–Li 2004` Network Coding Conjecture + `AFKL STOC 2019`):** Assuming the `Li–Li (2004)` Undirected Network Coding Conjecture (`k`-pair multicast rate in any undirected capacitated graph is upper-bounded by fractional multicommodity flow), Afshani–Freksen–Kamma–Larsen (`STOC 2019`) proves that ANY **unrestricted** fan-in-2 Boolean circuit computing `k`-pair routing / `n`-bit cyclic shift `Shift_n` / `n`-bit multiplication `Mult_n` requires **`Ω(n log n)` gates** (cleanly bypassing Razborov–Rudich natural proofs!).
> - **`Y` (Scaling Network-Coding Flow Bounds to `3-SAT`):** Either:
>   - **`(Y1)` (Circuit Push Past `Ω(n log⁴ n)`):** Multi-output `k`-pair network-coding routing (e.g., `n`-output `Search-3-SAT` / witness verification) scales `AFKL`'s lower bound from `Ω(n log n)` past **`ω(n log⁴ n)`** on unrestricted `B_2` circuits, **OR**
>   - **`(Y2)` (Direct Word-RAM `O(n)` Contradiction):** Applying `Li–Li` network coding directly to the `O(n)`-step logarithmic-word RAM execution DAG `G_mem` yields a superlinear `ω(n)` word-RAM lower bound.
> - **`Z` (Direct Contradiction):** Either `(Y1)` contradicts `3-SAT ∈ SIZE(O(n log⁴ n))` (from `3-SAT ∈ DTIME_RAM(O(n))`), or `(Y2)` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y` (`Y1 ∨ Y2`)** (Scaling `Li–Li` network coding past `O(n log n)` circuits OR past `O(n)` word-RAM steps) | **HIGHEST** — single-output `3-SAT` caps flow at `1` bit; Beneš networks cap ALL `n`-in/`n`-out multicommodity flow at `4 n log₂ n` `B_2` gates; and `w = Θ(log n)`-bit word-RAM edges cancel `log n` identically! | **FALSIFIED (4 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`Li–Li 2004` ⇒ `AFKL STOC 2019` `Ω(n log n)` unrestricted `B_2` circuit LB) | CONDITIONAL (open `Li–Li 2004` conjecture, but `AFKL`'s reduction is 100% TRUE — and `Y` dies even granting `Li–Li` for free!) | **GRANTED (CONDITIONAL)** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — purely deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (4 Independent Exact Obstructions)

### Obstruction 1 (Kills `Y1` for Decision `3-SAT`): Single-Output `k = 1` Flow Collapse

For **any** single-output Boolean decision function `f: {0, 1}^n → {0, 1}` (including Decision `3-SAT`), there is a single output terminal carrying at most **`H(f(X)) ≤ 1.000000` bit** of entropy. Consequently, the total recoverable mutual information across any embedded `k`-pair routing instance satisfies `∑_{i=1}^k I(X_i ; Y_out) ≤ H(f(X)) ≤ 1` bit, collapsing ANY `Li–Li` / `AFKL` multicommodity-flow lower bound on Decision `3-SAT` to **`O(1)`**!

### Obstruction 2 (Kills `Y1` for *EVERY* `n`-Input `n`-Output Function!): Exact `4 n log₂ n - 2 n` Programmable Beneš `B_2` Ceiling (`Θ(log³ n)` Below `SIZE(n log⁴ n)`)

Even for arbitrary `n`-input, `n`-output multi-output functions `F: {0, 1}^n → {0, 1}^n` (such as `Search-3-SAT` or `NEXPTIME`-hard permutations!):
1. **Exact `4`-Gate `B_2` `2×2` Programmable Crossbar Switch:**
   `d = x_0 ⊕ x_1`, `m = sel ∧ d`, `y_0 = x_0 ⊕ m`, `y_1 = x_1 ⊕ m` realizes `(sel ? x_1 : x_0, sel ? x_0 : x_1)` in **EXACTLY `4` fan-in-2 `B_2` gates** (`8/8` truth-table exact!).
2. **Full Recursive Programmable Beneš Network (`B_n`, `n = 2^d`):**
   Contains `(n/2) · (2 log₂ n - 1)` `2×2` switches = **EXACTLY `4 n log₂ n - 2 n` `B_2` gates**, and routes **EVERY bijection `π ∈ S_n`** simultaneously via edge-disjoint paths (and by Birkhoff–von Neumann, EVERY fractional unit-rate `n`-source, `n`-sink multicommodity flow decomposes into a convex combination of sub-permutations routed through the exact same `O(n log n)`-edge Beneš graph!).
3. **Constructive Verification (`audits/domino_chain127_h19_afkl_network_coding_falsification.py`):**
   Implemented the exact recursive 2-coloring Beneš router + exact `B_2` circuit evaluator and verified **`200/200` (`100.0%`) exact permutation routing** across `n ∈ {8, 16, 32, 64}` (`50` permutations each, including bit-reversal & cyclic shifts) in exact gate counts `80, 224, 576, 1408 = 4 n log₂ n - 2 n`.
4. **Irreducible `Θ(log³ n)` Gap Below `SIZE(n log⁴ n)`:**
   - `n = 2^{12}`: `S_{3SAT} / S_Benes = 450.8×`
   - `n = 2^{16}`: `S_{3SAT} / S_Benes = 1,057.0×`
   - `n = 2^{20}`: `S_{3SAT} / S_Benes = 2,051.3×`
   - `n = 2^{32}`: `S_{3SAT} / S_Benes = 8,322.0×`

### Obstruction 3 (Kills `Y2` on `O(log n)`-Word RAM): Exact `w`-Bit Edge-Capacity Cancellation (`T · w ≥ Ω(n log n) ⇒ T ≥ Ω(n)`)

In a `T`-step `w = Θ(log n)`-bit Word-RAM execution DAG `G_mem`, every register/memory edge carries a **full `w`-bit word** (`c(e) = w = Θ(log n)` bits), so the total edge capacity of `G_mem` is `Θ(T · w) = Θ(T · log n)` bits. Plugging `AFKL`'s `Ω(n log n)` bit-capacity lower bound directly into `G_mem` yields:
$$T \cdot \log n \ge \Omega(n \log n) \implies T \ge \Omega(n)$$
— the `log n` factor **cancels identically!**

Constructively verified on a `w`-bit Word RAM:
- **`Shift_n` (exact `AFKL` benchmark):** `200/200` (`50/50` each for `n = 64, 288, 1024, 4000`, `w = 8..20`) solved in **`≤ 6 ⌈n / w⌉ = O(n / log n)` word ops** (`0.750 n → 0.300 n`, beating `n log₂ n` by **`8.0× → 39.9×`**!).
- **Arbitrary Bit-Permutation `Perm_n`:** `30/30` exact across `n = 64, 288, 1024` in exact **`5.00 n` word ops**!

### Obstruction 4: Word-Clock (`M` Words, `N = M · w` Bits) Still Collapses to Strictly Linear `O(N)`

Even if one demands `M`-pair routing of full `w = log₂ M`-bit words (`N = M · w = M log₂ M` total input bits), `AFKL` gives `T_word · w ≥ Ω(M · w · log₂ M) ⇒ T_word ≥ Ω(M log₂ M) = Ω(N)` — exact ratio `T_word_LB / N = 1.000` across `M = 2^{10}..2^{28}`, **strictly linear in bit-length `N`**, NEVER superlinear `ω(N)`!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H20` / `Chain 128`)

- **Verdict on `H19` (`Chain 127`):** **CLEANLY FALSIFIED (Link `Y` killed by 4 exact obstructions, even granting `Li–Li 2004` as a free axiom!).** `Li–Li` network coding is strictly capped at `O(1)` for Decision `3-SAT`, strictly capped at `4 n log₂ n` (Beneš ceiling, `Θ(log³ n)` below `SIZE(n log⁴ n)`) for ALL `n`-in/`n`-out functions, and cancels `log n` identically on `O(log n)`-word RAMs!
- **Next Zero-Strawman Full Hypothesis (`H20` / `Chain 128` — Cycle #75):** **Descriptive Complexity (`Fagin 1974` + `Immerman–Vardi 1982` + `Grandjean 1996` `NLIN = SO∃(1)` + `Cai–Fürer–Immerman 1992` `Ω(n)`-Variable `LFP` Lower Bound) vs `3-SAT ∈ DTIME_RAM(O(n))`!**
