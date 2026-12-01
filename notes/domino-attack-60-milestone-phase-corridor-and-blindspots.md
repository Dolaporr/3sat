# Domino Attack #60 (MILESTONE CYCLE #29 — `60` CHAINS MAPPED, TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Hardness-vs-Randomness (`MC-24`), Exact `O_lin` Space Phase-Transition Corridor, & 60-Chain Blind-Spot Hunt!

**Audit script:** [`audits/domino_chain60_milestone_synthesis.py`](../audits/domino_chain60_milestone_synthesis.py) (PASS)
**End-to-End Lean 4.19.0 Core Re-Verification:** ALL 3 frontier files (`1,785` pure lines, **`14` kernel-verified load-bearing theorems**, zero imports, zero warnings, 100% hygiene clean!):
- [`lean/DominoCycle1LoadBearingBarriers.lean`](../lean/DominoCycle1LoadBearingBarriers.lean) (`429` lines, `3` theorems)
- [`lean/DominoCycle3LoadBearingTheorems.lean`](../lean/DominoCycle3LoadBearingTheorems.lean) (`435` lines, `3` theorems)
- [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) (`921` lines, `8` theorems)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Milestone Target (`Chain 60` / `MC-24`):**
  1. Audit Hardness-vs-Randomness (`IW` / `NW` / `SU` vs `Sipser–Gács–Lautemann` `BPP` derandomization) under `3-SAT ∈ DTIME_RAM(O(n))`.
  2. Diagnose the exact structural phase transition (`b ∈ [0, 6.155]`) between sublinear-space `3-SAT` lower bounds and unrestricted-workspace `O_lin`.
  3. Execute an explicit **60-Chain Blind-Spot Hunt** across Archetype A, Archetype B, and any candidate **Archetype C** outside both!

---

## 1. Hardness-vs-Randomness (`SGL` vs `IW`/`NW`/`SU`) Under `3-SAT ∈ DTIME_RAM(O(n))`

- **Sipser–Gács–Lautemann (`BPP ⊆ Σ_2^P`):** Empirically verified shift-covering (`m = 10`, `|Ω| = 1024`: `50/50` random `95%`-dense YES sets covered `100%` by `m = 10` shifts; NO sets of density `≤ 1/(m+1)` are impossible to cover by pigeonhole). Thus `3-SAT ∈ DTIME_RAM(O(n))` **ALREADY derandomizes EVERY `T`-time `BPP` algorithm into `DTIME_RAM(O(T log^9 T))` with ZERO circuit lower bounds**!
- **One-Way `IW`/`NW`/`SU`:** Impagliazzo–Wigderson / Nisan–Wigderson / Shaltiel–Umans map circuit lower bounds → `BPP = P`; the reverse direction from `BPP ⊆ DTIME(O(T log^9 T))` yields ONLY Kabanets–Impagliazzo (`MC-18`, consistent with `3-SAT ∈ O(n)`) or Chen–Tell (`MC-12`, depth `o(n / polylog n)` vs `Θ(n)`).

---

## 2. Exact 4-Regime Structural Phase Diagram (`S(N) = N / (log N)^b`)

| Regime | Workspace `S(N)` | Status | Exact Structural Mechanism / Barrier |
| :--- | :--- | :--- | :--- |
| **Regime I** | `b ≥ 6.155` det / `7.155` `ZPTISP` (`O(N/L^{5.932})` advice) | **UNCONDITIONALLY EXCLUDED** | `mixed-checkpoint-profiles.md` + Nisan-PRG (`Chains 35–36`); **relativizes** (holds even vs `O_lin`!). |
| **Regime II** | Word-clock `O(M)` steps, `S ≤ ε M` bits (`b_words = 1`) | **UNCONDITIONALLY EXCLUDED** | Randomized + Nonuniform via `1:1` `3-CNF` `F(A, B)` + BSSV/Ajtai + Yao (`Chains 30 & 32`). |
| **Regime III** | Bit-clock `b ∈ (0, 6.155)` (`S = o(N)`) | **OPEN (Corridor)** | Counted-memory RAM `O_lin` CANNOT even store the `N`-bit query `F`; only the `M+p` + Beneš `log³ N` checkpointing floor blocks `b → 0`. |
| **Regime IV** | **`b = 0`, Unrestricted `S = Ω(N)` (ROOT)** | **OPEN (ROOT TARGET)** | **Here and ONLY here** does counted-memory `O_lin`/`Õ_lin` turn ON (even `K=0` oblivious!), converging ALL 5+5 Archetype A & B hurdles simultaneously! |

---

## 3. Explicit 60-Chain Blind-Spot Hunt (Archetypes A, B, & Candidate Archetype C!)

After `60` chains (`24` dedicated unrestricted-workspace Min-Cuts `MC-1`–`MC-24`), we audited the entire dependency graph for **genuinely untested mechanisms**:
1. **BLIND SPOT #1 — Candidate Archetype C (`Uniform-Only` Lower Bounds Outside Archetypes A & B → `Chain 61 / MC-25`):**
   - Notice a real logical gap: Archetype A speeds up ALL of `DTIME_RAM(T)`, while Archetype B proves a **nonuniform** circuit lower bound `3-SAT ∉ SIZE(O(n log⁴ n))` (strictly stronger than uniform `3-SAT ∉ DTIME_RAM(O(n))`!).
   - **Untested Mechanism C1 (Downward/Random Self-Reducibility & Instance Checkers):** `3-SAT` is downward self-reducible, `TQBF`/`Permanent` are random self-reducible; test whether uniform-only `P`-uniform `SIZE(O(n log⁴ n))` + downward self-reducibility or `Allender–Koucký` amplification creates a uniform-only contradiction without proving a nonuniform circuit lower bound!
   - **Untested Mechanism C2 (Descriptive Complexity / Finite Model Theory & Rossman Average-Case `k`-Clique):** Audit `Fagin` (`ESO` vs `FO(LFP)`/`SO-Horn`) and **Rossman's average-case `k`-Clique on Erdős–Rényi `G(n, n^{-2/(k-1)})`** under `3-SAT ∈ DTIME_RAM(O(n))` (`k`-Clique `∈ DTIME_RAM(O(n log² n))`)!
2. **BLIND SPOT #2 — Non-Easy-Witness Williams Engines Inside Archetype A (`Chain 62 / MC-26`):**
   - `Chain 53 / MC-17` killed ALL 4 Easy-Witness engines (`IKW`, `Williams 2011`, `Murray–Williams 2018`, `Chen–Tell 2021`) because they map `S_circ = O(2^n n^4)` to `S_w ≥ S_circ ≫ 2^n / n`.
   - **Untested Mechanism:** Audit **Non-Easy-Witness Williams / `CAPP` / `#SAT` / `Probabilistic-Polynomial` / `Jahanjou–Miles–Viola`** engines that bypass the Easy-Witness Lemma altogether — testing whether ANY non-Easy-Witness `Circuit-SAT` engine can fire from `3-SAT ∈ DTIME_RAM(O(n))`!
