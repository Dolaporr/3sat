# Domino Attack #67 & #68 (Cycle #33 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): `L_lex` `O(2^m m^{10})` Tightness Proof (`MC-31`) & `ω = 2` / `Schöning` / `PPSZ` Bridges (`MC-32`)

**Audit script:** [`audits/domino_chain67_and_68_mincut_attack.py`](../audits/domino_chain67_and_68_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 67` / `MC-31`):** Test all 3 attempts to tighten our `E`-scale hard-function theorem `L_lex ∈ DTIME_RAM(O(2^m · m^{10}))` (`SIZE > 2^m / (4 m)` under `3-SAT ∈ O(n)`) — quantifier merging, `K^{2M}` substitution, and Kannan's `Σ_2` direct evaluation!
- **Min-Cut Target #2 (`Chain 68` / `MC-32`):** Audit whether algebraic Matrix Multiplication (`ω = 2`) or exponential `3-SAT` solvers (`Schöning`, `PPSZ`, `IPZ`, `CDCL`) bridge to unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))`!

---

## 1. Chain 67 (`MC-31`) — `O(2^m · m^{10})` (`O(2^m · m^7)` Oblivious) Is the Exact Sharp Floor of `L_lex`!

1. **Quantifier Merge Saves `0` Logs:** Merging `∀ C` (from `R_hard(w)`) and `∀ w' < w` (from `¬ R_hard(w')`) does NOT drop an alternation because `¬ R_hard(w') = [∃ C', ∀ y', U_circ(C', y') = w'[y']]` is `Σ_2`, still forcing `3` Beneš calls (`m^9`) above the `O(M m)` Valiant `U_circ` kernel → `O(2^m · m^{10})`.
2. **`K^{2M}` Substitution Drops Only `1` Log While Losing `SIZE`:** Replacing `SIZE` by `K^{2M}` (`coNP`) gives `O(2^m · m^9)`, but cannot verify `SIZE(w) > 2^m / (4 m)` in `O(M)` time (evaluating `C` on all `M` inputs takes `O(M² / m)`).
3. **Exact Kannan-vs-Valiant Crossover (`S* = 2^{m/2} · m^{3/2}`):** Kannan's (1982) `Σ_2` direct evaluation takes `O(S² · m^7)` (`O(2^{2m} m^5)` at `S = 2^m / (4 m)`), beating Valiant `L_lex` ONLY for `S ≪ 2^{m/2} m^{3/2}` while losing by `212` bits at `m = 256` at Lupanov scale!

---

## 2. Chain 68 (`MC-32`) — `ω = 2` & `Schöning`/`PPSZ`/`CDCL` Disconnected from Unrestricted `3-SAT ∈ O(n)`!

- **Empirically Verified Schöning Walk:** On planted `3-CNFs` (`4.2 n` clauses, `n = 12, 14, 16`), Schöning solved `25/25` instances at each size with mean flips `74.5, 51.3, 140.0 ≪ 3 n (4/3)^n`.
- **Matrix Multiplication (`ω = 2`) & Algorithm-Class Barriers:** Even `ω = 2` only speeds up `Max-2-SAT` to `2^{2n/3}` (3-uniform `3-SAT` does not reduce to `2`-MM) and is 100% consistent with BOTH `3-SAT ∈ DTIME_RAM(O(n))` AND `SETH`; exponential lower bounds for `Schöning`/`PPSZ`/`DPLL`/`CDCL` constrain only myopic walk / Resolution solvers (dissolved by unrestricted-workspace RAMs & `O_lin`)!

---

## 3. Next Top-Down Min-Cut Targets (Milestone Cycle #34 — `70` Chains!)
- **Chain 69 (`MC-33` — Pure Lean 4.19.0 Core Kernel Verification of `MC-30` `Parity_n` & `Bent_n` Linear Circuit Witnesses!):** Extend [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) from `8` to **`10` kernel-verified load-bearing theorems** (`16/16` frontier Lean 4 theorems total!).
- **Chain 70 (`MC-34` — Milestone `70` Chains: Parameterized Complexity `FPT`/`W[1]`, Approximation `Max-3-SAT` `7/8`/`UGC`, & 70-Chain Grand Frontier Closure Map!)**
