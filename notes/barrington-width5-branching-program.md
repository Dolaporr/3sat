# Batch 126 — Barrington's Theorem (`NC¹ ⊆ BP₅`): Every Depth-`d` Boolean Formula Compiles to a Width-5 Permutation Branching Program of Length `≤ 4^d`

- **Track:** Wave 19 Launch — Moonshot #1 (Constant-Width Branching Programs & `NC¹ ⊆ L`)
- **Lean 4 Proof:** [`lean/BarringtonWidth5BranchingProgram.lean`](../lean/BarringtonWidth5BranchingProgram.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/barrington_width5_bp_audit.py`](../audits/barrington_width5_bp_audit.py)

## Key Formalized Results

1. **Eagerly Tabulated Symmetric Group `S₅` (`Section 1`):**
   - Defines `Perm5` as flat 5-entry forward and inverse lookup tables (`f0..f4`, `g0..g4` with `left_inv` and `right_inv`), preventing closure blowup during recursive compilation.
   - Proves exact group axioms (`mul5_assoc`, `id5_mul5`, `mul5_id5`, `mul5_inv5`, `inv5_mul5`, `comm5_id_left`, `comm5_id_right`) and conjugation homomorphisms (`comm5_conj`, `inv5_conj`).

2. **Explicit 5-Cycle Commutator & Universal Conjugacy in `S₅` (`Section 2`):**
   - Exhibits explicit 5-cycles `cycA = (0 1 2 3 4)` and `cycB = (0 1 4 2 3)` whose commutator `cycC = [cycA, cycB] = (0 4 2 1 3)` is a 5-cycle (`cycC_eq_comm`, `cycABC_are_five_cycles`).
   - **Universal 5-Cycle Conjugacy (`conjPerm_conj_eq`):** For any two 5-cycles `σ, τ ∈ S₅`, constructs `γ = conjPerm σ τ` (`γ(σ^k(0)) = τ^k(0)`) and proves `γ * σ * γ⁻¹ = τ`.
   - **Barrington Commutator Factorization (`comm5_factorA_factorB`):** For every 5-cycle `σ ∈ S₅`, constructs 5-cycles `factorA σ, factorB σ` satisfying `[factorA σ, factorB σ] = σ`.

3. **Zero-Overhead Negation & Exact `4^d` Formula Compilation (`Section 3`):**
   - Defines `leftMulBP5 τ P` merging a constant left-multiplication `τ` into the first instruction of a non-empty `BP5`, so `not` (and De Morgan `or`) adds **zero** instructions.
   - **`barrington_eval`:** `evalBP5 (compileBP5 φ σ hσ) x = if φ.eval x then σ else id5` for every Boolean formula `φ`, 5-cycle `σ`, and assignment `x`.
   - **`barrington_length_le`:** `(compileBP5 φ σ hσ).length ≤ 4 ^ φ.depth`.
   - **`barrington_theorem`:** Combines exact `cycA`-computation (`cycA ≠ id5`) with the `4^d` length bound (`NC¹ ⊆ BP₅`).

4. **Kernel-Verified & Audited Live Witnesses (`Section 4`):**
   - Lean kernel `decide` verifies live width-5 branching programs for `XOR_2` (depth `2`, length `16 = 4^2`, `4/4` inputs) and `MAJ_3` (depth `3`, length `40 ≤ 64 = 4^3`, `8/8` inputs).
   - Python audit independently checks all `24/24` 5-cycles in `S₅`, `XOR_2`, `MAJ_3`, `PARITY_3` (depth `4`, length `136 ≤ 256`), and `60/60` random depth-`≤ 4` formulas (`960/960` truth-table checks).

## Significance for the `3-SAT` Lower-Bound Campaign

Barrington's Theorem shows why constant-width (width `≥ 5`) oblivious branching programs are surprisingly powerful — capturing all of `NC¹` — and explains the algebraic divide between solvable groups (where width `≤ 4` / `ACC⁰`-style bounds apply) and non-solvable groups like `A₅ ⊂ S₅` (`[A₅, A₅] = A₅`), sharpening the target boundary for branching-program and space-time `3-SAT` lower bounds.
