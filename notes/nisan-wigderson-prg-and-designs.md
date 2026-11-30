# Batch 132 — Nisan–Wigderson Pseudorandom Generator Theorem (`JCSS 1994`): Combinatorial Designs, Hybrid Telescoping, & Yao Next-Bit Predictor

- **Track:** Wave 20 — Moonshot #2 (Hardness-to-Randomness & Derandomization)
- **Lean 4 Proof:** [`lean/NisanWigdersonPrgAndDesigns.lean`](../lean/NisanWigdersonPrgAndDesigns.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO reals, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/nisan_wigderson_prg_audit.py`](../audits/nisan_wigderson_prg_audit.py)

## Key Formalized Results

1. **Explicit Combinatorial `(q², q, a)`-Designs over Prime Fields `F_q` (`Section 1`):**
   - Proves synthetic Horner division (`hornerDiv_eval_identity`, `hornerDiv_quot_nonzero`) and prime-field root counting (`countRoots_le_of_nonzero`) over any prime `q`.
   - Constructs `nwPolySet q a p` (`M = q^{a+1}` polynomial-graph subsets of size `q` in `{0, …, q² - 1}`) and proves **`nwPolyDesign_is_design`**: every set has exact length `q`, is `Nodup`, lies in `{0, …, q² - 1}`, and every distinct pair has overlap **`|S_{p₁} ∩ S_{p₂}| ≤ a`**.

2. **Exact `≤ 2^a` Overlap Lookup Table Theorem (`Section 2`):**
   - Defines `projectBits`, `nwGen`, `combineSeed`, and `lookupOverlapTable`, and proves **`nw_overlap_table_exact`**: once outside bits `y` are fixed, `x ↦ f(combineSeed(x, y)|_{S_j})` depends **exclusively** on the `≤ a` overlap coordinates `S_j ∩ S_i`, hence is computed identically by a table of size **`≤ 2^a`**.

3. **Hybrid Telescoping, Pointwise Yao Predictor Identity, & Full NW Reduction (`Section 3`):**
   - Proves exact pure-`Int` hybrid telescoping (`sumInt_telescope`), involutive bit-flip sum invariance (`flipBit_lt`, `flipBit_invol`, `sumInt_invol`), and the **exact Yao next-bit predictor identity (`yao_predictor_exact_advantage`)**:
     `2 · yaoCorrectSum - 2^{ℓ + M} = ± 2 · (hybridSum (i + 1) - hybridSum i)`.
   - **`nisan_wigderson_prg_theorem`:** Any distinguisher `D` with gap `Δ = |hybridSum M - hybridSum 0|` yields an explicit index `i < M`, sign `flip`, and deterministic advice `(y*, r*)` (using `D` + at most `i < M` tables of size `≤ 2^a`) satisfying
     `2 · Δ ≤ M · 2^{ℓ - m + M} · (2 · corrX - 2^m)` (accuracy `≥ 1/2 + ε / M`!).

4. **Kernel-Verified & Audited Live Witnesses (`Section 4`):**
   - Kernel `decide` verifies live `(9, 3, 1)`- and `(25, 5, 1)`-designs (`72` and `600` distinct pairs!) plus live NW hybrid telescoping (`sample_nw_design_and_prg_verified`).
   - Python audit verifies `(3,1), (5,1), (5,2), (7,1)` polynomial designs and `25/25` live end-to-end NW PRG trials.
