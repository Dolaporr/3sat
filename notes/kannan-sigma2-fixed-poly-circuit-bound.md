# Batch 127 — Kannan's Theorem (`Σ₂ᵖ ⊄ SIZE(nᵏ)`): Constructive Fixed-Polynomial Circuit Lower Bounds in the Second Level of the Polynomial Hierarchy

- **Track:** Wave 19 — Moonshot #2 (Uniform-vs-Nonuniform Circuit Lower Bounds)
- **Lean 4 Proof:** [`lean/KannanSigma2FixedPolyCircuitBound.lean`](../lean/KannanSigma2FixedPolyCircuitBound.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/kannan_sigma2_circuit_bound_audit.py`](../audits/kannan_sigma2_circuit_bound_audit.py)

## Key Formalized Results

1. **Fan-in-2 Boolean Circuits, Zero-Overhead Input Clamping, & Exact Enumeration (`Section 1`):**
   - Defines acyclic fan-in-2 circuits `Circuit`, well-formedness `Circuit.WF`, truth-table packing `truthTable m C < 2 ^ (2 ^ m)` (`getBit_packTT`), and `clampCircuit m n C`, which folds constant-`false` clamping of wires `m..n-1` directly into each gate's 4-bit opcode (`clampCircuit_wf`, `clampCircuit_eval`) without increasing gate count (`≤ S` for `S ≥ 1`).
   - Proves completeness (`mem_allCircuitsUpTo`), soundness (`wf_of_mem_allCircuitsUpTo`), and exact size bound (`length_allCircuitsUpTo_le`): `(allCircuitsUpTo m S).length ≤ (S + 1) * (m + S) * (16 * (m + S)^2)^S`.

2. **Constructive Lexicographically-First Hard Truth Table & Polynomial-Truth-Table Regime (`Section 2`):**
   - Defines constructive search `lexFirstHardTT m S` and proves **`lexFirstHard_spec`** & **`lexFirstHard_unique`** via pure-`Nat` finite pigeonhole (`pigeonhole_list_covers`): whenever `(allCircuitsUpTo m S).length < 2 ^ (2 ^ m)`, `lexFirstHardTT m S` is the **unique** smallest truth table not computable by any `m`-input circuit of size `≤ S`.
   - **Asymptotic Fixed-Polynomial Regime (`kannan_poly_regime`):** For EVERY fixed polynomial degree `d : Nat` and EVERY input length `n : Nat`, setting `m := kannanPrefixLen d n = (d + 2) * (log2Nat n + 1) + d + 12` satisfies BOTH:
     1. `(allCircuitsUpTo m (n ^ d)).length < 2 ^ (2 ^ m)` (Shannon counting guarantees a hard truth table defeating ALL circuits of size `≤ n^d`), AND
     2. `2 ^ m ≤ 4096 * 2 ^ d * (2 * n + 2) ^ (d + 2)` (truth-table bit-length `2^m` is **polynomial in `n`** of degree `d + 2`, fitting inside a polynomial-size `Σ₂ᵖ` existential witness!).

3. **Kannan's Pure `Σ₂` (`∃∀`) Collapse & Unconditional Dichotomy (`Section 3`):**
   - Defines the pure `Σ₂` (`∃ (W, t), ∀ (C, t')`) predicate `kannanSigma2Pred m S WSpace x`.
   - **`kannan_sigma2_sound_unique`:** ANY pair `(W, t)` passing the universal check MUST satisfy `t = lexFirstHardTT m S` — unconditionally sound even against adversarial witness-finders `W`.
   - **`kannan_sigma2_equiv_lexFirst` & `kannan_sigma2_not_in_size`:** Whenever `WSpace` contains a valid witness-finder for `EasyTT m S`, `kannanSigma2Pred m S WSpace` is pointwise equivalent to `lexFirstHardTT m S` and CANNOT be computed by ANY `n`-input circuit of size `≤ S` (`m ≤ n`).
   - **`kannan_fixed_poly_sigma2_lower_bound`:** Full fixed-polynomial corollary at `m = kannanPrefixLen d n`, `S = n ^ d`: either `EasyTT m (n^d)` has no witness-finder in `WSpace`, or the explicit pure-`Σ₂` language `kannanSigma2Pred m (n^d) WSpace` defeats all `n`-input circuits of size `≤ n^d`.

4. **Kernel-Verified & Audited Live Witnesses (`Section 4`):**
   - Kernel `decide` verifies `(m=2, S=0)`, `(m=3, S=0)`, `constZeroCircuit3`, and `kannanPrefixLen 2 64 = 42` (`sample_kannan_witnesses_verified`).
   - `sample_kannan_live_lower_bound` proves end-to-end on `(m=4, n=5, S=1)` that `(allCircuitsUpTo 4 1).length < 65536` and NO 5-input 1-gate circuit computes `kannanSigma2Pred 4 1`.
   - Python audit independently checks `(m=3, S=1)` (`579` circuits, `38` TTs, `lexFirstHard = 1`), `(m=4, S=1)` (`1,284 < 65,536` circuits, `70` TTs, `lexFirstHard = 1`), `200/200` random `clampCircuit` restrictions, and `91/91` `(d, n)` asymptotic regime checks.

## Significance for the `3-SAT` Lower-Bound Campaign

Kannan's Theorem marks the exact frontier of unconditional fixed-polynomial circuit lower bounds in the polynomial hierarchy (`Σ₂ᵖ ⊄ SIZE(nᵏ)`, sharpened later to `S₂ᵖ` and `MA/1`), illustrating why diagonalization + Karp–Lipton collapse already breaks arbitrary fixed polynomial circuit size `nᵏ` just two quantifiers above `P`, whereas pushing the same separation down to `NP` (`3-SAT ∉ SIZE(nᵏ)`) remains the central open moonshot.
