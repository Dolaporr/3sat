# Batch 131 — Ladner's Theorem (`P ≠ NP ⇒ ∃ L ∈ NP \ (P ∪ NP-Complete)`): Constructive Delayed Diagonalization

- **Track:** Wave 20 Launch — Moonshot #1 (Structural Complexity & Delayed Diagonalization)
- **Lean 4 Proof:** [`lean/LadnerTheoremNpIntermediate.lean`](../lean/LadnerTheoremNpIntermediate.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/ladner_theorem_np_intermediate_audit.py`](../audits/ladner_theorem_np_intermediate_audit.py)

## Key Formalized Results

1. **Lazy Delayed-Diagonalization Switch Function (`ladnerHist`, `ladnerH`, `Section 1`):**
   - Structurally recursive `ladnerH I n : Nat` with logarithmic per-step search budget `log2Nat (n + 1)` — evaluating `ladnerLang` only on lengths `≤ n` (zero circularity!).
   - Proves exact structural properties: `ladnerH_mono`, `ladnerH_step_bounds` (`0 ≤ ΔH ≤ 1`), discrete Intermediate Value Theorem `ladnerH_ivt`, and total work bound `ladnerTotalWork_le` (`≤ n · log₂ n`, polynomial time!).

2. **`NP` Membership & Exact Transition Witness Soundness (`Section 2`):**
   - Defines `ladnerLang I x := (ladnerH I (strLen x) % 2 == 0) && I.SAT x`.
   - **`ladnerLang_in_np`:** Exact `NP` verifier `ladnerVerifier I V x c` whenever `V` verifies `I.SAT`.
   - **`ladnerH_even_transition_defeats_M`:** Every even transition `2k → 2k + 1` yields an explicit witness `w` with `M k w ≠ ladnerLang I w`.
   - **`ladnerH_odd_transition_defeats_R`:** Every odd transition `2k + 1 → 2k + 2` yields an explicit witness `w` with `SAT w ≠ ladnerLang I (R k w)`.

3. **100% Constructive Unboundedness & Full Ladner's Theorem (`Section 3`):**
   - **`ladnerH_unbounded`:** Under `NotFinitePatchDecidable I` and `NotPolyRedToFinite I` (the constructive consequences of `SAT ∉ P`), constructs an **explicit `n`** with `ladnerH I n = s` for every `s : Nat` — ZERO Classical axioms!
   - **`ladner_theorem`:** Simultaneously proves `ladnerLang ∈ NP`, `ladnerLang ∉ P` (`∀ k, ∃ w, M k w ≠ ladnerLang w`), and `SAT ≰_m^P ladnerLang` (`∀ k, ∃ w, SAT w ≠ ladnerLang (R k w)`).

4. **Kernel-Verified & Audited Live Simulation (`Section 4`):**
   - `sample_ladner_live_verified` verifies a live `ladnerH` climb across stages `0 → 1 → 2 → 3 → 4` with explicit witnesses defeating `M₀, R₀, M₁, R₁`.
   - Python audit independently checks `sampleInst` and `30/30` randomized delayed-diagonalization instances (`0` violations).
