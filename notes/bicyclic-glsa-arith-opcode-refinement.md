# Fine-Grained Arithmetic Refinement of the `L1S1A1B3 G{LSA}` Residual (`97.35%` Primary / `98.22%` Fine Resolved)

**Summary.** Attacks the `744`-config (`2,976` concrete `{add, sub, rsub, mul}` configs) `openGlsaArithAdaptiveCore` residual of `L1S1A1B3 G{LSA}` (`51,840` labeled graphs!) under an **omniscient atomic-event oracle** (`tr : List GlsaEvent`) at **every speed ($D \ge 1$)**. Discovers two completely opcode-independent closures that directly eliminate **`+264 / 744` (`35.48%`) primary configs** — lifting primary `G{LSA}` resolution from `96.34%` to **`97.35%` (`25,548 / 26,244`)** and lifting the primary 6-family grand ledger from `91.07%` to **`91.30%` (`105,055 / 115,066`)** — plus four concrete-opcode closures eliminating **`1,968 / 2,976` (`66.13%`)** of the expanded arithmetic residual (`98.22%` fine-opcode `G{LSA}` resolution!).

## Main Machine-Checked Theorems (`lean/BicyclicGlsaArithRefinement.lean`)

1. **Primary Opcode-Independent Closures (`+264 / 744` primary = `1,056` concrete):**
   - `glsa_oracle_aLx_vS_nonP_palette_inv` (`216` primary / `864` concrete): When `aL = x` and `vS ∈ {x, c}`, `M` never receives `p`; hence `x_t` and all `M[a]` stay permanently inside `B ∪ {c}`, so `L` only ever loads from `≤ |B| + 1 = O_P(1)` addresses!
   - `glsa_oracle_unary_vS_x_palette_inv` (`48` primary / `192` concrete): When `vS = x` and `!hasP` (`p ← f(x)`), `M[a]` and `x_t` stay inside `B`, confining `p_t` to `{0} ∪ f(B)` (`≤ 2|B| + 1 = O_P(1)` addresses).
2. **Concrete `{add, sub, rsub, mul}` Closures (`+912` additional concrete = `1,968 / 2,976` total):**
   - `glsa_oracle_p_stays_zero_palette_inv` (`192`): Whenever `aluFn 0 x = 0` (`mul` with `hasP`, or `sub/rsub` with `u = v`), `p_t = 0` forever and `x_t, M[a] ∈ B ∪ {c}`.
   - `glsa_oracle_c_sub_p_two_val_palette_inv` (`144`): `c - p mod Q` locks `p_t ∈ {0, c % Q}` forever and `x_t, M[a] ∈ B ∪ {c % Q}`.
   - `glsa_oracle_c_sub_x_involution_inv` (`288` additional): `c - x mod Q` preserves the doubled palette `S = B ∪ (c - B mod Q)` (`|S| ≤ 2|B| = O_P(1)`), even when `vS = c`.
   - `glsa_oracle_x_mul_c_mod8_inv` (`288` additional): `(x * c) % Q` with `vS ≠ c` and `8 ∣ Q` preserves `p_t % 8 = 0 ∧ x_t % 8 = 0` forever for **every** `c` (odd AND even).
3. **Exhaustive Classification & Exact Counts (`glsaArithRefined_all_classified`, `glsaArithRefined_exact_counts`):**
   - `0` uncovered configs; `1,968 / 2,976` (`66.13%`) closed; `1,008` irreducible concrete residual (`aL = p` with `vS = p`/`vS = c` counter loops, and `aL = x, vS = p` indirect-write counters).

## Artifacts
- Lean proof: `lean/BicyclicGlsaArithRefinement.lean`
- Audit: `audits/bicyclic_glsa_arith_refinement_audit.py`
