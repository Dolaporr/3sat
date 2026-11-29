# Exhaustive classification of `L1S2A1B2 {C:ALSS, C:ASLS}`: 2-word public flush closure and the Langton's Ant adaptive core

Together with the complete exclusion of `L1S2A1B2 C:ASSL` ([excluding-one-load-two-store-assl-class.md](excluding-one-load-two-store-assl-class.md)), this note completes the exhaustive distinct-register classification of the **entire `2,160`-graph `L1S2A1B2` family** (`26,244` distinct-register configurations across `C:ASSL`, `C:ALSS`, and `C:ASLS`, **zero** uncovered), closing **`8,584 / 8,748` (`98.13%`)** of `C:ALSS` and **`8,666 / 8,748` (`99.06%`)** of `C:ASLS` at **every** admissible width $D \ge 1$.

---

## 1. Key reductions and the 2-word public flush lemma

In [OneLoadTwoStoreAlssAslsAnalysis.lean](../lean/OneLoadTwoStoreAlssAslsAnalysis.lean):
1. **Dead-store and writeback-noop collapses (`dead_store_same_addr`, `mp_writeback_noop`, `asls_s1_mp_destroys_load`):**
   - In `C:ALSS` (`A → L → S_1 → S_2`), any `a_1 = a_2` makes `S_1` a dead store (`memWrite (memWrite M a v1) a v2 = memWrite M a v2`), and any `M[p] ← x` is a no-op (`memWrite M p (M p) = M`), collapsing directly to 5-slot `L1S1A1B2` (excluded at every speed).
   - In `C:ASLS` (`A → S_1 → L → S_2`), `a_1 = p` overwrites `M[p]` immediately before `L: x ← M[p]` (destroying original reads), `a_1 = a_2 = x` makes `S_2` overwritten by `S_1` before the next `L`, and `a_2 = p, v_2 = x` is a no-op writeback.
2. **Exact 2-word public flush lemma (`dual_store_public_flush_identical`):**
   - For **every** public-stride dual-store configuration (`p ← p + d`, $d$ odd, with `{a_1, a_2} = {p, x}`, `v_p ∈ {p, c}`, `v_x ∈ {p, x, c}`, and either store order), place the two 2-bit XOR private sites `s_0, s_1` and two **public flush words** `M_0[f_0] = w_0`, `M_0[f_1] = w_1` on four consecutive stride-$d$ steps strictly inside `[1, L)` (`s_0, s_0 + d, s_0 + 2d, s_0 + 3d`).
   - `dual_store_public_flush_identical` proves that immediately after step `f_1`, the resulting full memory `M[0..Q-1]` is **pointwise identical** across all 4 inputs `(b_0, b_1) ∈ {0, 1}^2`! Hence all remaining steps forever are 100% public, excluding every public-stride dual-store configuration in `C:ALSS` and `C:ASLS` at **every** speed ($D \ge 1$).
3. **Exhaustive `17,496`-tuple map (`alss2Reg_all_classified`, `asls2Reg_all_classified`):**
   - `C:ALSS`: **`8,584 / 8,748` (`98.13%`) closed** at every speed ($D \ge 1$); only **`164`** adaptive dual-store tuples remain (`{a_1, a_2} = {p, x}, v_p ≠ x`, adaptive `A` — the Langton's Ant / Collatz 1-bit-tape core `M[p] ← p; M[x] ← 1; p ← p + x`).
   - `C:ASLS`: **`8,666 / 8,748` (`99.06%`) closed** at every speed ($D \ge 1$); only **`82`** adaptive dual-store tuples remain (`a_1 = x, a_2 = p, v_2 ≠ x`, adaptive `A`).

---

## 2. Verification and standard tests

- **Lean 4.19.0:** [OneLoadTwoStoreAlssAslsAnalysis.lean](../lean/OneLoadTwoStoreAlssAslsAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`dead_store_same_addr`, `mp_writeback_noop`, `asls_s1_mp_destroys_load`, `dual_store_public_flush_identical`, `alss2Reg_all_classified`, `asls2Reg_all_classified`).
- **Audit:** [one_load_two_store_alss_asls_audit.py](../audits/one_load_two_store_alss_asls_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly scoped to `L1S2A1B2 {C:ALSS, C:ASLS}`; leaves the `246` adaptive dual-store Langton's Ant tuples (`164` `C:ALSS` + `82` `C:ASLS`) explicitly open (six-instruction map remains at `1,008/0/11`).
