# `L1S1A2B2` Constant/4-Bitwise Aux, Shift-Orbit & Acyclic-Main Closures (`+1,992` ALL-ISA -> `86.41%` `L1S1A2B2` / `90.28%` Expanded Binary-ISA — CROSSING `90%`!)

**Batch 65 — Crossing `90.00%` on the Expanded Six-Instruction Binary-ISA Grand Ledger!**

- **Lean 4 formalization:** [`lean/L1S1A2ConstBitShrotAcyclicClosure.lean`](../lean/L1S1A2ConstBitShrotAcyclicClosure.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/l1s1a2_const_bit_shrot_acyc_audit.py`](../audits/l1s1a2_const_bit_shrot_acyc_audit.py) (all 2 checks passed)

---

## 1. Summary of `+1,992` New ALL-ISA Unconditional Closures ($D \ge 1$)

Under an **omniscient atomic-event oracle**, four clean structural invariants close an additional **`+1,992` ALL-ISA configurations** of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` at **every speed ($D \ge 1$)**, pushing `L1S1A2B2` binary-ISA resolution from `85.55%` to **`86.41%` (`199,096 / 230,400`)** and pushing the **expanded 6-family binary-ISA grand ledger past `90%`** to **`90.28%` (`298,877 / 331,066`)**:

| Rule (`L1S1A2V6Rule`) | New ALL-ISA Count | Mechanism (Lean Theorem) | Reachable Size |
| :--- | ---: | :--- | :--- |
| `constAuxBitwiseClosed` | **`488`** | `sy = {c}` (`y ← cY`) + `opP = bitwise` (or symmetric): `BitEq i j` preserved across `(M, p, y, x)` forever (`l1s1a2_const_aux_bitwise_biteq_inv`) | $O_P(1)$ |
| `constOrBit4AuxShrotClosed` | **`728`** | `sy = {c}` or `sy ⊆ {y, c} ∧ opY = bitwise` (`InBit4 cY`) + `opP = shrot`: all values confined to single-direction `ShiftOrbit` (`l1s1a2_bit4_aux_shrot_orbit_inv`) | $O_P(\log N)$ |
| `vSxcBitNoPShrotClosed` | **`384`** | `vS ∈ {x, c}`, `!hasBit sy 1`, `opY = bitwise`, `opP = shrot`: `M, x ∈ B_0`, `y ∈ BitPal`, `p ∈ ShiftOrbit` (`l1s1a2_vS_xc_p_indep_aux_inv`) | $O_P(\log N)$ |
| `vSxcBoundedAuxAcycClosed` | **`392`** | `vS ∈ {x, c}`, `y` `p`-independent (`const`/`bitwise`/`shrot`), `!hasBit sp 1` (acyclic `p`, even `arith`!) (`l1s1a2_vS_xc_p_indep_aux_inv`) | $O_P(\log N)$ |
| **Total Batch 65 NEW** | **`+1,992`** | **`l1s1a2V6_all_classified` (`0` uncovered across all `230,400` configs!)** | **`86.41%` / `90.28%`** |
