# Moonshot #1 Core Mechanism: 3-Register Catalytic Arbitrary-Depth Tree Evaluation & Separator-RAM Superlinear Bounds

**Date:** 30 November 2026  
**Lean proof:** [`lean/CatalyticRegisterAndSeparatorRam.lean`](../lean/CatalyticRegisterAndSeparatorRam.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/catalytic_register_separator_ram_audit.py`](../audits/catalytic_register_separator_ram_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

We formalize the exact algebraic engine powering Cook–Mertz (STOC 2024) Tree Evaluation and Williams (STOC 2025) $\mathrm{DTIME}(t) \subseteq \mathrm{SPACE}(\sqrt{t \log t})$, and extend the space-hierarchy transfer to separator-parameterized RAMs:

1. **Exact 8-Step Catalytic Bilinear Register Identity (`catalytic_bilinear_exact_restore`, `catalytic_bilinear_mod_restore`, `catalytic_bilinear_sub_exact_restore`):**  
   Starting from `(out0, A0, B0)` with **arbitrary unknown catalytic garbage `(A0, B0)`** over $\mathbb{Z}$ (or any ring $\mathbb{Z}_M$, including 64-bit word-RAM arithmetic $\mathbb{Z}_{2^{64}}$), the 8-step sequence using $(A + a)(B + b) - (A + a)B - A(B + b) + AB = a b$ computes `(out0 ± a * b, A0, B0)` — adding/subtracting the product `a * b` cleanly while restoring BOTH catalytic registers bit-for-bit.

2. **Arbitrary-Depth 3-Register Catalytic Tree Evaluator (`execCatalytic_exact_all_depths`):**  
   By rotating the 3 registers `(rOut, rA, rB)` across recursive calls (`rot1`, `rot2`), **strictly 3 registers** suffice to evaluate **any** arithmetic formula tree `ArithTree` of arbitrary depth $h$ cleanly into `rOut` (`rOut ↦ rOut ± evalTree t`) while restoring `rA` and `rB` identically — proving zero register-space growth with tree depth $h$ (audited across 100 random depth-4 trees modulo $2^{64}$).

3. **Separator-Parameterized RAM Superlinear Curve (`separator_ram_superlinear_curve`):**  
   For any $T$-step RAM whose computation DAG has recursive balanced separator size $s(T) = T^\gamma$ ($0 \le \gamma < 1$), recursive separator space simulation in $\tilde{O}(T^\gamma)$ space yields `SPACE(n) ⊈ RAM_sep(n^c, T^γ)` for every rational $c < 1 / \gamma$ (planar $\gamma = 1/2 \to c = 1.99$, 3D-mesh $\gamma = 2/3 \to c = 1.49$, $\gamma = 3/4 \to c = 1.33$, $\gamma = 9/10 \to c = 1.11$, hitting the expander wall at $\gamma = 1$).
