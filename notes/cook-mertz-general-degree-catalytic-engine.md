# Moonshot #1 Deep Engine: General-Degree Cook–Mertz Catalytic Polynomial Evaluation via Exact Forward Finite Differences

**Date:** 30 November 2026  
**Lean proof:** [`lean/CookMertzFiniteDifferenceCatalytic.lean`](../lean/CookMertzFiniteDifferenceCatalytic.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/cook_mertz_finite_diff_audit.py`](../audits/cook_mertz_finite_diff_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Generalizing the degree-2 catalytic bilinear identity from [`notes/catalytic-register-tree-eval-and-separator-ram.md`](catalytic-register-tree-eval-and-separator-ram.md) to **arbitrary polynomial degree $k \in \mathbb{N}$**, we formalize the exact algebraic core of Cook–Mertz (STOC 2024) Tree Evaluation:

1. **Degree-Drop & Lower-Degree Vanishing (`isPolyDeg_diff_drop`, `finiteDiff_poly_zero_of_lt`):**  
   For every polynomial $f$ of degree $d < k$, the $k$-th forward finite difference $\Delta_a^k f(A)$ vanishes identically ($\Delta_a^k f(A) = 0$) for **every** unknown catalytic register value $A \in \mathbb{Z}$ and every $a \in \mathbb{Z}$.

2. **Exact Leading-Term Extraction Independent of Catalytic Garbage (`finiteDiff_pow_eq_factorial`):**  
   For every degree $k \in \mathbb{N}$,
   $$\Delta_a^k (x \mapsto x^k)(A) = k! \cdot a^k$$
   — **100% independent of the unknown catalytic garbage $A$**. Over any prime field $\mathbb{F}_p$ ($p > k$), multiplying by $(k!)^{-1} \bmod p$ recovers $c_k a^k$ cleanly without ever clearing $A$.

3. **Explicit 2-Register Bit-for-Bit Catalytic Restoration (`catalyticPolyExec_exact_restore`):**  
   The recursive 2-register program `execFiniteDiffCat` using strictly `rA ← rA + a` and `rA ← rA - a` computes `(out0 ± Δ_a^k f(A0), A0)` — restoring the catalytic register `rA = A0` bit-for-bit across arbitrary degree $k$ (audited across degrees $1 \dots 6$ over $\mathbb{Z}$ and $\mathbb{F}_{1000003}$).
