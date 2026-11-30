# `L1S0A3B2 C:AAAL` Shape 1 & Shape 3 Two-Step Cancellation and Single-Accumulator Public-Scan Reduction

**Date:** 30 November 2026  
**Lean proof:** [`lean/AaalShape1And3Reduction.lean`](../lean/AaalShape1And3Reduction.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/aaal_shape1_and_3_reduction_audit.py`](../audits/aaal_shape1_and_3_reduction_audit.py) (all 3 checks passed)

---

## 1. Summary of Results

Attacking the remaining nonlinear core of `L1S0A3B2 C:AAAL` (`270` Shape-1 + `180` Shape-3 tuples):

1. **Shape 1 (`G = rsub, F = add`) — Exact `2k`-Step Public Stride-`c` Scan + 1-Accumulator Reduction (`shape1_rsub_add_two_step`, `shape1_rsub_add_2k_public_scan`):**  
   Whenever every odd-indexed address $p_{2j+1}$ ($j < k$) lands in zero memory ($M[p_{2j+1}] = 0$), exact induction proves:
   $$p_{2k} = (p_0 + k c) \bmod Q, \qquad y_{2k+2} = \bigl(y_{2k} + c - f(M[p_{2k}])\bigr) \bmod Q.$$
   Placing a single public header word $M[0] = Q / 2$ with small file words $M[a] \in \{0, 2, 4, 6\}$ keeps 100% of odd steps deep inside zero memory $[L, Q)$ across an entire lap (audited at $Q = 4{,}096, L = 64, c \in \{1, 3, 5, 7\}$), collapsing the machine cleanly into our $r = 1$ single-accumulator public-scan regime ($\Omega_{c,P}(N^{D+1}/\log^2 N)$).

2. **Shape 1 (`G = rsub, F = sub`) — Symmetric 2-Step `-c` Cancellation (`shape1_rsub_sub_two_step_cancel`):**  
   For *any* $f$ with $f(0) = c$, whenever $M[p_1] = 0$, $p_2 = (p_0 - c) \bmod Q$ identically.

3. **Shape 3 (`F = rsub, G = add, f = addc`) — Exact 2-Step Triangular-Counter Cancellation (`shape3_rsub_add_z_cancels_2_steps`):**  
   Across any 2 consecutive steps, the triangular drift counter $z_t = (z_0 + c t) \bmod Q$ **cancels identically**:
   $$p_2 = \bigl(p_0 + c + M[p_1] - M[p_0]\bigr) \bmod Q,$$
   eliminating quadratic drift completely and bounding 2-step displacement on both even and odd tracks by $c + M_{\max} = O_P(1)$ (while transparently noting the two-track zip-comparison obstruction if even and odd tracks simultaneously straddle Alice's and Bob's halves).
