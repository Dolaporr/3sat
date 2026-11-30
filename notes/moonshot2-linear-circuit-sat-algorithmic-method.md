# Moonshot #2: Williams' Algorithmic Method for Linear-Size General Circuits (`SIZE(c·n)` Circuit-SAT & the `c = 3` $B_2$ Barrier)

**Date:** 30 November 2026  
**Lean proof:** [`lean/LinearCircuitSatAlgorithmicMethod.lean`](../lean/LinearCircuitSatAlgorithmicMethod.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/linear_circuit_sat_algorithmic_audit.py`](../audits/linear_circuit_sat_algorithmic_audit.py) (all 3 checks passed)

---

## 1. Summary of Findings

We formalize the core engine and exact combinatorial gate-elimination barrier of **Moonshot #2** (proving superlinear circuit / RAM lower bounds for 3-SAT via Williams' algorithmic method — beating brute-force $2^n$ on `Circuit-SAT` for linear-size general Boolean circuits `SIZE(c · n)`):

1. **Williams' Algorithmic-to-Lower-Bound Engine (`williams_algorithmic_lower_bound_engine`):**  
   Formalized the non-relativizing diagonalization contradiction: if `NTIME(T)` obeys a Nondeterministic Time Hierarchy separation against `NTIME(T_small)`, and assuming `InClass ⊆ SIZE(s)` plus a faster-than-$2^m$ `Circuit-SAT` algorithm simulates `NTIME(T)` inside `NTIME(T_small)`, then unconditionally `InClass ⊈ SIZE(s)`.

2. **Exact Variable-Degree Pigeonhole Theorem on Fan-in-2 Circuits (`sum_var_deg_le_two_mul_gates`, `exists_low_degree_var`):**  
   For *any* fan-in-2 Boolean circuit over $n$ input variables with $g$ gates, total input-variable incidence satisfies $\sum_{i < n} \deg(x_i) \le 2 g$. Hence whenever $2g < (d + 1) n$, there **always** exists an input variable of degree $\le d$:
   - $g < 2n \implies \min_i \deg(x_i) \le 3$;
   - $g < 3n \implies \min_i \deg(x_i) \le 5$;
   - **At $g = 3n$** (tight!), an explicit 6-regular bipartite incidence graph gives **every** variable degree $6$.

3. **Exact `(1, 2)`-Branching Exponential Speedup (`fib_5k_le_12_pow`, `branching_12_le_fib`, `branching_12_beats_brute_force`):**  
   Proved in pure integer arithmetic that any `(1, 2)`-branching `Circuit-SAT` recurrence ($T(n + 2) \le T(n + 1) + T(n)$) satisfies $T(5k) \le 12^k < 32^k = 2^{5k}$ for all $k \ge 1$ (an exponential savings factor $(3/8)^{n/5} \approx 2^{-0.283 n}$).

4. **The `c = 3` $B_2$ XOR Zero-Cascade Gate-Elimination Barrier (`xor_gate_zero_cascade_false`, `xor_gate_zero_cascade_true`, `and_gate_cascades_on_false`):**  
   Whereas fixing an input of an AND gate in $U_2$ forces a constant `false` wire (triggering multi-layer constant-propagation cascades), fixing **either** `x = false` or `x = true` in an XOR gate (`B_2`) leaves the output strictly non-constant (surjective onto `{false, true}`). As audited in Check 3 on a size-$3n$ two-layer circuit, fixing `x_0 = 0` kills `4 + 3 = 7` downstream gates in an AND circuit versus **`0 + 0 = 0`** constant gates in an XOR circuit — pinning down the exact reason elementary gate-elimination `Circuit-SAT` stalls near $g \approx 3n$ on general $B_2$ circuits.

---

## 2. Exact Crack Identified for Further Attack

To break $2^n$ on `SIZE(c · n)` general $B_2$ circuits past $c = 3$, pure constant-propagation gate elimination cannot work; algorithms must exploit **linear-algebraic Gaussian elimination on XOR layers** interleaved with **nonlinear AND-gate branching** (a hybrid GF(2)-elimination + branching solver for circuits with bounded multiplicative complexity / AND-count).
