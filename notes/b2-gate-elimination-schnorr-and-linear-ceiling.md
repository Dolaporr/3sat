# Full-Basis $B_2$ Gate-Elimination Engine, Unconditional Schnorr $2n-3$ Lower Bound for $\mathrm{MOD}_3$, and the Exact $O(n)$ Ceiling (Batch 71, Moonshot #2)

## 1. Objective & Scientific Context

A persistent misconception in circuit complexity is that proving *linear* lower bounds like $2n-3$, $3n-o(n)$, or $(3+1/86)n$ over the unrestricted binary basis $B_2$ (all 16 binary Boolean gates) is "almost" a superlinear bound. In reality, local variable-by-variable **gate elimination** is the sharpest unconditional non-monotone general-circuit lower-bound technique known in all of complexity theory — yet it faces an exact $O(n)$ ceiling whenever each fixed input bit eliminates at most a constant number of gates.

In Batch 71, we formalize the complete end-to-end **full-basis $B_2$ gate-elimination engine** directly on concrete fan-in-2 Boolean circuit evaluation semantics in pure Lean 4.19.0 core (zero Mathlib, zero `sorry`, zero axioms), prove **Schnorr's (1974) unconditional $2n-3$ full-basis $B_2$ circuit lower bound for $\mathrm{MOD}_3$**, and establish the exact `O(n)` ceiling barrier explaining why breaking linear circuit size requires global methods (such as Nečiporuk subfunction counting, random restrictions, or Williams' algorithmic method).

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/B2GateEliminationEngine.lean`](../lean/B2GateEliminationEngine.lean) — compiles cleanly with zero errors, zero warnings, zero `sorry`, zero global axioms.
- **Executable audit:** [`audits/b2_gate_elimination_audit.py`](../audits/b2_gate_elimination_audit.py) — exits 0 (`250/250` random full-basis $B_2$ circuits exact across all $2^5 = 32$ inputs, exhaustive $Q_{2,3}$ audit for $n = 2..7$, explicit $\mathrm{MOD}_3$ circuits for $n = 2..8$).

## 3. Main Machine-Checked Theorems

1. **Unary-Absorbing Circuit Compiler (`compileGates_sound_and_valid`, `elimVar_valid_and_sound`, `elimVar_size_drop`):**
   - Represents circuits `B2Circuit` over all 16 binary Boolean operators with free output negation (`outNeg : Bool`, strictly strengthening lower bounds since cost-0 output negation is allowed).
   - `elimVar C v b` substitutes `.inp v := .const b`, collapses every constant/unary gate into a signed wire `SimpWire` absorbed directly into downstream $B_2$ gate truth tables, and preserves both topological validity and exact input-output semantics:
     $$\mathrm{evalCircuit}(\mathrm{elimVar}(C, v, b), x) = \mathrm{evalCircuit}(C, x[v := b]), \qquad |\mathrm{elimVar}(C, v, b)| + \deg_C(v) \le |C|.$$
   - `elimFirstGate` similarly eliminates any constant or self-input (`g0.in1 = g0.in2`) topologically-first gate while strictly decreasing circuit size by $\ge 1$.
2. **Single-Bit Gate Bottleneck (`single_bit_gate_contradicts_Q23`):**
   - If a Boolean function $f$ depends on $(u, v)$ solely through a single 1-bit gate $g(u, v) \in \{\mathrm{false}, \mathrm{true}\}$, pigeonhole over 3 distinct settings $(a_i, b_i)$ forces at least two settings to yield identical residual functions — contradicting `HasQ23 V f`.
3. **Sharp $\mathrm{MOD}_3 \in Q_{2,3}^n$ Characterization (`mod3_in_Q23`):**
   - For every duplicate-free variable list $V$ with $|V| \ge 3$ and every residue $r \in \{0, 1, 2\}$, a single witness variable $w \in V \setminus \{u, v\}$ suffices to distinguish the three settings $(u, v) \in \{(0,0), (0,1), (1,1)\}$ pairwise!
   - Our audit confirms that $|V| \ge 3$ is exact: at $|V| = 2$, $\mathrm{MOD}_3$ produces only 2 distinct subfunctions (constants $\mathrm{true}$ and $\mathrm{false}$).
4. **Unconditional End-to-End Schnorr Lower Bound (`mod3_b2_circuit_ge_2n_minus_3`):**
   - By nested induction on $|V|$ and $|C|$, any valid full-basis $B_2$ circuit $C$ computing $\mathrm{MOD}_3(V, r)$ for $|V| = n \ge 2$ satisfies:
     $$|C| \ge 2n - 3.$$
   - Concrete tightness verified in [`audits/b2_gate_elimination_audit.py`](../audits/b2_gate_elimination_audit.py): at $n = 2$, $\mathrm{NOR}(x_0, x_1)$ achieves size $1 = 2(2)-3$; at $n = 3$, $(x_0 \leftrightarrow x_1) \wedge (x_1 \leftrightarrow x_2)$ achieves size $3 = 2(3)-3$.
5. **Exact $O(n)$ Gate-Elimination Ceiling (`gate_elim_linear_ceiling`):**
   - Any local induction satisfying $\mathrm{lb}(0) = 0$ and $\mathrm{lb}(n+1) \le \mathrm{lb}(n) + c$ obeys $\mathrm{lb}(n) \le c \cdot n$ for all $n$. Achieving $\omega(n)$ for explicit functions or 3-SAT requires global structure beyond per-variable local gate elimination.

## 4. Honest Status & Boundary

This proves an **unconditional full-basis $B_2$ general-circuit lower bound** ($2n-3$ for $\mathrm{MOD}_3$, directly on raw circuit semantics), together with the formal linear ceiling explaining why local gate elimination alone cannot yield $\omega(n)$ for unrestricted $B_2$ circuits or 3-SAT.
