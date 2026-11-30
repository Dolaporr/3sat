# Moonshot #3 Landmark: First-Principles Ajtai–Chvátal–Newborn–Szemerédi–Leighton Crossing-Number Inequality (`E^3 ≤ 64 V^2 cr(G)`) & Quadratic Planar/VLSI Circuit Area Bounds

**Batch 63 — Pure-`Nat` Finite-Averaging Proof of the Crossing-Number Inequality & $\Omega(\alpha^2 N^2)$ Planar Circuit / VLSI Lower Bounds**

- **Lean 4 formalization:** [`lean/CrossingNumberAndPlanarCircuitBound.lean`](../lean/CrossingNumberAndPlanarCircuitBound.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/crossing_number_planar_circuit_audit.py`](../audits/crossing_number_planar_circuit_audit.py) (all 2 checks passed)

---

## 1. Main Theorems Formalized (`CrossingNumberAndPlanarCircuitBound.lean`)

1. **Exact Finite Coloring-Sum Engine (`sumColorings_sampleInd_exact`):**
   Replacing real-valued probability $p = a / b \in (0, 1]$ with an exact finite sum over all $b^V$ colorings $f : [0..V-1] \to [0..b-1]$ (sampling vertex $v$ when $f(v) < a$), we prove by pure-`Nat` induction on $V$ that for ANY $k$ pairwise-distinct vertices `idxs` inside $\{0, \dots, V - 1\}$:
   $$\sum_{f \in [0..b-1]^V} \mathbf{1}[\forall i \in \mathrm{idxs},\, f(i) < a] = a^k \cdot b^{V - k}.$$
   This simultaneously yields exact 1-vertex ($a b^{V-1}$), 2-vertex edge ($a^2 b^{V-2}$), and 4-vertex crossing ($a^4 b^{V-4}$) sums with **zero real numbers and zero measure theory**.

2. **Ajtai–Chvátal–Newborn–Szemerédi–Leighton Crossing-Number Inequality (`crossing_weighted_inequality`, `crossing_number_inequality`):**
   From Euler's planar edge bound $|E(S)| \le 3|S| + |C(S)|$ on every induced subgraph $G[S]$ (`euler_induced`), summing over all $b^V$ colorings and cancelling $a \cdot b^{V - 4}$ proves for all $0 < a \le b$ ($V \ge 4$):
   $$E \cdot a \cdot b^2 \le 3 V \cdot b^3 + C \cdot a^3.$$
   Setting $a = 4V, b = E$ (for $E \ge 4V$) immediately yields the exact Crossing-Number Inequality:
   $$\mathbf{E^3 \le 64 \cdot V^2 \cdot \mathrm{cr}(G)}.$$

3. **Dense-Graph & Complete-Graph Corollaries (`dense_graph_crossing_cubic_growth`, `complete_graph_crossing_lower_bound`):**
   - Average degree $d \ge 4$ ($E \ge d V$) forces $64 \cdot \mathrm{cr}(G) \ge d^3 V$;
   - Complete graph $K_n$ ($n \ge 9$) satisfies $512 \cdot \mathrm{cr}(K_n) \ge n (n - 1)^3 = \Omega(n^4)$.

4. **Leighton's Bisection-Width & Planar Circuit / VLSI Quadratic Lower Bound (`leighton_bisection_crossing_vlsi_bound`, `planar_circuit_quadratic_size_bound`):**
   Planarizing a circuit/graph of $V$ gates, max degree $\Delta$, and $C$ wire crossings yields a planar graph on $V + C$ vertices. Applying Lipton–Tarjan planar separation ($s^2 \le c_0^2 (V + C)$, $\mathrm{bw} \le \Delta s$) forces:
   $$\mathrm{bw}^2 \le \Delta^2 c_0^2 (V + C).$$
   Consequently, for any expander 3-SAT or routing graph with linear bisection width $\mathrm{bw} \ge (\alpha / d) N$:
   $$\alpha^2 N^2 \le d^2 \Delta^2 c_0^2 (V + C) \implies \mathrm{Size}_{\text{planar}} \ge V + C = \Omega\left(\frac{\alpha^2}{\Delta^2} N^2\right).$$

---

## 2. Scientific Honesty & Moonshot #3 Boundary

Every **planar** Boolean circuit (or 2D VLSI layout charging $\ge 1$ unit of area/gates per wire crossing) computing a linear-bisection expander 3-SAT / permutation family unconditionally requires **quadratic $\Omega(N^2)$** size/area. Unrestricted non-planar fan-in-2 abstract Boolean circuits allow unbounded free wire crossings in the abstract DAG and therefore escape planar crossing-number lower bounds.
