# Moonshot #3 Breakthrough: Physical $k$-Dimensional Speed-of-Light Wire-Delay RAM Lower Bounds on Expander 3-SAT

**Date:** 30 November 2026  
**Lean proof:** [`lean/PhysicalDimensionRamLowerBound.lean`](../lean/PhysicalDimensionRamLowerBound.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/physical_dimension_ram_audit.py`](../audits/physical_dimension_ram_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Extending [`notes/moonshot3-expander-multicut-ram-lower-bound.md`](moonshot3-expander-multicut-ram-lower-bound.md), we prove a universal **finite-dimensional physical wire-delay lower bound** for **arbitrary-size** deterministic RAMs embedded in any $k$-dimensional physical geometry ($N = M^k$ memory cells laid out in a $k$-D cube of side $M$, where jumping linear-layout distance $D_t$ incurs physical signal-propagation cost $c_t \ge D_t^{1/k}$, i.e., $D_t \le c_t^k$ with $c_t \le M$):

1. **Power-Law Trace Displacement Bound (`pow_le_mul_pow_pred`, `sum_disp_le_M_pow_pred_mul_phys_time`):**  
   Because $c_t^k \le c_t \cdot M^{k - 1}$ for every $c_t \le M$, summing across any execution trace yields
   $$\mathrm{totalDisp}(\mathrm{tr}) \le M^{k - 1} \cdot \mathrm{physTime}(\mathrm{tr}).$$

2. **Master $k$-D Speed-of-Light Expander RAM Lower Bound (`physical_kD_ram_expander_lower_bound`):**  
   Combining with the multi-cut expander communication requirement $\forall i < m,\; K - B_0 \le (C_i + 1) B$ ($B = (r + 2 S) w + c_0$) and $\sum_{i < m} C_i \le \mathrm{totalDisp}(\mathrm{tr})$ yields:
   $$m \cdot (K - B_0) \le \left(M^{k - 1} \cdot T_{\text{phys}} + m\right) \cdot B.$$
   With $N = M^k$, $m = \Theta(N)$, $K = \Theta(\alpha N)$:
   $$T_{\text{phys}} = \Omega\!\left(\frac{\alpha N^{1 + 1/k}}{(r + 2 S) w}\right).$$

3. **Explicit Physical-Dimension Corollaries:**
   - **$k = 1$ (1D tape / Turing machine — `physical_1D_tape_quadratic`):** $\Omega(\alpha N^2 / ((r + 2S) w))$.
   - **$k = 2$ (2D VLSI chip — `physical_2D_vlsi_three_halves`):** $\Omega(\alpha N^{3/2} / ((r + 2S) w))$.
   - **$k = 3$ (3D physical universe — `physical_3D_universe_four_thirds`):** $\Omega(\alpha N^{4/3} / ((r + 2S) w))$.

Whenever dirty workspace satisfies $S = o(N^{1/k} / w)$, **every** finite-dimensional speed-of-light RAM suffers an unconditional **strictly superlinear** physical time lower bound on expander 3-SAT — proving cleanly that escaping geometric expander lower bounds requires either linear dirty workspace $S = \Omega(N^{1/k} / w)$ or non-physical infinite-dimensional ($k \to \infty$) unit-cost / logarithmic-cost random access.
