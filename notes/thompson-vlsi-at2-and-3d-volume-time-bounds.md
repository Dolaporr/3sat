# Moonshot #3: Thompson VLSI Area-Time ($A T^2 = \Omega(K^2)$) & 3D Physical Volume-Time ($V^2 T^3 = \Omega(K^3)$) Lower Bounds

**Summary.** Removes **both** the sequential-CPU assumption and the 1D linear-layout assumption of Batch 32 (`PhysicalDimensionRamLowerBound.lean`). Even on a **massively parallel 2D VLSI chip** of area $A = W \times H$ (where all $A$ gates fire simultaneously every clock cycle) or a **massively parallel 3D physical computer** of volume $V = W \times H \times D$, intrinsic geometric bisection width forces universal area-time and volume-time lower bounds across **every** adversarial input placement of an expander 3-SAT / Tseitin instance.

## Main Machine-Checked Theorems (`lean/ThompsonVlsiAnd3dVolumeRamBound.lean`)

1. **Discrete Intermediate Value Theorem (`exists_prefix_exact_count`):**
   - For any 0/1 input placement across $M$ grid cells with $N$ total inputs, there exists a prefix cut threshold $t \le M$ putting **exact $\lfloor N / 2 \rfloor$** inputs on the left side.
2. **First-Principles 2D & 3D Grid Bisection-Width Bounds (`countStrideCrossings_le`, `grid2d_bisection_width_le`, `grid3d_bisection_width_le`):**
   - Column-major ordering on a $W \times H$ 2D grid ($H \le W$) turns vertical/horizontal grid edges into strides $1$ and $H$, bounding the bisection cut by `grid2dCutEdges W H t ≤ H + 1 ≤ 2 H` with $H^2 \le A$.
   - Slice-major ordering on a $W \times H \times D$ 3D grid ($H, D \le W$) turns axis-aligned edges into strides $1, D, H D$, bounding the bisection cut by `grid3dCutEdges W H D t ≤ H D + D + 1 ≤ 3 H D` with $(H D)^3 \le V^2$ (`cube_cross_section_le_vol_sq_3d`).
3. **Thompson's 2D VLSI Area-Time & Superlinear Total Work Theorems (`thompson_2d_vlsi_AT2_lower_bound`, `thompson_2d_superlinear_gate_work`, `expander_2d_vlsi_any_layout_lower_bound`):**
   - For any wire bandwidth $b$ bits/edge/tick and balanced bisection information requirement $K$:
     $$K^2 \le 4 b^2 \cdot A \cdot T^2 \qquad \text{and} \qquad A \cdot K^2 \le 4 b^2 \cdot (A \cdot T)^2.$$
   - For any linear-area chip ($A \ge N$) solving an expander instance ($K = \Omega(\alpha N)$), total chip gate-work MUST satisfy $A \cdot T = \Omega(\alpha N^{3/2} / b)$ — **strictly superlinear even with unbounded 2D parallelism**.
4. **3D Physical Universe Volume-Time & Superlinear Work Theorems (`physical_3d_V2T3_lower_bound`, `physical_3d_superlinear_work`, `expander_3d_physical_any_layout_lower_bound`):**
   - For any 3D physical computer of volume $V$:
     $$K^3 \le 27 b^3 \cdot V^2 \cdot T^3 \qquad \text{and} \qquad V \cdot K^3 \le 27 b^3 \cdot (V \cdot T)^3.$$
   - For any linear-volume 3D computer ($V \ge N$) on an expander instance, total 3D work MUST satisfy $V \cdot T = \Omega(\alpha N^{4/3} / b)$.

## Honest Scope
- These bounds are **unconditional** for every physically embedded 2D or 3D computer (sequential OR massively parallel!). They do **not** establish a lower bound for the abstract unit-cost RAM model, precisely because abstract RAM indirect addressing behaves like an infinite-dimensional expander interconnect with bisection width $\Omega(N)$ rather than $O(N^{1-1/k})$.

## Artifacts
- Lean proof: `lean/ThompsonVlsiAnd3dVolumeRamBound.lean`
- Audit: `audits/thompson_vlsi_and_3d_volume_audit.py`
