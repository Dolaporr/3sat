# `L1S0A3B2 C:AAAL` Shape 3 Complete Superlinear Resolution (`180 / 180 = 100%` Shape 3 -> `95.69%` Total `C:AAAL`)

**Summary.** Resolves **ALL `180 / 180` (`100%`!)** remaining `openS3TriangularDrift` tuples of `L1S0A3B2 C:AAAL` Shape 3 (`p ← F(p, y); y ← G(x, z); z ← f(z)`) with an **unconditional superlinear $\Omega(N \log N / \log \log N)$ time lower bound** (refuting linear time $T \le c \cdot N$ for **every** constant $c \in \mathbb{N}$!). Together with Batch 34's `10` quadratic Shape 1 `G = rsub` tuples, this lifts total `L1S0A3B2 C:AAAL` resolution from `92.61%` (`5,718 / 6,174`) to **`95.69%` (`5,908 / 6,174`)** (`5,682` closed + `226` superlinear/quadratic; Shape 3 is now **`2,058 / 2,058 = 100.00%` resolved**!).

## Core Proof Mechanism (`lean/AaalShape3SuperlinearLowerBound.lean`)

1. **MSB Half-Space Obliviousness & 3-Bit Hidden State (`evalF_mod_H`, `evalG_mod_H_independent_of_x`, `shape3_msb_mod_H_public`):**
   - Set $H = 2^m$, $Q = 2 H$, and encode a 1-bit-per-word input file in the MSB (`M[a] ∈ {0, H}` for $a < L \le H$, `M[a] = 0` for $a \ge H$).
   - Across **all 6 cyclic orderings**, **all `F ∈ {add, sub, rsub}`**, **all `G ∈ {add, sub, rsub, bor, bxor}`**, and **all `f ∈ {addc, subc}`**, the projection `(p_t % H, y_t % H, z_t)` evolves via a **100% memory-independent public trajectory `runS3Pub`**!
   - The machine's entire hidden state at every step `t` is strictly **3 bits** (`p_t / H, y_t / H, x_t / H ∈ {0, 1}`, plus 1 halted bit = **4 bits**).
2. **First-Principles Alon–Maass Epoch-Disjoint Pigeonhole Lower Bound (`light_cells_ge_half`, `oblivious_disjoint_epoch_lb`, `oblivious_superlinear_refutes_every_linear_c`):**
   - For any linear-time bound $T \le c \cdot N$, at least $N / 2$ "light" cells are visited $\le d = 2 c$ times.
   - Splitting $[0, T)$ into $R = 16 c^2 + 1$ epochs, two applications of pigeonhole extract two **epoch-disjoint** subsets $U_1, U_2$ (`S_1 ∩ S_2 = ∅`, $|S_1|, |S_2| \le d$) each of size $\ge \frac{N}{4 (R+1)^d}$.
   - Placing Alice's bits on $U_1$ and Bob's bits on $U_2$ (chosen non-adaptively from the public trajectory!) allows at most $2 d$ Alice$\leftrightarrow$Bob epoch switches carrying $\le 2 d \cdot 4 = 8 d$ bits total — unconditionally refuting $T \le c \cdot N$ for all sufficiently large $N$ and yielding $T = \Omega(N \log N / \log\log N)$!

## Artifacts
- Lean proof: `lean/AaalShape3SuperlinearLowerBound.lean`
- Audit: `audits/aaal_shape3_superlinear_audit.py`
