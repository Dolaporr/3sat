# One Missing Syndrome Bit, Exclusive-Region DNF Difference, and k-Wise Uniform Fibers (Batch 157)

## Scope and Role in the Moonshot Campaign

Batch 157 (`lean/OneMissingSyndromeBitAndExclusiveRegion.lean`, `961` pure Lean 4.19.0 core lines, zero imports, zero Mathlib, zero `Classical`, zero warnings) provides the complete kernel-verified foundation for `notes/one-missing-syndrome-bit-after-arbitrary-preprocessing.md` and `notes/one-sat-verdict-with-arbitrary-cache-reads.md`.

In the unrestricted-RAM moonshot program, this batch pins down the exact quantitative wall for **arbitrary-preprocessing syndrome / SAT-verdict decision trees with bounded online raw-input probes**:

- An unrestricted preprocessing algorithm may inspect the entire `n`-bit input `x` and write an arbitrary `s`-bit advice/cache string `a(x) ∈ {0,1}^s` with `s < r` (at least one syndrome bit missing from the cache).
- The online evaluator receives `a(x)` plus at most `t` adaptive raw-input bit probes (or `u` `b`-bit word probes) and must recover the `r`-bit linear syndrome `A x ∈ F_2^r` (or a SAT verdict supported on a high-dual-distance code).

## Machine-Verified Theorems (`lean/OneMissingSyndromeBitAndExclusiveRegion.lean`)

1. **Adaptive Probe-Tree Cylinder Replay & Cross-Syndrome Disjointness (`runTree_cylinder_replay`, `marked_cylinders_disjoint_across_syndromes`)**
   - Formalizes arbitrary adaptive raw-probe trees (`ProbeTree`) together with their leaf cylinders.
   - Proves that every input matching the queried coordinates along a root-to-leaf path replays the exact same leaf verdict (`runTree_cylinder_replay`).
   - Proves that marked cylinders answering distinct syndromes `y₁ ≠ y₂` under the same advice `a` are pairwise disjoint (`marked_cylinders_disjoint_across_syndromes`).

2. **Exclusive-Region DNF-Difference Identity (`exclInd_eq_unique_hit`, `exclInd_sum_le_one`, `exclInd_total_mass_le_N`)**
   - Defines for any family of cylinder unions `{E_z}` the exclusive-region indicator `G_y = 1_{⋃_z E_z} - 1_{⋃_{z ≠ y} E_z}`.
   - Proves `G_y(x) = 1` if and only if `x` hits `E_y` and hits no other `E_z` (`z ≠ y`), so `∑_y G_y(x) ≤ 1` pointwise and `∑_x ∑_y G_y(x) ≤ N`.
   - Crucially, `G_y` is the difference of two width-`t` DNFs, so any distribution that `ε`-fools width-`t` DNFs fools `G_y` to within `2 ε`.

3. **Exact `k`-Wise Uniformity of Linear-Code Fibers (`linear_code_fiber_kwise_uniform`)**
   - Uses constructive pure-`Int` Walsh-Hadamard orthogonality (`binary_walsh_ortho`) on `F_2^n` and `F_2^r`.
   - Proves that if every nonzero linear combination of the `r` parity-check rows `rows 0, ..., rows (r - 1)` has Hamming weight at least `Δ`, then for EVERY syndrome `y < 2^r`, EVERY subset `S` of coordinates with `|S| < Δ`, and EVERY pattern `pat`,
     $$2^r \cdot 2^{|S|} \cdot \bigl|\{x \in \mathbb{F}_2^n : A x = y \text{ and } x|_S = \text{pat}|_S\}\bigr| = 2^n.$$
   - Therefore every syndrome fiber `A x = y` is **exact `(Δ - 1)`-wise uniform** (and by Braverman/Tal, fools width-`t` DNFs whenever `Δ - 1` exceeds the polylog threshold in `t` and `1/ε`, yielding the `Ω(√N / log N)` raw-probe lower bound once `s ≤ r - 1`).

4. **Cleared-Integer Missing-Syndrome-Bit Transfer & Word-Refinement Term Bound (`missing_syndrome_bit_transfer`, `word_refinement_term_bound`)**
   - Proves the exact cleared-integer transfer inequality over all `2^s` cache states `a` and `2^r` syndromes `y`:
     $$2^r \cdot B \cdot \sum_{a, y} \mathrm{cheapCnt}(a, y) \le 2^s \cdot (B + 2 \cdot U \cdot \mathrm{epsNum}) \cdot N,$$
     i.e., the cheap-query fraction satisfies `γ_t ≤ 2^{s - r} (1 + 2 U ε)` — strictly bounded away from `1` as soon as `s ≤ r - 1` and `2 U ε < 1` (even a single missing syndrome bit blocks `o(√N / log N)` online probes!).
   - Proves the word-level refinement bound `∑_{j ≤ u} C(m, j) 2^{b j} ≤ (m · 2^b + 1)^u`, which controls the active-syndrome count `U` when probes read `b`-bit words rather than single bits.
   - Includes a kernel-decided concrete witness (`sample_missing_syndrome_and_hamming_3wise_verified`) verifying the `[7, 3, 4]` simplex parity-check dual distance `Δ = 4` and exact `2`-wise uniform fibers on the `[3, 1, 3]` code.

## Independent Verification

- Audit: `audits/one_missing_syndrome_bit_audit.py` — **ALL 4 CHECKS PASSED**:
  1. Pure Lean 4.19.0 core static purity + clean zero-warning compilation (`961` lines).
  2. Live adaptive `ProbeTree` cylinder replay + cross-syndrome disjointness + exclusive-region DNF-difference identity across `100` random overlapping families.
  3. Exhaustive `[7, 3, 4]` simplex / `[7, 4, 3]` Hamming code verification across all `8` fibers of size `16` and all `3,032` `(mask, pattern)` cylinders of size `≤ 3`.
  4. Missing-syndrome-bit transfer bound (`50` trials) and word-refinement term bound (`498` `(m, b, u)` tuples).

## Honest Scope Distinction

This theorem unconditionally rules out sub-`√N / log N` online raw-input probes after **arbitrary** `< r`-bit preprocessing for explicit linear-syndrome / high-dual-distance SAT families. It does **not** by itself yield a superlinear `3-SAT` time lower bound on unrestricted deterministic word RAMs, because an unrestricted RAM can read and process the input online without being restricted to a `(< r)`-bit preprocessed cache followed by `o(√N / log N)` probes.
