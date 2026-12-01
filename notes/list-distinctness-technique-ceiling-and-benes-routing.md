# List-Distinctness Technique Ceiling ($O(n \log n)$) and Constructive Beneš Routing (Batch 167)

Zero-import pure Lean 4.19.0 core formalization of
[the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md](the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md):

- **Proof:** [ListDistinctnessTechniqueCeilingAndBenesRouting.lean](../lean/ListDistinctnessTechniqueCeilingAndBenesRouting.lean) (`1,804` lines, 0 imports, 0 forbidden tokens, 0 warnings)
- **Audit:** [list_distinctness_technique_ceiling_audit.py](../audits/list_distinctness_technique_ceiling_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Lemma 1 — No-Ports Hypothesis `(H-np)` for `G_d = [AB = C over 𝔽_3]` & Rank-3 vs Rank-4 High-Bit Pinning Obstruction (§1):**
   - `f3_perm_mul_entry` & `f3_perm_restriction_eq_wire_product`: Pinning `B := P_π` and pinning the high bit of every 2-bit entry of `A, C` to `0` reduces `[AB = C over 𝔽_3]` identically to the `r = d²` independent bit wires `∀ i < d, ∀ h < d, A_{i,h} = C_{i,π(h)}`.
   - `perm_destination_uniform_bijection`: Explicit post-composition transposition involution matching bijections with `π(h) = k₁` one-to-one with bijections with `π(h) = k₂`, certifying exact uniformity over all `q = d` destinations for every source wire `(i, h)`.
   - `f3CodeEqMat_factors_rank3` & `bitPairEqMat_no_rank3_factorization` (via constructive 3-step integer Gaussian elimination `four_vectors_in_z3_dependent`): One `𝔽_3`-entry equality on 2-bit codes has exact rank 3, whereas a 2-bit wire pair `I_4` cannot factor through rank 3 over `ℤ`, proving high-bit pinning is mandatory for `(H-np)`.

2. **3-Stage Trivalent XOR/Pass Switch Gadget (`6` Trivalent Vertices, Exact `ℤ`-Tensor Contraction, §2):**
   - `trivalentSwitchTensor_pass`, `trivalentSwitchTensor_swap`, `trivalentSwitchTensor_eq_switchGadget`: Explicitly contracts the 3-stage trivalent gadget (1 copy vertex + 1 XOR/pass vertex per stage, `6` trivalent vertices total) over all internal bit assignments in `ℤ` with `{0, 1}` tables — valid over every field of every characteristic.

3. **Lemma 2 — Constructive Beneš Rearrangeability for ALL `r = 2^m` & Exact `3r(2m - 1)` Ceiling (§3):**
   - `involution_no_cross_hit`, `involution_orbit_disjoint`, `twoColorInvolutions_spec`: Constructive alternating 2-coloring of any two fixed-point-free involutions `α, β` on `{0, ..., N - 1}` via the 6-line alternating-orbit parity obstruction and pigeonhole orbit closure.
   - `benes_counts_closed_form` & `benes_r4_r8_benchmarks`: Exact closed-form formulas for every `m ≥ 1`:
     `stages = 2m - 1`, `switches = 2^{m - 1}(2m - 1)`, `trivalent vertices = 3 · 2^m · (2m - 1)`,
     certifying `r = 4 ⇒ (3, 6, 36)` and `r = 8 ⇒ (5, 20, 120)`.
   - **`benes_rearrangeable_all_pow2`**: Full constructive proof for ALL `m : Nat` (not merely `r = 4, 8`) that EVERY permutation `π` of `r = 2^m` wires is realized by setting only the vertex tables of the fixed Beneš topology.
   - **`no_ports_technique_ceiling`**: Any lower bound proved solely from `(H-np)` on `r = 2^m` bits (`m ≥ 1`) satisfies `B ≤ 3 r (2m - 1) < 6 r m = O(r log r)`.

4. **Characteristic-3 Cell Indicator Identity & `1 + (d + 1)²` Selector Expansion (§4):**
   - `char3_cell_indicator_exact`, `char3_cell_selector_expansion`, `char3_cell_choices_benchmarks`: Proves `[a · b = c (mod 3)] = (1 + 2 (a · b - c)²) mod 3` expands into `1 + (d + 1)²` bilinear selector terms over `𝔽_3` (certifying `d = 1, 2, 3 ⇒ 5, 10, 17` choices per cell), each touching at most 2 entries of `A` and 2 entries of `B`.

5. **Ports-Branch Cap, Lemma 3 One-Hot Wire Obstruction, & Route A Characteristic-Sensitive Thresholds (§5):**
   - `ports_branch_tag_ceiling`: Caps the `(H-p)` branch at `O(t N h²) = O(n log n)` via AKS sorting of `Tag(h, h)^{⊗ t}`.
   - `one_hot_tag_wire_obstruction`: Proves feeding `N = 2^h` tags as one-hot rows of `A` forces `d² ≥ N² > C · N · h²` exterior wires (and `d² > 2^h · h²` for all `h ≥ 5`).
   - `route_a_threshold_comparison`: Separates both SAT projections (`Θ(d² log d)` and linear `Θ(d²)`) against the `O(n log n)` ceiling and the characteristic-3 `O(d² log² d)` upper bound, proving any superlinear SAT time bound via `G_d` must use a **characteristic-sensitive** lower-bound technique beating `K = 3` (journal projection) or `K = 2` (linear projection) against the known `c_lin = 2` simulation.
