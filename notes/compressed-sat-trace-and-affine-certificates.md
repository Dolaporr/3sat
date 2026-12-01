# Compressed SAT Trace Lower Bounds & Exact Affine Certificates for Dense `𝔽_4` SAT Families

**Batch 186 (Wave 31 Moonshot #1)** — Pure Lean 4.19.0 core formalization (`680` lines, zero imports, zero warnings):
- Proof: [`lean/CompressedSatTraceAndAffineCertificates.lean`](../lean/CompressedSatTraceAndAffineCertificates.lean)
- Audit: [`audits/compressed_sat_trace_affine_certs_audit.py`](../audits/compressed_sat_trace_affine_certs_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes BOTH `lean/WeightedWordTrace.lean` and `lean/DenseSatFiberCounts.lean`, kernel-verifying ALL core theorems of:
- `notes/what-a-compressed-sat-trace-must-account-for.md`
- `notes/affine-certificates-for-a-dense-sat-verdict.md`

### 1. Compressed SAT Trace — Three-Character Cancellation, Kraft Budget, & Order-Comparison Norm
- `three_char_omitted_pair_identity` & `majority_unique_exceptional_pair`: Exact 4-term signed character identity on `Bool × Bool` and unique exceptional pair `(!s, !s)` of `Maj(D₀, D₁, s)`.
- `omitted_pair_leaf_mass_bound` & `kraft_weighted_budget_ineq`: Discrepancy leaf bound `M ≤ 3 B` (Equation (1)) and cleared Kraft-weighted budget bound `(∑_{cheap} mass) · 2^H ≤ 3 · 2^b` (Equation (2)).
- `strict_order_msb_walsh_identity` & `order_block_xor_trick`: Exact `w`-bit unsigned strict-order Walsh identity `2 · [b < a] = (1 - [a = b]) - ∑_{i < w} E_i(a ⊕ b) (-1)^{a_i}` and exact order-comparison bit-extraction `a ⊕ 2^i < a ↔ bitAt a i = true`.
- `private_code_universal_ceiling`: Universal `(m + 1) / 2` average private code length for every Boolean function `F(x, y)`.

### 2. Exact `𝔽_4` Quadratic Form `Q(u, v) = ∑ u_i v_i`, Certificate Table, & Adaptive Parity Depth `m + k`
- `f4_field_and_trace_duality`: Complete `𝔽_4` field axioms, `t ≠ 0 → t⁻¹ = t²`, `Tr(d · t²) = Tr(d² · t)`, invertibility of `T(q) = (Tr(q), Tr(ω q))`, and exact one-plane fibers (`|Q = 0| = 7`, `|Q = c| = 3` summing to `0`).
- `cert_codim_extension_bounds` & `cert_codim_j1_extremes_attained`: Exact certificate codimension table `C_c(z) ∈ {m - 1, m, m + 1}` and inductive `j`-plane extension bounds `2j - 1 ≤ C_{c'}(z') - C_c(z) ≤ 2j + 1` (exact `2j` on zero extension; both extremes attained at `j = 1`).
- `exact_fq_fiber_count_dyadic` & `parity_tree_exact_depth_m_plus_k`: Over `K = 𝔽_{2^k}` with `m = k h`, BOTH `|{Q = c}|` and its complement equal `2^{m - k} · (odd)`, proving every correct parity decision tree has BOTH an accepting leaf and a rejecting leaf of depth `≥ m + k`.
- `packed_j_lane_transform_verified`: Direct kernel verification of the little-endian byte-lane `J`-transform `((Y >>> 8) &&& E) ||| (((Y <<< 8) ^^^ Y) &&& O)`.

## Scope & Scientific Honesty
These results establish exact limits on compressed decision-tree / private-code SAT traces (`m/2 - o(m)` matched by `(m+1)/2` universal ceiling and `m/2 + o(m)` lookup-value refinements) and exact pointwise affine certificates (`C_c(z) ∈ {m-1, m, m+1}`, adaptive parity depth `m + k`), while a packed native RAM scanner decides the fixed-core family in `O(N/w)` time.
