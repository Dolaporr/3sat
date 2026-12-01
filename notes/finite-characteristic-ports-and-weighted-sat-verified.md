# Finite-Characteristic Ports, Disjoint-Leaf Weighted 3-SAT, and Constructive Multivariate Schwartz–Zippel (Batch 173)

Zero-import pure Lean 4.19.0 core formalization of
[finite-characteristic-ports-and-weighted-sat.md](finite-characteristic-ports-and-weighted-sat.md):

- **Proof:** [FiniteCharacteristicPortsAndWeightedSat.lean](../lean/FiniteCharacteristicPortsAndWeightedSat.lean) (`1,306` lines, 0 imports, 0 forbidden tokens, 0 warnings)
- **Audit:** [finite_char_ports_weighted_sat_audit.py](../audits/finite_char_ports_weighted_sat_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Zero-Import Field Interface & Disjoint-Leaf Sparsification Partition (§1):**
   - `FieldOps F`: Zero-import abstract field/domain interface covering every finite field `𝔽_{p^r}` (instantiated on `𝔽_5` in §5).
   - `evalCNF_negUnits_eq_not_clause` & `disjoint_leaf_partition_exact`: Deferring the negated center unit clauses `negUnits center` to every petal child guarantees every satisfying assignment lands in **EXACTLY ONE** leaf of `SparseTree` (and unsatisfied assignments land in zero leaves).
   - `weighted_sat_sum_over_leaves`: Proves `Z_F(z) = ∑_{L ∈ leaves} Z_L(z)` identically over EVERY field `FieldOps F`.

2. **Trivalent Equality-Tree & Unary-Factor `(1, z_i)` Exact Leaf Network Contraction (§2):**
   - `copyTree_vertices_plus_one_eq_leaves` & `copyTree_unique_labeling`: A binary equality copy tree on `d` leaves has `d - 1` trivalent vertices and contracts to `1` iff every leaf matches the root bit, and `0` otherwise.
   - `leaf_network_contraction_exact` & `leaf_network_volume_bound`: Contracting the closed degree-3 leaf network (copy trees + unary `(1, z_i)` weights + clause indicators) equals `weightedModelCount K v L z` over every field, with total volume `≤ 2v + 4m_L = O(v^{1 + 4α})`.

3. **Constructive Zero-Import Multivariate Schwartz–Zippel Lemma Over ANY Field (§3):**
   - `weighted_sat_is_multilinear_poly` & `unsat_weighted_count_zero`: `Z_F(z)` is an exact multilinear polynomial of degree `≤ v` (`≡ 0` when UNSAT, nonzero when SAT).
   - `evalML_split_top`, `linear_root_count_le_one`, **`multilinear_schwartz_zippel`**: Over ANY field `FieldOps F` and ANY duplicate-free domain `dom` of size `q`, every nonzero `v`-variable multilinear polynomial has at most **`v · q^{v - 1}`** roots in `dom^v`.
   - **`schwartz_zippel_one_fourth_error`**: When `4v ≤ q`, at most `1 / 4` of weight tuples in `dom^v` evaluate `Z_F(z)` to `0` on any satisfiable `F` (`4 · roots ≤ q^v`).

4. **Subexponential Exponent Arithmetic & Weak-ETH No-Ports Dichotomy (§4):**
   - `fair_bit_domain_size_ge_4v`: `8(v + 1) ≤ p^r < 2q` forces `4(v + 1) ≤ q`.
   - `subexp_ports_exponent_gap`: For ANY `0 < η = ηNum / ηDen < 1`, choosing `α = η / 8` satisfies `4α < 1` AND `(1 + 4α)(1 - η) < 1`, guaranteeing a strictly positive saving `δ_p > 0`.
   - `ports_or_no_ports_dichotomy`: Formalizes that randomized Weak ETH rules out ports in every positive characteristic, leaving `NTIME_tape(n) ≠ coNTIME_tape(n)`.
