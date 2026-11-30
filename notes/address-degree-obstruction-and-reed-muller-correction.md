# Address-Degree `Ω(log t)` Obstruction, Ordered-Descent Recovery, & Binary Reed–Muller Local Correction

**Batch 142 (Wave 22 Moonshot #2).**
This note summarizes the pure Lean 4.19.0 core formalization in [AddressDegreeObstructionAndReedMullerCorrection.lean](../lean/AddressDegreeObstructionAndReedMullerCorrection.lean) (`1,213` lines, zero imports, zero Mathlib, zero axioms, zero warnings) and its independent executable audit [address_degree_and_reed_muller_audit.py](../audits/address_degree_and_reed_muller_audit.py), kernel-verifying the combinatorial, algebraic, and delayed-diagonal core of [algebraic-degree-of-a-compact-physical-sat-indexer.md](algebraic-degree-of-a-compact-physical-sat-indexer.md).

## 1. What Is Proved

### 1.1 Exact Ordered-Descent Complexity, `F_2` Subset Möbius Inversion, & Grouped Anchored Decomposition
- **`weightedBinom_succ_succ` & `ordered_descent_visits_le`**: Proved the exact pure-`Nat` Pascal identity `W(m + 1, j + 1) = W(m, j) + W(m, j + 1)` for `W(m, j) = ∑_{r=0}^m 2^{m - r} · C(r, j)` (with base column `W(m, 0) + 1 = 2^{m+1}`), yielding the exact ordered-descent entry-visit bound
  $$\sum_{r=0}^{m} 2^{m - r} S(r, d) \le 2^{m + 1}(d + 1)$$
  for ALL `m, d : Nat` with zero infinite series or real-number imports.
- **`mobiusF2_involution`, `submask_le_val`, & `lowDeg_recovered_from_lowWeight`**: Proved the exact `F_2` subset Möbius involution `evalANF n (mobiusF2 n f) x = f x`, guaranteeing that any degree-`≤ d` Boolean function on `{0,1}^n` is uniquely and constructively recovered from its `S(n, d)` queries at Hamming weight `≤ d` (with submasks always `≤ x`, so zero-padding past `[0, M)` never corrupts valid physical bits).
- **`anchored_telescoping` & `grouped_decomp_of_annihilated`**: Proved the exact telescoping identity `f ⊕ anchoredSum Z c f = prodDrop Z c f`, so any function annihilated by `∏_{j<c}(I ⊕ Z_j)` (every degree-`< c` function across `c` coordinate groups) admits exact `O(c)`-operation random-access reconstruction `f = ⊕_{i=0}^{c-1} Z_i ∏_{j<i}(I ⊕ Z_j) f`.

### 1.2 Binary Reed–Muller Disjoint `k`-Flat Local Correction
- **`evalAffine_xor_flat_zero` & `lowDeg_xor_flat_zero`**: Proved via hybrid factor-by-factor telescoping that EVERY `F_2`-polynomial of degree `< k` sums to `0` (`false`) over EVERY affine `k`-flat `x ⊕ span(b_0, …, b_{k-1})`.
- **`lowDeg_punctured_flat_recovers`, `flat_vote_exact_if_clean`, & `reed_muller_local_correction_exact`**: Whenever `f` differs from a degree-`< k` polynomial `g` on at most `e` points, strict majority over `N ≥ 2e + 1` pairwise-disjoint (outside `0`) punctured `k`-flats recovers **`g(x)` EXACTLY** — even if `x` itself is corrupted! Kernel-verified live via `decide` on `F_4`-generated 3-flats in `F_2^4` (`sample_address_degree_and_reed_muller_verified`).

### 1.3 Delayed-Diagonal `Ω(log t)` Address-Degree Obstruction & Piecewise Low-Degree Criterion
- **`compact_indexer_omega_log_t_degree`**: For any compact locally bit-indexed SAT file (`M ≤ A·t`) deciding the unary delayed diagonal `H`, setting quota `p* = 4 K_0 + 1` forces every sufficiently late assigned interval to contain a length `n` with `F_2` address-degree `> L(n) / p* = Ω(log t)`.
- **`piecewise_exponent_margin_covers_K123` & `piecewise_low_degree_excludes_poly_sat`**: Existence of a compact piecewise `o(log t)`-degree representation with `max(α, γ, λ) < 1 / K` (e.g. `1/4` simultaneously covering `K = 1, 2, 3`) excludes deterministic `O(N^K)` SAT RAMs.

## 2. Reproducing the Checks

```bash
lean lean/AddressDegreeObstructionAndReedMullerCorrection.lean
python3 audits/address_degree_and_reed_muller_audit.py
```
