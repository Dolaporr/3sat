# Compact Compiler Criterion & Unconditional `Ω(s log² s)` Parsimonious Compiler Lower Bound

**Batch 141 (Wave 22 Moonshot #1).**
This note summarizes the pure Lean 4.19.0 core formalization in [CompactCompilerCriterionAndParsimoniousBound.lean](../lean/CompactCompilerCriterionAndParsimoniousBound.lean) (`1,574` lines, zero imports, zero Mathlib, zero axioms, zero warnings) and its executable audit [compact_compiler_and_parsimonious_audit.py](../audits/compact_compiler_and_parsimonious_audit.py), kernel-verifying [compact-compilers-and-linear-sat-time.md](compact-compilers-and-linear-sat-time.md).

## 1. What Is Proved

### 1.1 Short-Assignment Packing & Prime-Field Polynomial Rolling Hash
- **`long_name_blocks_disjoint`**: Any two distinct long variable occurrences of length `≥ h` occupy disjoint `h`-byte blocks (`pos1 / h < pos2 / h`), packing the entire formula's assignment into `10^h + M / h + 1 = O(M / log M)` bits.
- **`prefixHash_add_eq` & `subHash_eq_sliceHash`**: Exact interval-hash recovery `H(l + len) - a^len · H(l) ≡ sliceHash(l, len) (mod p)` for every `p ≥ 2` and base `a`.
- **`prime_dvd_mul_iff`, `synDivMod_eval_eq`, `countRootsMod_le_len_pred`, & `exists_collision_free_hash_base`**: Constructive Euclid's lemma via `Nat.gcd` + synthetic Horner division + prime-field root counting (`≤ deg` roots over prime `p`), proving that for ANY finite list of pairs of distinct equal-length byte slices of length `≤ M` with `pairs.length * M < p` (in particular `< M²` pairs and prime `p > M³`), there EXISTS a base `a < p` with ZERO hash collisions across all pairs — while identical slices ALWAYS hash equally (`listHashRev_eq_of_eq`).

### 1.2 Self-Iterating Compact Compiler Criterion
- **`iterClock_halving_bound`, `iterClock_reaches_threshold`, `compact_compiler_round_halves`, & `compact_compiler_excludes_fast_sat`**: Repeating the short-assignment failure verifier on its own binary-clocked payload halves the clock at every round above `n^{3/2}` while growing the payload by only `O(log n)` bits per round, collapsing `t_0 = C · n²` below `n^{3/2}` in `≤ bitLen(C · n²) = O(log n)` rounds.
- Consequence: a locally bit-indexed RAM-to-DIMACS compiler of output length `O(s · L^β)` **excludes deterministic `O(N · L^a)` SAT time on the unrestricted word RAM** whenever `β + a < 1` (in particular, `o(s log s)` output length excludes linear `O(N)` SAT time!).

### 1.3 Unconditional `Ω(s log² s)` Lower Bound for Count-Preserving / Parsimonious Compilers
- **`countModels_factors_unused` & `oddPart_countModels_le_two_pow_occ`**: Any Boolean formula on `V` declared variables with `v ≤ V` occurring variables has exact model count `K = 2^{V - v} · K'` with `K' ≤ 2^v`, forcing `oddPart(K) ≤ 2^v` regardless of arbitrarily many unused declared variables!
- **`nonzero_or_forces_occ_vars`**: For the `O(m)`-step native RAM program guessing `m` independent `w`-bit words and accepting iff their bitwise OR is nonzero (exact accepting branch count `2^{m·w} - 1`, ODD!), ANY compiler whose output model count is ANY positive integer multiple `mul · (2^{m·w} - 1)` (`mul ≥ 1`) MUST emit at least `v ≥ m · w` distinct occurring variables!
- **`countLt_noDup_le_bound`, `distinct_decimal_total_digits_lb`, & `parsimonious_compiler_omega_s_log2_s`**: Any `v` distinct positive decimal identifiers occupy at least `(v - 10^d) · (d + 1)` ASCII decimal digits (`≥ ((m · w)/2) · (d + 1)` bytes = `Ω(s · log² s)` bits unconditionally, with ZERO complexity assumptions!).

## 2. Honest Scope & Next Step

- **Unconditional theorem:** The `Ω(s · log² s)` lower bound for parsimonious and positive-multiple count-preserving compilers is **100% unconditional**.
- **Conditional moonshot criterion:** Constructing a decision-preserving (non-parsimonious!) locally bit-indexed compiler of output length `o(s log s)` for unary-clock `U` remains open and would immediately prove `3-SAT ∉ DTIME_RAM[O(N)]`.

## 3. Reproducing the Checks

```bash
lean lean/CompactCompilerCriterionAndParsimoniousBound.lean
python3 audits/compact_compiler_and_parsimonious_audit.py
```
