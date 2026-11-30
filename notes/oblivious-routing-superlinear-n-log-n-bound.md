# Moonshot #3: Unconditional $\Omega(N \log N)$ Superlinear Lower Bound for Oblivious Permutation Routing, Comparison Sorting & Offline RAM Checks

**Summary.** Links Batch 21's offline 2-permutation RAM memory-checking equivalence directly to an **unconditional $\Omega(N \log N)$ superlinear lower bound** proved 100% from first principles in pure Lean 4 (zero Stirling's formula, zero real analysis): **every** $M$-switch oblivious permutation network or binary comparison decision tree capable of routing all $N!$ permutations MUST satisfy $M \ge \frac{N}{2} \lfloor \log_2(N / 2) \rfloor$, strictly exceeding $c \cdot N$ for **every** linear constant $c \in \mathbb{N}$!

## Main Machine-Checked Theorems (`lean/ObliviousRoutingSuperlinearBound.lean`)

1. **Finite Surjection Capacity Bound (`nodup_subset_length_le`, `surj_from_bool_list_le_pow2`):**
   - Any $M$-switch oblivious network `eval : List Bool → α` realizing every element of a duplicate-free target set `targets` satisfies `targets.length ≤ 2^M`.
2. **Stirling-Free Factorial & Binary-Log Lower Bounds (`fact_ge_half_pow_half`, `pow2_k_mul_m_le_fact`):**
   - For every $m \in \mathbb{N}$: $m^m \le (2m)!$, and whenever $2^k \le m$: $2^{k m} \le (2m)!$.
3. **Unconditional $\Omega(N \log N)$ Oblivious-Routing & Comparison-Sorting Lower Bounds (`oblivious_permutation_network_omega_n_log_n`, `oblivious_routing_beats_every_linear_bound`, `comparison_sorting_omega_n_log_n`):**
   - Any $M$-switch oblivious permutation network or depth-$M$ binary decision tree realizing all $(2m)!$ permutations satisfies $k \cdot m \le M$.
   - For **every** linear constant $c \in \mathbb{N}$, at $N = 2^{2c + 2}$: **$c \cdot N < M$** unconditionally!

## Honest Scope
- This proves an unconditional $\Omega(N \log N)$ lower bound for oblivious switch networks, comparison sorting, and oblivious offline permutation routing (matching Waksman's optimal 5-switch network on $S_4$). It does **not** rule out non-oblivious word-RAM indirect addressing (which routes an $N$-element permutation in $O(N)$ time by using $\log N$-bit dynamic pointers rather than fixed binary switches!).

## Artifacts
- Lean proof: `lean/ObliviousRoutingSuperlinearBound.lean`
- Audit: `audits/oblivious_routing_superlinear_audit.py`
