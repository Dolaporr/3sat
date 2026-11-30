# Batch 86 — First-Principles Pure-`Nat` Erdős–Rado Sunflower Lemma & Razborov Monotone Circuit Plucking Engine

## Summary

In [ErdosRadoSunflowerAndRazborovPlucking.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/ErdosRadoSunflowerAndRazborovPlucking.lean) (pure Lean 4.19.0 core, **zero Mathlib, zero Classical axioms, zero real numbers, zero probability measure, zero `sorry`, zero `admit`, zero warnings**), we formalize both **the Erdős–Rado (1960) Sunflower Lemma** and **Razborov's (1985) Monotone Circuit `OR`-Plucking Approximation Engine** completely constructively in `Nat` arithmetic.

## Core Formalized Results

1. **Strictly Sorted Finite Sets (`IsSorted`, `insertSorted`, `eraseSorted`):**
   - Exact list extensionality (`sorted_ext`), `Nodup`, and exact length/inverse laws (`eraseSorted_length_of_mem`, `insertSorted_eraseSorted`, `eraseSorted_insertSorted`).
2. **Constructive Erdős–Rado (1960) Sunflower Lemma (`erdos_rado_sunflower_lemma`):**
   - Greedy maximal pairwise-disjoint subfamily (`greedyDisjoint`), covering maximality (`greedyDisjoint_maximal`), exact union-size bounds (handling both `[] ∉ F` and `[] ∈ F` with zero slack!), and constructive hitting-set pigeonhole (`exists_heavy_elem`).
   - **Main Theorem:** For every `w : Nat`, `r ≥ 1`, and any `Nodup` family `F` of strictly sorted sets of size `≤ w`:
     $$|F| > w! \cdot (r - 1)^w \implies \exists K, P \subseteq F \text{ with } |P| = r,\; |K| \le w,\; \mathrm{IsSunflower}(K, P).$$
3. **Exact Pure-`Nat` Disjoint-Block Independence Lemma (`count_disjoint_blocks_exp_bound`):**
   - Via the bit-flip involution `flipBitAt`, proves `filter_ignore_bit_half`, `filter_block_not_all_one_exact`, and the multi-block exponential decay bound: for pairwise-disjoint `Nodup` sets $D_1, \dots, D_r \subseteq [0, N)$ of size $\le w$,
     $$|\{x \in \{0,1\}^N \mid \forall i,\; \neg(\forall v \in D_i, x_v = 1)\}| \cdot (2^w)^r \le 2^N \cdot (2^w - 1)^r.$$
4. **Razborov (1985) Monotone Approximator `OR`-Plucking Engine:**
   - `pluck_zero_false_negatives`: replacing an `r`-sunflower `P ⊆ M` by its core `K` introduces **zero false negatives** on every input `x`.
   - `pluck_false_positive_exp_bound`: a single plucking step introduces false positives on at most a $(1 - 2^{-w})^r$ fraction of $\{0, 1\}^N$:
     $$|\mathrm{pluckErrors}(N, P, K)| \cdot (2^w)^r \le 2^N \cdot (2^w - 1)^r.$$
   - `razborov_iterate_pluck_to_erdos_rado`: iterating `OR`-plucking on any monotone `w`-DNF `M` (`r ≥ 2`) terminates in $\le |M|$ steps with a compact approximator `M'` of size **`≤ w! · (r - 1)^w`**, **zero false negatives**, and total false positives bounded by $|M| \cdot 2^N (2^w - 1)^r / (2^w)^r$.

## Executable Audit & Honest Scope

- Executed [erdos_rado_sunflower_razborov_plucking_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/erdos_rado_sunflower_razborov_plucking_audit.py): verified constructive Erdős–Rado sunflower extraction across 60 random & empty-set-boundary families, and exhaustively audited Razborov iterative `OR`-plucking across 30 monotone $w$-DNFs and `15,360` Boolean evaluations with 0 false negatives and 100% exponential false-positive bounds satisfied.
- **Model scope & barrier honesty:** Razborov's method of approximations proves superpolynomial (and Alon–Boppana exponential) lower bounds for **monotone** circuits (e.g., `CLIQUE` and `PERFECT MATCHING`), and fails on non-monotone circuits because `NOT` gates break the zero-false-negative monotonicity invariant (as Tardos's exponential monotone-vs-general gap demonstrates). Extending this to unrestricted non-monotone circuits or deterministic abstract-RAM 3-SAT remains open.
