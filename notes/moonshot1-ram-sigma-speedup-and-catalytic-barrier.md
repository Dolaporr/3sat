# Moonshot #1: RAM $\Sigma_k$ Speedups, Offline 2-Permutation Memory Checking, and the Cook–Mertz / Williams Expander Wall

**Date:** 30 November 2026  
**Lean proof:** [`lean/RamSigmaSpeedupAndCatalyticBarrier.lean`](../lean/RamSigmaSpeedupAndCatalyticBarrier.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/ram_sigma_speedup_catalytic_audit.py`](../audits/ram_sigma_speedup_catalytic_audit.py) (all 3 checks passed)

---

## 1. Summary of Findings

We formalize the exact mathematical structure — and exact technical walls — of **Moonshot #1** (proving `3-SAT ∉ DTIME_RAM(O(n))` by combining Grandjean's linear-time RAM reduction with constant-alternation $\Sigma_k$ time speedups, offline RAM memory-checking, and Cook–Mertz (STOC 2024) / Williams (STOC 2025) $\sqrt{t \log t}$ space simulation):

1. **Alternation-Collapse Master Criterion (`alternation_collapse_from_linear_sat`, `ram_sigma_speedup_implies_superlinear_sat`):**  
   If `3-SAT ∈ DTIME_RAM(O(n))` (which via Grandjean's linear-time RAM reduction collapses one quantifier level `Sigma (k+1) T → Sigma k (c * T)` with constant blowup `c`), then by induction `Sigma k T ⊆ DTIME (c^k * T)`. Consequently, **any** $\Sigma_k$-speedup `DTIME T ⊆ Sigma k T_sub` with $c^k T_{\text{sub}} \le T_{\text{small}}$ directly contradicts the Deterministic Time Hierarchy Theorem (`DTIME T ⊈ DTIME T_small`), immediately yielding **`3-SAT ∉ DTIME_RAM(O(n))`**.

2. **Exact Offline 2-Permutation RAM Memory-Checking Equivalence (`globally_consistent_iff_all_addr_local`):**  
   A chronological length-$T$ RAM trace `tr : List MemEvent` satisfies global `lastWrite` memory semantics **if and only if** for every address $a$, its time-ordered projection `filterAddr a tr` satisfies purely **adjacent-pair local consistency** (`SameAddrLocalConsistent`). Sorting the trace by `(addr, time)` completely eliminates indirect random addressing — reducing global RAM verification to (i) local chronological CPU checks, (ii) local adjacent-pair address-order checks, and (iii) a single **permutation/multiset equivalence check**.

3. **Cook–Mertz / Williams Block-RAM Space Phase Transition & Expander Wall (`cook_mertz_block_space_amgm`, `cook_mertz_explicit_dag_expander_wall`):**  
   For a $T$-step RAM partitioned into $q = \lceil T / b \rceil$ time-blocks of size $b$ with block-dependency fan-in $d$ and word width $w$:
   - Implicit dependency graph (`S = d b w + q log T`): $4 d w T \log T \le S^2 \implies S = \Omega(\sqrt{d w T \log T})$ (matching Williams' $\tilde{O}(\sqrt{T})$ at $d = O(1)$ for multitape TMs and degrading to $\Omega(T)$ at $d = \Theta(T / (w \log T))$).
   - Explicit block-pointer DAG (`S = d b w + d q log T`, storing $d$ block pointers per block): $T^2 \le S^2$ as soon as $T \le 4 d^2 w \log T$, i.e. **$d \ge \sqrt{T / (4 w \log T)}$** — the exact **RAM expander wall** where storing non-oblivious memory pointers destroys all sublinear space savings.

4. **Deterministic $\Sigma_3$ Short-Commitment Collision Barrier (`sigma3_commitment_collision_barrier`):**  
   A natural attempt to beat $O(T)$ witness length in $\Sigma_3\text{-}\mathrm{TIME}_{\mathrm{RAM}}(\sqrt{T})$ is to have $\exists_1$ write $O(T/b)$ block boundary states + short $o(T)$-bit memory commitments, $\forall$ pick one block $k$, and $\exists_2$ supply the $b$ local reads in block $k$. We prove by first-principles pigeonhole (`fin_card_le_of_inj`) that **any** deterministic commitment compressing $M$ local histories into $H < M$ states has distinct colliding histories `x ≠ y` with `commit x = commit y`, allowing an unbounded $\exists_2$ prover to forge reads — pinning down why offline multiset memory-checking works for **interactive/randomized** verifiers (`AM`/`IP`, where challenge $z$ is chosen *after* commitment) rather than deterministic $\Sigma_3$ without extra dependency structure.

---

## 2. Exact Crack Identified for Further Attack

The single sharpest open crack emerging from Moonshot #1 is **structured-dependency / small-separator RAMs** (where the RAM's memory-access graph has block fan-in $d = o(\sqrt{T / \log T})$ or small treewidth/separator $s(T)$, allowing Cook–Mertz catalytic simulation in $o(T)$ space and feeding directly into FLMV time-space tradeoffs) — together with whether **interactive/PCP-compressed permutation checks** can bridge the gap between `DTIME(t)` and `MA`/`AM`-time speedups.
