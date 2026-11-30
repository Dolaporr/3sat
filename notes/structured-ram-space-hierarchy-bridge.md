# Moonshot #1 Deep Dive: Bounded-Fan-In RAM Space-Hierarchy Bridge & Exact Williams-vs-FLMV Crossing (`c_cross ≈ 1.1654`)

**Date:** 30 November 2026  
**Lean proof:** [`lean/StructuredRamSpaceHierarchyBridge.lean`](../lean/StructuredRamSpaceHierarchyBridge.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/structured_ram_space_hierarchy_audit.py`](../audits/structured_ram_space_hierarchy_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

We bridge **Moonshot #1** (Williams STOC 2025 $\mathrm{DTIME}(t) \subseteq \mathrm{SPACE}(\sqrt{t \log t})$ + Cook–Mertz block-fan-in RAMs from [`notes/moonshot1-ram-sigma-speedup-and-catalytic-barrier.md`](moonshot1-ram-sigma-speedup-and-catalytic-barrier.md)) with the **FLMV Corollary 5.8** time-space lower bounds from [`notes/crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md`](crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md):

1. **Pure-Space-to-Time Lower-Bound Transfer (`space_sim_transfers_space_lb_to_time_lb`, `sat_linear_refuted_by_ntime_space_lb`):**  
   Any space simulation $\mathrm{DTIME}(T) \subseteq \mathrm{SPACE}(S_{\text{sim}})$ — even with exponential simulation time (no simultaneous `TISP` needed!) — transfers any pure space lower bound $\neg\,\mathrm{SPACE}(S_{\text{sim}})(L)$ directly into $\neg\,\mathrm{DTIME}(T)(L)$. Via Williams (2025), proving the **pure space lower bound** `3-SAT ∉ SPACE(n^{1/2 + ε})` (zero time constraint) immediately implies `3-SAT ∉ DTIME(n^{1 + ε})` on multitape TMs and $O(1)$-fan-in RAMs.

2. **Bounded-Fan-In RAM Superlinear `SPACE(n)` Curves (`implicit_dag_fanin_superlinear_curve`, `explicit_dag_fanin_superlinear_curve`):**  
   Generalizing Williams' space-hierarchy separation (`space_hierarchy_yields_structured_ram_time_lb`) to RAMs whose block-dependency graph has fan-in $d = T^\beta$:
   - **Implicit-DAG RAM:** $\mathrm{SPACE}(n) \not\subseteq \mathrm{RAM}_{\text{imp}}(n^c, n^{c\beta})$ for every $c < \frac{2}{1 + \beta}$ (**strictly superlinear for every $\beta < 1$**; e.g. $\beta = 0 \to 1.99$, $\beta = 1/4 \to 1.59$, $\beta = 1/2 \to 1.33$, $\beta = 3/4 \to 1.14$).
   - **Explicit-DAG RAM:** $\mathrm{SPACE}(n) \not\subseteq \mathrm{RAM}_{\text{exp}}(n^c, n^{c\beta})$ for every $c < \frac{2}{1 + 2\beta}$ (**strictly superlinear for every $\beta < 1/2$**; hitting the exact Batch 21 expander wall $c = 1$ at $\beta = 1/2$).

3. **Exact Knife-Edge vs. Crossing Against FLMV (`flmv_exact_half_space_boundary`):**  
   - Against 2-round FLMV ($c(c - 1) + (c + 1) d < 1$), square-root space $d = c / 2$ sits on the exact knife-edge at $c = 1, d = 1/2$ and misses for every $c \ge 1$.
   - Against multi-round FLMV Corollary 5.8 ($\sigma < (c + 2 - c^3) / (2 c^2)$), $d = c / 2$ sits **strictly inside the forbidden zone** iff $2 c^3 < c + 2$, with exact crossing root **$c_{\text{cross}} \in (1.16, 1.17)$ ($c_{\text{cross}} \approx 1.1654$)**! Thus making Williams (2025) simultaneous (`TISP(n^c, n^{c/2 + o(1)})`) — even only up to $c = 1.16$ — would immediately prove `3-SAT ∉ DTIME(n^{1.16})` on multitape TMs and bounded-fan-in RAMs.
