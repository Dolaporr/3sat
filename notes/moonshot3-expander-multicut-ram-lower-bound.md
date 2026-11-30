# Moonshot #3: Expander 3-SAT Multi-Cut Information Bottlenecks & Bounded-Jump RAM Lower Bounds

**Date:** 30 November 2026  
**Lean proof:** [`lean/ExpanderMultiCutRamLowerBound.lean`](../lean/ExpanderMultiCutRamLowerBound.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/expander_multicut_ram_audit.py`](../audits/expander_multicut_ram_audit.py) (all 3 checks passed)

---

## 1. Summary of Findings

We execute **Moonshot #3** — generalizing our single-cut unrestricted-RAM tradeoffs ([`notes/crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md`](crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md)) from a single static Alice/Bob cut (defeated in $O(N)$ time by zip-comparison interleaving) to **expander-graph 3-SAT / Tseitin instances across all balanced cuts simultaneously**:

1. **Exact Discrete Integral Identity (`absDiff_eq_sum_cuts`, `total_layout_span_eq_sum_cut_sizes`):**  
   For *any* graph $G = (V, E)$ and *any* memory layout $\mathrm{pos} : V \to [0, n)$, the total wire span $\sum_{(u,v) \in E} |\mathrm{pos}(u) - \mathrm{pos}(v)|$ equals the exact sum of cut sizes $\sum_{c < n} |\partial_E(\{v \mid \mathrm{pos}(v) \le c\})|$.

2. **Universal Expander Linear-Layout Span Lower Bound (`expander_layout_span_lower_bound`):**  
   If every prefix cut $c < m$ ($m = n / 2$) satisfies $\alpha_{\text{den}} \cdot |\partial_E(S_c)| \ge \alpha_{\text{num}} \cdot (c + 1)$, then **every** memory layout — regardless of how cleverly clauses or variables are interleaved — suffers quadratic total wire span:
   $$2 \alpha_{\text{den}} \cdot \sum_{(u,v) \in E} |\mathrm{pos}(u) - \mathrm{pos}(v)| \ge \alpha_{\text{num}} \cdot m (m + 1) = \Omega(\alpha n^2).$$
   As audited in Check 1, while interleaving collapses 1D equality's wire span from $1{,}024 \to 32$ ($O(n)$), a 6-regular expander maintains $\Omega(n^2)$ span across every layout.

3. **Multi-Cut Bounded-Jump RAM Lower Bound (`trace_total_cuts_crossed_bound`, `expander_multicut_bounded_jump_ram_bound`):**  
   Across any RAM cursor trace of length $T$ making $J$ long-range jumps ($|p_{t+1} - p_t| > \Delta$) while all other steps are $\Delta$-local ($|p_{t+1} - p_t| \le \Delta$), total crossings across all $m$ middle cuts $[lo, lo + m)$ satisfy $\sum_{i < m} C_i \le T \cdot \Delta + J \cdot m$. Combining with the two-party crossing requirement $K - B_0 \le (C_i + 1) B$ ($B = (r + 2 S) w + c_0$) on every balanced middle cut yields:
   $$m (K - B_0) \le (T \cdot \Delta + J \cdot m + m) \cdot B.$$
   This yields a **sharp quantitative bridge between 1D Turing machines and unrestricted unit-cost RAMs**:
   - **Local-move RAMs / 1D TMs ($J = 0, \Delta = O(1)$):** Forces $T = \Omega(\alpha N^2 / ((r + 2S) w))$ — quadratic $\Omega(N^2 / \log N)$ at $S = O(1)$, and **strictly superlinear for every $S = o(N / \log N)$**.
   - **Bounded-jump RAMs ($J < (K - B_0)/(2 B)$):** Still forces superlinear/quadratic time $T = \Omega(\alpha N^2 / (\Delta (r + 2S) w))$.
   - **Unrestricted unit-cost RAMs ($J = \Theta(N)$):** The $J \cdot m \cdot B$ term absorbs $m(K - B_0)$ at $T = O(N)$, isolating **unit-cost random-access jumps ($J = \Theta(N)$) + linear dirty workspace ($S = \Theta(N)$)** as the exact wall separating expander layout geometry from unrestricted RAMs.
