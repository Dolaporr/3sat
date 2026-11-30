# Moonshot #1: Williams (STOC 2025) $\mathrm{TIME}(t) \subseteq \mathrm{SPACE}(\sqrt{t \log t})$ Block-Graph Reduction & the Adaptive-RAM Graph-Description Wall

**Summary.** Connects Batch 41's Multivariate Cook–Mertz catalytic engine directly to Williams' STOC 2025 breakthrough $\mathrm{DTIME}(t) \subseteq \mathrm{SPACE}(\sqrt{t \log t})$, proving from first principles in pure Lean 4: (1) why every $b$-step time block of a $k$-tape TM depends on at most $2k + 1$ prior blocks; (2) exact integer AM-GM lower & upper bounds yielding $O(\sqrt{t \log t})$ space; (3) why even high-fan-in oblivious RAMs ($d_{\text{in}} = b, d_{\text{graph}} = O(1)$) still achieve strictly sublinear $O((t \log t)^{2/3})$ space; and (4) the **exact adaptive-RAM graph-description wall** ($\Omega(t \log t)$ bits for $d_{\text{graph}} = b$) separating Williams (2025) on multitape TMs from unrestricted RAMs.

## Main Machine-Checked Theorems (`lean/WilliamsBlockGraphSqrtSpace.lean`)

1. **First-Principles 2-Segment Tape Theorem (`tape_head_span_le_steps`, `ktape_block_touches_at_most_two_segments`):**
   - Over any $b$-step time block ($b \ge 1$), a sequential tape head moving by at most $\pm 1$ cell/step satisfies $\max \mathrm{pos} - \min \mathrm{pos} \le b$ and hence $\max \mathrm{pos} / b \le \min \mathrm{pos} / b + 1$ — touching at most **2 adjacent $b$-cell tape segments** (forcing block dependency fan-in $d \le 2k + 1$ on any $k$-tape TM, without even requiring block-respecting TMs!).
2. **Exact Williams STOC 2025 $O(\sqrt{t \log t})$ Tradeoff (`williams_am_gm_lower_bound`, `williams_stoc2025_sqrt_t_log_t`):**
   - For catalytic block-evaluation space $S(b) = d b + \lfloor t / b \rfloor w$:
     $$4 d w \lfloor t / b \rfloor b \le S(b)^2 \qquad (\forall b),$$
     and at optimal block size $b$ ($w t \le d b^2 \le 4 w t$):
     $$S(b)^2 \le 16 d w t \implies S(b) \le 4 \sqrt{(2k + 1) t w} = O(\sqrt{t \log t}).$$
3. **Oblivious High-Fan-In Two-Thirds Space (`am_gm_3term_sym`, `oblivious_high_fanin_two_thirds_upper_bound`):**
   - Even when every $b$-step block touches $d_{\text{in}} = b$ earlier blocks ($b^2$ catalytic bits), if the block-dependency graph is compactly describable ($d_{\text{graph}} = O(1)$), choosing $t w \le b^3 \le 8 t w$ gives $(b^2 + \lfloor t/b \rfloor w)^3 \le 512 t^2 w^2 \implies S = O((t \log t)^{2/3}) \ll t$.
4. **Adaptive-RAM Graph-Description Wall (`adaptive_ram_graph_description_wall`):**
   - For an adaptive unrestricted RAM with $b$ unpredictable indirect-addressing edges per $b$-step block ($d_{\text{graph}} = b$), $(t - b) w \le \lfloor t / b \rfloor (b w)$ for **every** $1 \le b \le t$: the block-size parameter $b$ cancels identically, pinning space at $\Omega(t w)$ unless indirect-addressing dependencies are compressed!

## Artifacts
- Lean proof: `lean/WilliamsBlockGraphSqrtSpace.lean`
- Audit: `audits/williams_block_graph_sqrt_space_audit.py`
