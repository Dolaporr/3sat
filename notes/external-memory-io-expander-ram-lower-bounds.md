# Moonshot #3 Deep Dive: External-Memory / Cache-Hierarchy I/O Lower Bounds on Expander 3-SAT

**Date:** 30 November 2026  
**Lean proof:** [`lean/ExternalMemoryExpanderRamLowerBound.lean`](../lean/ExternalMemoryExpanderRamLowerBound.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/external_memory_expander_ram_audit.py`](../audits/external_memory_expander_ram_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Extending Moonshot #3 to the **External-Memory / Cache-Hierarchy RAM model** (Aggarwal–Vitter / Hong–Kung: fast cache of size $M_{\text{fast}}$ words with free unit-cost random access inside cache, slow disk transferred in contiguous blocks of $B_{\text{blk}}$ words at cost `1` I/O per cache miss):

1. **Hong–Kung / Aggarwal–Vitter Epoch I/O Lower Bound (`epoch_io_lower_bound`, `cache_epoch_bandwidth_bound`):**  
   Partitioning execution into $E$ epochs of $q$ I/Os each (`(E - 1) * q ≤ Q_IO`) with at most $U_{\max}$ progress per epoch proves $(V_{\text{req}} - U_{\max}) \cdot q \le Q_{\text{IO}} \cdot U_{\max}$ — and for cache-epoch communication (`V_req = K - B0, U_max = B_cache`), $(K - B_0 - B_{\text{cache}}) \cdot q \le Q_{\text{IO}} \cdot B_{\text{cache}}$.

2. **Expander Disk-Block Boundary Amplification (`expander_disk_block_boundary_amplification`):**  
   Whereas any 1D array partitioned into $N / B_{\text{blk}}$ contiguous disk blocks has only $N / B_{\text{blk}}$ inter-block edges (`16 / 256 = 6.25%` at $B_{\text{blk}} = 16$), on an $(\alpha_{\text{num}} / \alpha_{\text{den}})$-expander **every** disk block layout satisfies
   $$\alpha_{\text{num}} \cdot N \le 2 \alpha_{\text{den}} \cdot \mathrm{interBlockEdges}$$
   (audited at $N = 256, B_{\text{blk}} = 16$: $\ge 660$ inter-block edges on a 6-regular expander vs. `16` for a 1D cycle — defeating contiguous disk-block prefetching across *every* permutation!).

3. **Multi-Cut External-Memory Bounded-Block-Jump I/O Lower Bound (`external_memory_multicut_io_lower_bound`):**  
   Across $m_{\text{blocks}}$ balanced disk cuts, $m_{\text{blocks}} (K - B_0) \le (Q_{\text{IO}} \cdot \Delta_{\text{blk}} + J_{\text{blk}} \cdot m_{\text{blocks}} + m_{\text{blocks}}) \cdot B_{\text{cache}}$.
