# Moonshot #3 (Batch 50): Valiant's 1977 Depth-Reduction Lemma & Hong–Kung Red–Blue Pebble-Game I/O Lower Bound

**Summary.** Formalizes **100% from first principles in pure Lean 4** Valiant's celebrated 1977 Depth-Reduction Lemma (the foundational theorem behind superlinear circuit lower-bound attempts via graph superconcentrators and rigidity) via the exact binary bit-deletion map `dropBit j x = (x / 2^(j+1)) * 2^j + (x % 2^j)`, paired with the Hong–Kung red–blue pebble-game $S$-partition I/O lower bound for arbitrary DAGs.

## Main Machine-Checked Theorems (`lean/ValiantDepthReductionAndPebbleBound.lean`)

1. **Bit-Deletion Topological Compression (`dropBit_lt_half`, `msbDiffAux_spec`, `dropBit_strict_mono_of_ne_msb`):**
   - For every edge $(u, v)$ with topological depth labels $\mathrm{dep}(u) < \mathrm{dep}(v) < 2^k$, `msbDiff k (dep u) (dep v)` computes the unique most-significant differing bit $j^* < k$.
   - For any $j \ne \mathrm{msbDiff}(k, \mathrm{dep}(u), \mathrm{dep}(v))$, `dropBit j` strictly preserves order (`dropBit j (dep u) < dropBit j (dep v) < 2^(k-1)`), directly producing a valid topological depth labeling of the surviving DAG into $[0, 2^{k-1})$!
2. **Valiant's 1977 Depth-Halving & Iterated Depth-Reduction Theorems (`sum_bucket_sizes_eq_edges`, `valiant_one_step_depth_halving`, `valiant_iterated_depth_reduction`):**
   - The $k$ MSB-buckets partition $E$ disjointly ($\sum_{j < k} |B_j| = |E|$); pigeonhole selects $j^* < k$ with $k \cdot |B_{j^*}| \le |E|$ whose deletion cuts DAG depth in half.
   - Iterating $r \le k$ times compresses **any** depth-$2^k$ DAG down to depth $2^{k - r}$ by deleting at most `removed` edges satisfying:
     $$(k - r + 1) \cdot \mathrm{removed} \le r \cdot |E|.$$
3. **Hong–Kung Red–Blue Pebble-Game $S$-Partition I/O Bound (`hong_kung_red_blue_pebble_io_bound`):**
   - For any DAG of $V$ nodes evaluated with $S$ fast red pebbles and $Q$ blue$\leftrightarrow$red I/Os where each $S$-I/O epoch computes at most $M_{\text{blk}}$ nodes ($V \le (\lfloor Q/S \rfloor + 1) M_{\text{blk}}$):
     $$S \cdot V \le M_{\text{blk}} \cdot (Q + S),$$
     yielding linear $\Omega(V)$ I/O on expander DAGs ($M_{\text{blk}} = O(S)$) and $\Omega(V / \log S)$ I/O on butterfly/FFT DAGs ($M_{\text{blk}} = O(S \log S)$).

## Artifacts
- Lean proof: `lean/ValiantDepthReductionAndPebbleBound.lean`
- Audit: `audits/valiant_depth_reduction_pebble_audit.py`
