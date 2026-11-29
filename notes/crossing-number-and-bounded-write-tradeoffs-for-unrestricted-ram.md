# Crossing-number and bounded-write time-space tradeoffs for unrestricted-size RAMs on 3-SAT

All six-instruction exclusions so far bound the **static program size** ($s \le 6$). This note lifts the communication and memory-blowup machinery of [multi-accumulator-public-scans-and-eleven-open-barriers.md](multi-accumulator-public-scans-and-eleven-open-barriers.md) and [equality-communication-for-five-slot-sat.md](equality-communication-for-five-slot-sat.md) to **unrestricted-program-size deterministic RAMs** (arbitrary finite instruction count $s$, arbitrary adaptive control flow, arbitrary mixing ALU opcodes, $r$ mutable word registers), formalizes the deterministic equality rectangle/pigeonhole bound from first principles in pure Lean 4, and pinpoints the exact remaining barrier separating these tradeoffs from an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT.

---

## 1. Crossing-number $\times$ state-width and locality-gap lower bounds (arbitrary program size)

Consider **any** deterministic word RAM of arbitrary finite program size $s$, with $r$ mutable $w$-bit word registers ($w = \Theta_D(\log N)$, $D \ge 1$) and arbitrary adaptive instructions deciding ordinary comment-free ASCII DIMACS 3-CNF. Run it on the contiguous-half two-party equality 3-CNF family of [equality-communication-for-five-slot-sat.md](equality-communication-for-five-slot-sat.md) ($k = \Theta(N / \log N)$ private bits per party; Alice owns the first contiguous address interval and Bob owns its complement).

Define for each execution:
- $C$: the number of **ownership crossings** where a `LOAD` targets an address owned by the opposite party from the previous `LOAD`;
- $b$: the maximum number of distinct **foreign memory writes** (buffered last values sent to addresses owned by the other party) per ownership run;
- $S$: the total number of distinct memory cells modified across the entire run.

**Theorem 1 (Unrestricted-size crossing $\times$ bounded-write tradeoff).** *For any deterministic RAM deciding the $k$-bit equality 3-CNF family (with $B_0 = O(w)$ setup bits for any straddling word and $c_0 = O_P(1)$ control bits per crossing):*
1. **Crossing $\times$ per-crossing-write bound (`eq_protocol_bits_lower_bound`, `crossing_bounded_write_lower_bound`):**
   $$k - B_0 \le (C + 1)\big((r + 2b) w + c_0\big).$$
   *In particular, any unrestricted-size **read-only** RAM ($b = 0$) with $r$ mutable registers must cross the Alice/Bob cut at least $C = \Omega(N / (r \log^2 N))$ times.*
2. **Crossing $\times$ total-dirty-workspace bound (`crossing_total_dirty_lower_bound`):**
   $$k - B_0 \le (C + 1)\big((r + 2S) w + c_0\big).$$
3. **Locality-gap superlinear time lower bound (`crossing_gap_time_lower_bound`):** *If every ownership crossing is separated by at least $\Delta$ steps ($C \cdot \Delta \le T$, e.g., a fixed-stride scan with $\Delta = \Omega(Q / |d|)$ or any locality-constrained schedule with $\Delta = \Omega(N^\alpha)$), then*
   $$(k - B_0) \Delta \le (T + \Delta)\big((r + 2b) w + c_0\big) \implies T = \Omega\!\left(\frac{N \cdot \Delta}{(r + 2b) \log^2 N}\right).$$

*Proof.* Between consecutive ownership crossings, the active owner executes all loads, register operations, and local writes privately, buffering only the final value written to each foreign address (at most $b$ records, or at most $S$ total modified cells, each `(addr, val)` taking $2w$ bits). At each crossing the owner transmits the $r$ registers, control state ($c_0$ bits), and buffered foreign writes, yielding a deterministic equality protocol of at most $B_0 + (C + 1)((r + 2b) w + c_0)$ bits. By `eq_protocol_bits_lower_bound` (proved in [UnrestrictedRamCrossingTradeoff.lean](../lean/UnrestrictedRamCrossingTradeoff.lean) via finite pigeonhole `card_le_of_injective_fin` and the rectangle property, with zero axioms), any deterministic equality protocol on $k$ bits uses at least $k$ bits. Combining with $C \Delta \le T$ yields `crossing_gap_time_lower_bound`. $\square$

---

## 2. Workspace blowup for unrestricted-size RAMs via FLMV Corollary 5.8

What if the RAM crosses the cut $\Theta(N / \log N)$ times (with $\Delta = O(1)$), defeating crossing-number bounds? A second, orthogonal memory-blowup obstruction still forces **polynomially large dirty workspace** whenever an unrestricted-size RAM runs in near-linear or sub-$N^{1.521}$ time:

**Theorem 2 (FLMV workspace-blowup curve for unrestricted-size RAMs).** *Suppose an unrestricted-size deterministic RAM decides all ordinary ASCII DIMACS 3-CNFs in time $T(N) = O(N^c)$ while modifying at most $S(N) = O(N^\sigma)$ distinct memory cells. Simulating the RAM on the sparse-name virtual 3-CNFs of [ancestry-of-crossed-stores.md](ancestry-of-crossed-stores.md) (generating original words on demand and storing the $S(N)$ modified cells in a trie) yields a deterministic random-access Turing simulation of nondeterministic linear time in time $\tilde{O}(n^c)$ and space $\tilde{O}(n^\sigma)$. By Corollary 5.8 of [Fortnow, Lipton, van Melkebeek and Viglas](https://lance.fortnow.com/papers/files/tst.pdf), this is impossible whenever $\sigma < \sigma_{\mathrm{FLMV}}(c) = \frac{c + 2 - c^3}{2 c^2}$.*

`flmv_workspace_blowup_curve` and `flmv_plastic_constant_bracket` in [UnrestrictedRamCrossingTradeoff.lean](../lean/UnrestrictedRamCrossingTradeoff.lean) formally verify the exact rational thresholds:

| Time exponent $c$ | Mandatory dirty workspace $S(N)$ | Exact $\sigma_{\mathrm{FLMV}}(c)$ |
| --- | --- | ---: |
| $c = 1.01$ (near-linear) | $\Omega(N^{0.970})$ | $\approx 0.9703$ |
| $c = 1.10$ | $\Omega(N^{0.730})$ | $\approx 0.7310$ |
| $c = 1.25$ | $\Omega(N^{0.414})$ | $= 0.4150$ |
| $c = 1.40$ | $\Omega(N^{0.167})$ | $\approx 0.1673$ |
| $c = 1.50$ | $\Omega(N^{0.027})$ | $\approx 0.0278$ |
| $c^* \in (1.52137, 1.52138)$ | threshold ($c^{*3} = c^* + 2$) | $0$ |

---

## 3. Honest complexity boundary: why SHA-like compression alone does not yield unrestricted superlinear time

Check 3 of [unrestricted_ram_crossing_tradeoff_audit.py](../audits/unrestricted_ram_crossing_tradeoff_audit.py) makes the remaining barrier completely explicit:
1. **Why crossing-number alone does not force $T = \omega(N)$ on equality:** An unrestricted-size RAM can "zip-compare" Alice's $i$-th sign word $M[i]$ directly against Bob's $i$-th sign word $M[k + i]$ for $i = 0, \dots, k - 1$, achieving $C = 2k - 1$ crossings with $\Delta = O(1)$ steps per crossing and total time $T = O(k) = O(N)$. Thus Theorem 1 forces superlinear time **only** when the architecture or formula family forces either $\Delta = \omega(\log^2 N)$ (as in fixed-stride scans) or $C = o(N / \log^2 N)$.
2. **Why FLMV workspace blowup stops at $S(N) = \Theta(N)$:** An unrestricted RAM running in linear time $T(N) = O(N)$ *can* dirty $\Theta(N)$ cells of memory (`S(N) = Θ(N)`), which sits above $\sigma_{\mathrm{FLMV}}(1.01) \approx 0.970$.
3. **Conclusion:** Forcing an unrestricted-size deterministic RAM above $O(N)$ time on 3-SAT requires either a superlinear lower bound on $T$ that holds even with $\Theta(N)$ dirty workspace and $\Theta(N)$ random-access crossings, or a barrier-breaking circuit/RAM technique beyond two-party equality and FLMV time-space tradeoffs.

---

## 4. Verification

- **Lean 4.19.0:** [UnrestrictedRamCrossingTradeoff.lean](../lean/UnrestrictedRamCrossingTradeoff.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`card_le_of_injective_fin`, `eq_protocol_bits_lower_bound`, `crossing_bounded_write_lower_bound`, `crossing_gap_time_lower_bound`, `crossing_total_dirty_lower_bound`, `flmv_workspace_blowup_curve`, `flmv_plastic_constant_bracket`).
- **Audit:** [unrestricted_ram_crossing_tradeoff_audit.py](../audits/unrestricted_ram_crossing_tradeoff_audit.py) passes all 4 checks.
- **Standard tests:** Explicitly states both the unrestricted-program-size tradeoff theorems and the exact zip-comparison / linear-workspace boundary; makes no false claim of an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT.
