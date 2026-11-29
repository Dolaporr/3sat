# Exhaustive classification of `L2S1A1B2 {C:ALLS, C:ALSL}`: all-time closure of the un-delayed two-hop scan and the `revlink_x2` threaded-list barrier

Together with [reducing-two-load-one-store-asll-to-two-hop-scan.md](reducing-two-load-one-store-asll-to-two-hop-scan.md), this note completes the exhaustive distinct-register classification of the **entire** writable two-load `OPEN` family `L2S1A1B2 {C:ASLL, C:ALSL, C:ALLS}` (`2,160` labeled graphs, `49,152` distinct-register syntactic configurations, **zero** uncovered).

Two sharp findings emerge from moving the `STORE` past the `LOAD`s:
1. **Complete all-time exclusion of the un-delayed `C:ALLS` two-hop shifted crossed scan for EVERY odd stride $d$ (positive AND negative, including $|d| \ge 3$!):** Whereas `C:ASLL` and `C:ALSL` delay `M[x_2] ← p` by one turn and leak private bits into high memory by Lap 4–6 for $|d| \ge 3$, the un-delayed `C:ALLS` scan (`p ← p + d; x_1 ← M[p]; x_2 ← M[x_1]; M[x_2] ← p`) obeys an **exact all-time invariant** (`PosInv` for $d > 0$ — zero high-memory cells ever become nonzero! — and `NegInv` for $d < 0$ — only the single public header cell `M[h_0]` ever becomes nonzero!), keeping all non-site memory and registers 100% public forever and excluding it by 2-bit XOR at **every** speed ($D \ge 1$).
2. **Discovery of a new six-instruction `C:ALLS` barrier gadget — the threaded reverse-link scanner `revlink_x2` (`x_1 ← M[p]; x_2 ← M[x_1]; M[x_1] ← p; p ← x_2 + d`):** Although `alls_revlink_x2_outside_image_preserved` proves its dirty workspace is strictly confined to the initial memory image $H$ ($|\mathrm{dirty}| \le |H|$, i.e., $O_P(\log N)$ bits on bounded-alphabet families, forcing $\Omega_P(N / \log^2 N)$ half-crossings by [crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md](crossing-number-and-bounded-write-tradeoffs-for-unrestricted-ram.md)), it genuinely threads last-occurrence pointers across occurrences of each word and separates 2-bit equality at step `91` (`x_2 = 15` iff $b_0 = b_1$).

---

## 1. Exact all-time closure of the un-delayed `C:ALLS` two-hop scan (every odd $d$, every $D \ge 1$)

Consider `p ← p + d; x_1 ← M[p]; x_2 ← M[x_1]; M[x_2] ← p` on any valid ASCII DIMACS 3-CNF file occupying $[0, L)$ where every file word satisfies $L \le M_0[a] < Q$, the fixed public header word $h_0 = M_0[0]$ (`'p cn'`) does not occur in the clause body, and $M_0[a] = 0$ for all $a \in [L, Q)$.

- **Positive odd $d$ ($0 < d < L$):** `alls_two_hop_pos_base` and `alls_two_hop_pos_step` in [TwoLoadOneStoreAllsAlslAnalysis.lean](../lean/TwoLoadOneStoreAllsAlslAnalysis.lean) prove that for **every** step $t \ge 1$, the state satisfies `PosInv`:
  1. $M[a] = 0$ for every $a \in [L, Q)$ (**zero** high-memory cells ever become nonzero);
  2. $1 \le M[0] < L$;
  3. $L \le M[a] < Q$ for every $a \in [1, L)$.
  Furthermore, `alls_two_hop_pos_public_agree` proves that any two memories $M_1, M_2$ satisfying `PosInv` and agreeing outside a private-site set $\mathrm{Priv} \subseteq [1, L)$ maintain identical values outside $\mathrm{Priv}$ on every step, and even at a private site $p \in \mathrm{Priv}$ both produce $x_2 = 0$ and write only $M[0] \gets p$. Hence on any 2-bit XOR family no two private bits can ever interact at any time $T$, excluding every positive odd $d$ at every speed ($D \ge 1$).
- **Negative odd $d$ ($0 < -d < L$):** `alls_two_hop_neg_base` and `alls_two_hop_neg_step` prove that after step $1$ ($p_1 = Q - |d| \ne h_0$, which sets $M[h_0] \gets p_1$), every subsequent step $t \ge 1$ preserves `NegInv`:
  1. $M[a] = 0$ for every $a \in [L, Q) \setminus \{h_0\}$;
  2. $M[0] = h_0$ or $1 \le M[0] < L$;
  3. $M[a] \in [L, Q) \setminus \{h_0\}$ for every $a \in [1, L)$ and for $a = h_0$.
  Again, non-site memory and registers remain 100% public forever (including the wrap step $p = 0$ when $M_0[|d|]$ lies in the public header), excluding every negative odd $d$ at every speed ($D \ge 1$).

By contrast, when `L_1` and `L_2` swap roles (`p ← p + d; x_1 ← M[x_2]; x_2 ← M[p]; M[x_1] ← p` in `C:ALLS`, or `p ← p + d; x_1 ← M[p]; M[x_2] ← p; x_2 ← M[x_1]` in `C:ALSL`), `M[x_i] ← p` is delayed by one turn; Check 5 of [two_load_one_store_alls_alsl_audit.py](../audits/two_load_one_store_alls_alsl_audit.py) confirms `d = 1` still has 0 leaks across 4 laps while `d = 3` leaks into non-site memory at step `810` (Lap 4).

---

## 2. Exhaustive classification of all `32,768` `C:ALLS` + `C:ALSL` configurations

`alls3Reg_all_classified` and `alsl3Reg_all_classified` in [TwoLoadOneStoreAllsAlslAnalysis.lean](../lean/TwoLoadOneStoreAllsAlslAnalysis.lean) formally classify all `16,384` `C:ALLS` and all `16,384` `C:ALSL` distinct-register tuples with **zero** uncovered cases:

- **Closed at every speed ($D \ge 1$) — `16,337 / 16,384` in `C:ALLS` (`99.71%`) and `16,346 / 16,384` in `C:ALSL` (`99.77%`):**
  - `a_s = c` (`fixedScratchBounded`, 1-step scratch history);
  - `constOrCmpAlu` ($\le 2$ cursor addresses);
  - `a_s = p` with writeback `M[p] ← M[p]` (`mpNoopWriteback`, exact no-op collapsing to read-only `L2S0A1B2`), raw payload `v_s ∈ {x_1, x_2}` (`mpRawPayload`, memory stays in $H \cup \{0\}$ and Lap 1 overwrites to public `{0, h_0, M_0[c]}`), self-mark `M[p] ← p` (`mpSelfMark`, Lap-1 erasure / `Mark the address read` $O_P((h+1)w)$-bit splice / mod-4 lockout), and constant mark `M[p] ← c` (`mpConstMarkClosed`, Lap-1 erasure / `odd-self-marked-cursors-without-a-clock.md`);
  - `a_s ∈ {x_1, x_2}, v_s ≠ p` (`nonPPayloadBounded`, every written address and value stays in $B = H \cup \{0, c\}$ of size $O_P(1)$, killing the $O(N)$ distinct-name equality hash-table on bounded-alphabet table-indexing and additive cursors by [adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md));
  - `binaryNoLitMod4OrOw` (no odd literal in `A` or `S`);
  - `unaryPOneHopScan` (in `C:ALLS`, `alls_one_hop_erasure_same_turn` erases `M[i] ← B_i` on the very same turn with Bob-independent `x_2 = U_{u_i}`; in `C:ALSL`, `alsl_one_hop_erasure_before_l2` erases `M[i] ← B_i` before `L_2` even reads it!);
  - `unaryPTwoHopUndelayed` (`9` tuples in `C:ALLS`, closed for **every** odd $d$ by `PosInv`/`NegInv`);
  - `unaryXRevLinkClosed` / `unaryXClosed`, including `alls_two_hop_unary_trap` (`x_1 ← M[p]; x_2 ← M[x_1]; M[x_2] ← p; p ← f(x_2)` traps forever in `{0, f(0)}`) and [unary-reverse-links-on-an-even-dimacs-base.md](unary-reverse-links-on-an-even-dimacs-base.md).

- **Exact residual barrier catalog across all three `L2S1A1B2` classes (`103` of `49,152` tuples, `0.21%`):**

| Class | Closed / Total | Residual barrier tuples | Canonical barrier gadgets |
| --- | ---: | ---: | --- |
| `C:ASLL` | 16,366 / 16,384 | 18 | Delayed two-hop scan `|d| ≥ 3` (`18`) |
| `C:ALSL` | 16,346 / 16,384 | 38 | Delayed two-hop scan `|d| ≥ 3` (`18`); delayed reverse-link (`18`); delayed odd-marker 2-hop (`2`) |
| `C:ALLS` | 16,337 / 16,384 | 47 | Threaded reverse-link `revlink_x2` (`36`); delayed two-hop scan `|d| ≥ 3` (`9`); delayed odd-marker 2-hop (`2`) |

---

## 3. Bounded-workspace invariant of `revlink_x2` (`x_1 ← M[p]; x_2 ← M[x_1]; M[x_1] ← p; p ← f(x_2)`)

In [TwoLoadOneStoreAllsAlslAnalysis.lean](../lean/TwoLoadOneStoreAllsAlslAnalysis.lean), `revlink_x2_edgeInv_step`, `revlink_x2_edgeInv_run`, and `alls_revlink_x2_outside_image_preserved` prove that for **any** unary update $f : \mathbb N \to \mathbb N$ and **any** step count $n \ge 0$, every address $a \notin H = \mathrm{Im}(M_0)$ satisfies $M_n[a] = M_0[a]$. Hence on any bounded-alphabet family ($|H| = h = O_P(1)$), `revlink_x2` uses at most $h$ dirty words ($O_P(\log N)$ bits of workspace), so by `crossing_bounded_write_lower_bound` ([UnrestrictedRamCrossingTradeoff.lean](../lean/UnrestrictedRamCrossingTradeoff.lean)) any run deciding $k$-bit bounded-alphabet equality must execute $\Omega_P(k / w) = \Omega_P(N / \log^2 N)$ half-crossings. Whether `revlink_x2` can decide general 3-SAT at arbitrary speed (where $|H| = \Theta(N / \log N)$) remains open.

---

## 4. Verification and standard tests

- **Lean 4.19.0:** [TwoLoadOneStoreAllsAlslAnalysis.lean](../lean/TwoLoadOneStoreAllsAlslAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`alls_two_hop_pos_base`, `alls_two_hop_pos_step`, `alls_two_hop_pos_public_agree`, `alls_two_hop_neg_base`, `alls_two_hop_neg_step`, `alls_one_hop_erasure_same_turn`, `alsl_one_hop_erasure_before_l2`, `alls_two_hop_unary_trap`, `alls_revlink_x2_outside_image_preserved`, `alls3Reg_all_classified`, `alsl3Reg_all_classified`).
- **Audit:** [two_load_one_store_alls_alsl_audit.py](../audits/two_load_one_store_alls_alsl_audit.py) passes all 5 checks.
- **Standard tests:** Explicitly scoped to `L2S1A1B2 {C:ALLS, C:ALSL}`; leaves the `103` residual barrier tuples across `L2S1A1B2` explicitly open (so the six-instruction map remains at `1,008/0/11`).
