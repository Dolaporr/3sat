# Excluding all six remaining five-slot-schedule two-load classes moves the six-instruction map to `994/11/14`

In [excluding-two-load-pre-store-class.md](excluding-two-load-pre-store-class.md), closing `L2S1A1B2 C:ALL pre:S` brought the six-instruction map to `988/17/14`, leaving six two-load classes in the five-slot-schedule slice — each consisting of a five-slot simple cycle (`C:AAL`, `C:ALS`, or `C:ASL`) plus one off-cycle `LOAD` (`pre:L` or `post:L`):

| Class | Labeled | Two-verdict (`2V`) | Width scope |
| --- | ---: | ---: | --- |
| `L2S0A2B2 C:AAL post:L` | 1,440 | 1,248 | every \(1 \le D < 2\) |
| `L2S0A2B2 C:AAL pre:L` | 960 | 576 | every \(1 \le D < 2\) |
| `L2S1A1B2 C:ALS post:L` | 720 | 624 | every \(D \ge 1\) |
| `L2S1A1B2 C:ALS pre:L` | 480 | 288 | every \(D \ge 1\) |
| `L2S1A1B2 C:ASL post:L` | 720 | 624 | every \(D \ge 1\) |
| `L2S1A1B2 C:ASL pre:L` | 480 | 288 | every \(D \ge 1\) |
| **Total (6 classes)** | **4,800** | **3,648** | **all include standard \(D = 1\)** |

This note proves that **every** program in all six classes fails to decide ordinary DIMACS SAT at every speed (at \(1 \le D < 2\) for `C:AAL` and every \(D \ge 1\) for `C:ALS`/`C:ASL`, covering the standard width \(D = 1\) of the six-instruction map), advancing the six-instruction map conceptually from `988/17/14` to **`994/11/14`** (97.5% of all 1,019 classes excluded). **Zero** two-load classes and **zero** `post:*` classes remain in the five-slot-schedule slice: only 8 single-load (`L1`) five-slot-schedule classes (2,664 two-verdict graphs) and 3 one-site classes (1,560 PRE graphs) remain across the entire 1,019-class map.

Two genuinely new obstructions — both verified in pure Lean 4 ([SixTwoLoadFiveSlotClasses.lean](../lean/SixTwoLoadFiveSlotClasses.lean), zero `sorry`, zero warnings) and audited ([six_two_load_five_slot_classes_audit.py](../audits/six_two_load_five_slot_classes_audit.py)) — resolve the exact points where naive five-slot arguments break under `post:L`:

1. **Why 2-site equality breaks under `M[a]` + `post:L`, and how `t`-site table indexing defeats it:** In `C:ALS post:L` with a fixed scratch address `M[a]`, exiting the cycle between `LOAD` and `STORE` lets `post:L` read the *old* scratch cell `M[a]` before `STORE` overwrites it — which actually *decides* 2-bit equality `u_0 == u_1` (`L` reads `u_0`, `S` writes `M[a] ← u_0`, `L` reads `u_1` and exits before `S`, `post:L` reads `M[a]` and compares with `u_1`). Thus the 2-site obstruction of [TwoPrivateProbeSites.lean](../lean/TwoPrivateProbeSites.lean) does not survive `post:L`. However, between any two cycle `LOAD`s, the mandatory `STORE` to `M[a]` overwrites `M[a]` from `(p, x)` alone with no intervening `LOAD`, wiping all history older than the single immediately preceding private probe `(s_prev, b_prev)`. Therefore across all \(t\) sites of the table-indexing family combined, there are at most \(2t + 1\) reachable cycle-probe slots and \(4t + 2\) terminal `post:L` slots (\(S \le 6t + 3\) total), realizing at most \((6t + 6)^{12t + 7} < 2^{2^t}\) functions for every \(t \ge 11\) (pure-`Nat` Lean theorem `fixed_scratch_postL_lt_truth_tables`).
2. **3-bit XOR public-schedule obstruction for `C:AAL post:L`:** When both arithmetic sites in `C:AAL` ignore `x`, the earliest exit on the public schedule depends on at most one private bit \(u_i\), and `post:L` adaptively reads at most one further private bit \(u_{j(u_i)}\), leaving a third private bit \(u_k\) unread and failing on 3-bit XOR (`three_bit_xor_postL_impossible`).

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed.

---

## 1. Two-branch `2V` topology: branch-free prologues and single-exit `post:L`

**Lemma 1 (Branch-free prologues in `B2` two-verdict graphs).** *In any `2V` control graph of the six classes (`B2`, single simple cycle \(R\), one off-cycle `L`), both binary branches are reachable from \(R\). Consequently:*
1. *No branch lies strictly before \(R\); the prologue is strictly straight-line.*
2. *In the three `pre:L` classes, `pre:L` executes unconditionally once at a public address \(a_{\mathrm{pre}} \in \{0, n, w\} \cup \Lambda\) before entering \(R\), and the exit path contains no data instructions.*
3. *In the three `post:L` classes, the prologue is empty, and the exit path after leaving \(R\) executes at most one `post:L` followed by at most one `BRANCH` before halting.*

*Proof.* Every non-branch instruction has out-degree 1 and each of the 2 branches has out-degree 2. Because \(R\) is a cycle reaching two distinct terminal verdicts (`SAT` and `UNSAT`), some branch \(b_1 \in R\) must have one edge staying on \(R\) and one edge exiting \(R\), and reaching two distinct terminals from \(R\) requires a second binary split \(b_2\) reachable from \(R\) (either on \(R\) or on an exit path after \(R\)). Since there are only 2 branches total, neither branch can lie strictly before \(R\) without being reachable from \(R\) (which would place it and any intervening `pre:L` into the strongly connected component of \(R\), contradicting off-cycle `pre:L`). \(\square\)

---

## 2. Excluding `L2S0A2B2 C:AAL post:L` and `L2S0A2B2 C:AAL pre:L`

**Theorem 1.** *For every fixed \(1 \le D < 2\) (including standard width \(D = 1\)), no program in `L2S0A2B2 C:AAL post:L` (1,440 labeled, 1,248 `2V`) or `L2S0A2B2 C:AAL pre:L` (960 labeled, 576 `2V`) decides ordinary DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) graphs are excluded by Lemma V. Fix any `2V` graph. By Lemma 1, the prologue is branch-free. We verify every case of [read-only-five-instructions-on-ordinary-sat.md](read-only-five-instructions-on-ordinary-sat.md):

- **For `C:AAL pre:L`:** Before \(R\), `pre:L` executes \(r_{\mathrm{pre}} \gets M_0[a_{\mathrm{pre}}]\) at a single public address \(a_{\mathrm{pre}} \in \{0, n, w\} \cup \Lambda\).
  - *Two-zero-low-bits compulsory-read family:* \(M_0[a_{\mathrm{pre}}] \equiv 0 \pmod 4\), so every register enters \(R\) with low bits `00` and \(r_{\mathrm{pre}} \in H\) is fixed at that length (reading at most 1 address). All compulsory-read exclusions hold verbatim.
  - *Translated table-indexing family:* Exclude the at most \(t\) translations placing a private site at \(a_{\mathrm{pre}}\) (leaving \(L - t = \Theta(n/w)\) translations). Then \(r_{\mathrm{pre}} = M_0[a_{\mathrm{pre}}] \in H\) is independent of \(u\) and takes at most \(h = O(1)\) values across translations; including \(r_{\mathrm{pre}}\) in the probe code multiplies \(M\) by at most \(h\), preserving \(M = Q\operatorname{poly}(w)\) and `poly(w)` direct contexts.
  - *Case 2 (unary orbit \(p \gets F(p)\)):* [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md) explicitly allows a bounded prologue with reads (`O_P(w)` bits of communication / freezing the `O_P(1)` records touched in the prologue).
  - *Case 4 (both numerical sites ignore \(x\)):* Avoiding \(a_{\mathrm{pre}}\) makes \(r_{\mathrm{pre}}\) public, so the 2-bit XOR public-schedule contradiction applies verbatim.

- **For `C:AAL post:L`:** The prologue is empty, and after exiting \(R\), at most one `post:L` (`r_post ← M[a_post]`) executes before halting.
  - *Two-zero-low-bits compulsory-read family:* `post:L` reads at most 1 extra address, still missing \(\Theta(N/w)\) compulsory addresses.
  - *Case 2 (unary orbit \(p \gets F(p)\)):* [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md) explicitly simulates a bounded exit suffix with reads (`+w` bits, still \(O_P(w^2) = o(k)\)).
  - *Translated-probe `M = Q poly(w)` cases* (\(\le 2\) varying registers; Case 1 cursor ignores \(p\); Case 4 \(y\) ignores \(y\); Case 4 \(p\) supplies shift/rotation count of \(y\)): Exiting \(R\) to `post:L` determines both \(a_{\mathrm{post}}\) and the post-exit live state from `(last_cycle_code, last_reply x ∈ H)`, adding at most \(h M\) codes (`translated_postL_code_total`: total \((h + 1) M = Q \operatorname{poly}(w)\)), which still fails the translated-probe criterion at every \(1 \le D < 2\).
  - *Direct `poly(w)` live-context cases* (Case 4 where \(y\) is updated by bitwise/shift/rotation/comparison/move of \((y, x)\), confining \(y\) to a set \(Y_{\mathrm{poss}}\) of size \(O_P(w)\)): Exclude the at most \(t(|Y_{\mathrm{poss}}| + |H| + O_P(1)) = O_P(tw) \ll L\) translations placing any private site in \(Y_{\mathrm{poss}} \cup H \cup Z_{\mathrm{entry}} \cup \Lambda\). Then `post:L` can probe a private site \(a\) only if \(a_{\mathrm{post}} = p\), in which case \(p = a\) is fixed, \(x \in H\) (\(h\) choices), and \(y \in Y_{\mathrm{poss}}\) (\(O_P(w)\) choices), giving \(O_P(w) \ll \Omega(2^t/t^2)\) live contexts at \(a\).
  - *Case 4 (both numerical sites ignore \(x\)):* Fix the indexing table to 3-bit XOR \(u_0 \oplus u_1 \oplus u_2\). At the earliest exit from the public \((p, y)\) schedule across the 8 settings of \(u\), the exit condition depends on at most one private bit \(u_i\) (from the last cycle reply \(x\)), and `post:L` probes at most one adaptive private bit \(u_{j(u_i)}\). By `three_bit_xor_postL_impossible`, no such procedure decides 3-bit XOR. \(\square\)

---

## 3. Excluding `L2S1A1B2 C:ALS / C:ASL` with `post:L` or `pre:L`

**Theorem 2.** *For every fixed \(D \ge 1\) (including standard width \(D = 1\)), no program in `L2S1A1B2 C:ALS post:L` (720 labeled, 624 `2V`), `L2S1A1B2 C:ALS pre:L` (480 labeled, 288 `2V`), `L2S1A1B2 C:ASL post:L` (720 labeled, 624 `2V`), or `L2S1A1B2 C:ASL pre:L` (480 labeled, 288 `2V`) decides ordinary DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) graphs are excluded by Lemma V. Fix any `2V` graph; by Lemma 1 the prologue is branch-free. We verify every row of [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md):

1. **One fixed scratch address (`M[a] ← payload`, where `a` is public — including `a = r_pre` for `pre:L`):**
   - *For `pre:L`:* Avoid placing the private sites at \(a_{\mathrm{pre}}\) or \(a\); then `pre:L` loads a public word \(M_0[a_{\mathrm{pre}}] \in H\), and the 2-query obstruction of [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md) holds verbatim.
   - *For `post:L`:* Use the \(t\)-bit table-indexing family of [private-probe-contexts-in-read-only-sat.md](private-probe-contexts-in-read-only-sat.md), translating the \(t\) private sites \(s_1, \ldots, s_t\) away from \(\{a\} \cup H \cup Z_{\mathrm{entry}} \cup \Lambda\) and any pre-first-`LOAD` addresses/payloads.
     - *If `L` is `x ← M[p]` (distinct mutable `x ≠ p` or single mutable `x = p`):* Immediately before `L` probes a private site \(s_i\), \(p = s_i\) is fixed and \(x\) is about to be overwritten, so the sole mutable state not fixed by \(s_i\) is \(M[a]\). Between any two consecutive cycle `LOAD`s, the mandatory `STORE` to \(M[a]\) executes once with no intervening `LOAD`, overwriting \(M[a]\) purely as a function of \((s_{\mathrm{prev}}, b_{\mathrm{prev}})\) from the single immediately preceding private probe (or its initial public value if \(s_i\) is the first private probe). Because all intermediate reads between \(s_{\mathrm{prev}}\) and \(s_i\) are public (or read the refreshed \(M[a]\)), by induction every reachable cycle-probe configuration \((s_i, M[a])\) belongs to a set of size at most \(2t + 1\) summed over all \(t\) sites combined! On exiting the cycle after \((s_i, M[a])\) with reply \(b_i \in \{0, 1\}\), if `post:L` reads \(M[a]\) or a public cell it contracts directly into the outgoing edge from \((s_i, M[a])\); if `post:L` probes a private site, at most \(2(2t + 1) = 4t + 2\) exit paths can reach `post:L`.
     - *If `L` is self-addressed `x ← M[x]` with distinct numerical destination `p`:* By the argument of [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md) (Section "One fixed scratch address"), immediately before probing \(s_i\), \(x = s_i\) must have come from \(M[a]\) written from \(p = s_i\) on the preceding turn, uniquely determining \(p\) and \(M[a]\) from \(s_i\) alone (\(\le t\) cycle slots and \(\le 2t\) `post:L` slots).
     - In both cases, the total number of probe slots across all \(t\) sites is at most \(S \le 6t + 3\), so at most \((S + 3)^{2S + 1} \le (6t + 6)^{12t + 7}\) distinct \(t\)-bit Boolean functions can be computed. By `fixed_scratch_postL_lt_truth_tables`, \((6t + 6)^{12t + 7} < 2^{2^t}\) for every \(t \ge 11\), contradicting the \(2^{2^t}\) distinct truth tables.

2. **Writing through the raw word (`M[x] ← x` or `M[x] ← c`, including `c = r_pre`):**
   - For `pre:L`, excluding \(a_{\mathrm{pre}}\) keeps \(r_{\mathrm{pre}} \in H \subseteq B\), leaving \(2^{|B|}\) contexts per site.
   - For `post:L`, translating the \(t\) private sites away from \(B\) ensures `post:L` can probe a private site \(s_j\) only through \(a_{\mathrm{post}} = p\), where \(p = s_j\) is fixed, \(x \in B\), and the marking bits of \(B\) have \(2^{|B|}\) states, yielding at most \((|B| + 1) 2^{|B|} = O_P(1) \ll \Omega(2^t/t^2)\) contexts per site.

3. **Other `STORE` operands (all four rows of [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md)):**
   First note that in `pre:L`, the single word \(z = M_0[a_{\mathrm{pre}}]\) loaded before \(R\) is **even** (`00 mod 4` on the two-zero-low-bits base and `000 mod 8` on the mod-8 base), so it can never supply an odd stride, an odd marker, or a bitwise operator escaping equal low bits (`bitwise_even_preL_preserves_equal_low_bits`, `equal_low_bits_not_1_or_2`).
   - *Coincident destinations / self-addressed `x ← M[x]` with variable `STORE`:* Compulsory reads on the even-word base; `pre:L` loads one even word and `post:L` reads at most 1 extra cell, still missing \(\Theta(N/w)\) sensitive originals.
   - *`p ← f(x)` (including `f(x, z)` with `z = r_pre`):* `STORE` through \(p\) before `LOAD` destroys originals (`+1` read from `pre:L`/`post:L` harmless); raw writeback `M[p] ← x` after `LOAD` is read-only (excluded by [read-only-ram-with-one-arithmetic-site.md](read-only-ram-with-one-arithmetic-site.md) for any number of `LOAD`s); fixed payload `M[p] ← c` restricts regular addresses to \(f(H \cup \{c\})\); self-mark `M[p] ← p` and mark-value `M[x] ← f(x)` are explicitly covered with bounded prologue (`pre:L`) and bounded exit (`post:L`) in [adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md); old-cursor writeback `M[x] ← p` is explicitly covered with `O_P(1)` prologue/exit reads and fixed even operand `z` in [unary-reverse-links-on-an-even-dimacs-base.md](unary-reverse-links-on-an-even-dimacs-base.md).
   - *`p ← f(p)` (including `f(p, z)` with `z = r_pre`):* On the two-zero-low-bits base, every op using even `z` misses compulsory tail words, leaving only fixed odd literal translation \(p \gets p + d\). Unshifted crossed scan (`M[x] ← p_old`) incurs \(O_d(w)\) bits of equality communication plus \(O(w)\) for `pre:L`/`post:L` ([unshifted-crossed-scan-without-a-clock.md](unshifted-crossed-scan-without-a-clock.md)); shifted crossed scan (`M[x] ← p_new`) explicitly allows a bounded prologue and \(b = 1\) exit probe (`k ≤ s + O(2w)`) in [arbitrary-stride-private-sign-erasure.md](arbitrary-stride-private-sign-erasure.md); `STORE` through \(p\) before `LOAD` destroys originals, and after `LOAD` either is read-only writeback or stabilizes in 3 periods on the equality family (`O_P(w)` bits plus \(O(w)\) for `pre:L`/`post:L`).
   - *`p ← f(p, x)` with variable `STORE`:* Shifts/rotations/bitwise/comparisons miss \(\Theta(N/w)\) originals; arithmetic with register or even payload (including `r_pre`) stays even; odd fixed literal payload through \(x\) is Row 2 above, through \(p\) before `LOAD` destroys originals, and through \(p\) after `LOAD` is either multiplication (stays even) or additive/subtractive color-interval exclusion, which explicitly allows a bounded prologue and bounded exit suffix in [odd-self-marked-cursors-without-a-clock.md](odd-self-marked-cursors-without-a-clock.md).

In every case the program fails at all sufficiently large lengths. \(\square\)

---

## 4. Verification, remaining 11 `REDUCES` classes, and standard tests

- **Lean 4 formalization:** [SixTwoLoadFiveSlotClasses.lean](../lean/SixTwoLoadFiveSlotClasses.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`three_bit_xor_postL_impossible`, `fixed_scratch_postL_decides_eq2`, `fixed_scratch_postL_lt_truth_tables`, `translated_postL_code_total`, `bitwise_even_preL_preserves_equal_low_bits`, `equal_low_bits_not_1_or_2`).
- **Executable audit:** [six_two_load_five_slot_classes_audit.py](../audits/six_two_load_five_slot_classes_audit.py) cross-checks all 6 classes against `audits/six_slot_five_slot_schedule_class_split.tsv` (`4,800` labeled, `3,648` two-verdict excluded; `8` all-`L1` classes totaling `4,632` labeled / `2,664` two-verdict remaining with `0` `post:*` and `0` `L2`), exhaustively verifies all `432` public-schedule + `post:L` procedures against 3-bit XOR (0 succeed), verifies the fixed-scratch `M[a]` + `post:L` `EQ_2` gadget and `(6t + 6)^{12t + 7} < 2^{2^t}` for `t = 11..30`, and checks all 16 bitwise truth tables with an even `pre:L` word.
- **Map status (`994/11/14`, 97.5% excluded):** Only **11 `REDUCES` classes** remain across the entire 1,019-class six-instruction map (existing fixtures in `audits/six_slot_control_classes.tsv` are kept untouched):
  - 3 one-site classes (`1,560` PRE): `L1S0A2B3 C:A C:AL |seq`, `L1S0A3B2 C:AL pre:A,pre:A`, `L2S0A2B2 C:AL pre:A,pre:L`.
  - 8 single-load (`L1`) five-slot-schedule classes (`2,664` 2V): `L1S0A3B2 C:AAL pre:A`, `L1S1A2B2 C:AAL pre:S`, `L1S1A2B2 C:AL pre:A,pre:S`, `L1S1A2B2 C:ALS pre:A`, `L1S1A2B2 C:ASL pre:A`, `L1S2A1B2 C:AL pre:S,pre:S`, `L1S2A1B2 C:ALS pre:S`, `L1S2A1B2 C:ASL pre:S`.
- **Standard tests:** Program-size exclusion at every speed (not a time lower bound for unrestricted 3-SAT); passes the same three standard checks as [read-only-five-instructions-on-ordinary-sat.md](read-only-five-instructions-on-ordinary-sat.md) and [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md).
