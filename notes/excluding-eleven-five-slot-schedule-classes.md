# Excluding eleven more five-slot-schedule classes moves the six-instruction map to `987/18/14`

In [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md), 26 of the 33 five-slot-schedule classes (`21,192` labeled graphs, `13,416` two-verdict graphs) stayed `REDUCES`. Eleven of those 26 classes have a read-only single-LOAD one-site cycle `C:AL` as their unique LOAD-bearing recurrent part \(R\), combined with off-cycle `pre:S`, `C:S`, `pre:L`, `pre:A`, `post:S`, `post:A`, or `post:L` instructions.

Combining our [mod-8 one-site traps](mod-eight-one-site-trap-and-excluding-pre-store.md), [exact \(q\)-block stride ownership](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md) (at standard width \(D = 1\)), Lemma E / dead-store deletion (R-d), and three new Lean-verified structural lemmas (`C:S` single-cell collapse, `pre:L, pre:S` order exhaustion, and post-exit read accounting) **completely excludes all 11 of these classes** (`11,280` labeled graphs, `6,816` of the `13,416` two-verdict graphs):

- Advances the six-instruction map conceptually from `976/29/14` to **`987/18/14`** (**96.9%** of all 1,019 control classes excluded; only 3 one-site classes and 15 five-slot-schedule classes remain `REDUCES`, alongside the 14 `OPEN` classes).
- Also documents an explicit **two-load indirection gadget** (`M[0] ← 1; loop: t ← M[y]; r ← M[t]; y ← r - y`) in `L2S1A1B2 C:ALL pre:S` that visits **every** input cell of a mod-8 base (explaining why `C:ALL pre:S` is kept among the remaining 15 classes rather than bundled with the mod-8 trap).

No time lower bound for unrestricted 3-SAT is claimed; these are unconditional program-size exclusions at every speed (at standard width \(D = 1\) where the near-top equality protocol is invoked).

---

## 1. Three structural lemmas

1. **Constant-register `C:S` loop collapse (`cS_loop_single_cell`).** In `L1S1A1B3 C:AL C:S |seq`, there are no off-cycle data instructions. If `C:S` precedes `C:AL`, then at entry to `C:S` all registers hold values in \(\{0, N, w\}\), and because `C:S` contains no `LOAD` and no `NUM`, no register ever changes during `C:S`. Hence every iteration of `C:S` writes the exact same fixed payload \(v^* \in \{0, N, w\} \cup \Lambda\) to the exact same fixed address \(a^* \in \{0, N, w\} \cup \Lambda\). On any halting run entering `C:AL`, memory differs from the original input at **at most one cell \(a^*\)**, reducing this order verbatim to `G{LA} pre:S` ([mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md)). If `C:AL` precedes `C:S`, no `LOAD` follows `C:S`, so `C:S` is a dead store loop covered by Lemma E / R-d.
2. **Prologue `pre:L, pre:S` order exhaustion (`preL_then_preS_mod8`, `preS_then_preL_mod8`).** In `L2S1A1B2 C:AL pre:L,pre:S`, there is no `pre:A`, and at most one `pre:L` (`dst0 ← M[addr0]`) and one `pre:S` (`M[a^*] ← v^*`) execute before `C:AL`.
   - *Order 1 (`pre:L` before `pre:S`):* `pre:L` reads an unmodified original word \(h_0 \in H\) (\(\equiv 0 \pmod 8\) on the mod-8 base), so at entry to `C:AL` every register is in \(8\mathbb Z\) and at most one cell \(a^*\) differs from \(M_0\) (if \(v^* \in \{0, N, w, h_0\} \subseteq 8\mathbb Z\), all of memory stays in \(8\mathbb Z\); if \(v^* = c_{\mathrm{lit}}\), this is verbatim `G{LA} pre:S`). On the equality family (`y ← y ± c`), sending \(h_0\) costs \(O(w)\) bits.
   - *Order 2 (`pre:S` before `pre:L`):* Both \(a^*, v^*\) and `addr0` belong to \(\{0, N, w\} \cup \Lambda\) (public). For all sufficiently large lengths (choosing \(m > c_P\) at near-top lengths \(n = Q - m\) so \(n \ne Q - c\) for every negative literal \(-c\)), whether `addr0 = a^*` is fixed syntactically:
     - If `addr0 ≠ a^*`: `pre:L` loads an original word in \(8\mathbb Z\), reducing verbatim to `G{LA} pre:S`.
     - If `addr0 = a^*`: `dst0` receives \(v^* \in \{0, N, w\} \cup \Lambda\), all other registers stay in \(8\mathbb Z\), and at most one cell \(a^*\) differs from \(M_0\). All non-parity, multiplicative, and literal-cursor rows hold as in `G{LA} pre:S`. For \(y \gets y \pm r\) or \(r - y\): if the single `LOAD` in `C:AL` writes \(r\), `preS_trap_invariant` (which holds for **arbitrary** initial \((y_0, r_0)\)) still traps every load in `C:AL` inside at most 5 of 8 residue classes mod 8; if it does not write \(r\), then \(r\) stays constant at \(r_0 \in \{0, N, w, v^*\} \subseteq \{0, N, w\} \cup \Lambda\), which satisfies \(q = 1, |\delta| = O_P(w)\) at near-top lengths \(n = Q - m\) and is excluded by the \(q\)-block ownership protocol of [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md) (for \(y \gets y \pm r\)) or by size-2 orbits on the mod-8 base (for \(y \gets r_0 - y\)).
3. **Post-exit accounting (`dead_stores_read_zero`, `exitLoadedAddrs_length`).** Any `post:S` with no subsequent `LOAD` is deleted by R-d; any `post:A` or `post:L` (including `post:L, post:S`) runs only after leaving `C:AL`, executing at most one additional `LOAD`, handled directly by Lemma E (1 extra cell on the mod-8 base, \(O(w)\) extra bits on the equality family).

---

## 2. The eleven excluded classes

| # | Allocation | Recurrent parts | Off-cycle data | Labeled | 2V graphs | Reduction / proof |
|---|---|---|---|---:|---:|---|
| 1 | `L1S1A1B3` | `C:- C:AL \|seq` | `mid:S,` | 216 | 72 | `C:AL → S → C:-`: dead `post:S` (R-d + one-site); `C:- → S → C:AL`: single `pre:S` (`G{LA} pre:S`) |
| 2 | `L1S1A1B3` | `C:- C:AL \|seq` | `pre:S,` | 216 | 72 | Single `pre:S` before `C:AL` (`G{LA} pre:S`; `C:-` acyclic on halting runs) |
| 3 | `L1S1A1B3` | `C:AL` | `pre:S,` | 5,328 | 2,880 | Subcase of `G{LA} pre:S` ([mod-8 traps](mod-eight-one-site-trap-and-excluding-pre-store.md)) |
| 4 | `L1S1A1B3` | `C:AL C:S \|seq` | `-` | 2,232 | 1,368 | `C:AL → C:S`: dead store loop (R-d); `C:S → C:AL`: `cS_loop_single_cell` \(\Rightarrow\) `G{LA} pre:S` |
| 5 | `L1S1A2B2` | `C:AL` | `post:A,pre:S,` | 360 | 264 | Single `pre:S` (`G{LA} pre:S`) + `post:A` (Lemma E) |
| 6 | `L1S1A2B2` | `C:AL` | `post:S,pre:A,` | 360 | 264 | Dead `post:S` (R-d) + single `pre:A` ([q-block ownership](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md), \(D=1\)) |
| 7 | `L1S2A1B2` | `C:AL` | `post:S,pre:S,` | 360 | 264 | Dead `post:S` (R-d) + single `pre:S` (`G{LA} pre:S`) |
| 8 | `L2S1A1B2` | `C:AL` | `post:L,post:S,` | 960 | 864 | Zero `pre` code; pure Lemma E (at most 1 `post:L` + 1 `post:S` after `C:AL`) |
| 9 | `L2S1A1B2` | `C:AL` | `post:L,pre:S,` | 360 | 264 | Single `pre:S` (`G{LA} pre:S`) + 1 `post:L` (Lemma E) |
| 10 | `L2S1A1B2` | `C:AL` | `post:S,pre:L,` | 360 | 264 | Dead `post:S` (R-d) + single `pre:L` (mod-8 `8ℤ` load; \(O(w)\)-bit equality prefix) |
| 11 | `L2S1A1B2` | `C:AL` | `pre:L,pre:S,` | 528 | 240 | `preL_then_preS_mod8` / `preS_then_preL_mod8` + `G{LA} pre:S` + \(q=1\) ownership (\(D=1\)) |
| **Total** | | | | **11,280** | **6,816** | **11 of 26 classes excluded (`976/29/14 → 987/18/14`)** |

Single-verdict (`1V`) graphs in every row are already excluded by Lemma V of [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md).

---

## 3. Why `L2S1A1B2 C:ALL pre:S` stays open here (an explicit two-load indirection gadget)

Unlike the 11 classes above (all of which have only **one** `LOAD` inside `C:AL`), `L2S1A1B2 C:ALL pre:S` has **two** `LOAD`s inside its cycle. On a mod-8 base whose nonzero ASCII words lie in \([10 Q/256, 126 Q/256]\) (hence point strictly into empty zero memory \([L, Q)\)), the following 6-instruction loop visits **every single input word** \(y \in \{1, 2, \dots, L-1\}\):
```text
pre:S:  M[0] ← 1
C:ALL:  t ← M[y];  r ← M[t];  y ← r - y   (mod Q)
```
Indeed, starting at \(y = k \in [1, L)\), `t ← M[k]` loads a nonzero ASCII word in \([L, Q)\), so `r ← M[t] = 0`, and `y` becomes \(-k \pmod Q \in [Q - L, Q)\); on the next turn, `t ← M[-k] = 0`, `r ← M[0] = 1`, and `y` becomes \(1 - (-k) = k + 1\). Thus `C:ALL pre:S` genuinely breaks the mod-8 residue trap and needs a dedicated equality-family argument (left open among the remaining 15 five-slot-schedule classes, along with `C:AL pre:A,pre:S`, `C:AL pre:S,pre:S`, `C:AAL`, `C:ALS`, and `C:ASL`).

---

## 4. Verification and standard tests

- **Lean 4 formalization:** [ElevenFiveSlotClasses.lean](../lean/ElevenFiveSlotClasses.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, proving `cS_loop_single_cell`, `cS_loop_preserves_mod8`, `preL_then_preS_mod8`, `preS_then_preL_mod8`, `exitLoadedAddrs_length`, and `dead_stores_read_zero`.
- **Executable audit:** [eleven_five_slot_classes_audit.py](../audits/eleven_five_slot_classes_audit.py) cross-checks all 11 rows directly against [six_slot_five_slot_schedule_class_split.tsv](../audits/six_slot_five_slot_schedule_class_split.tsv) (confirming `11,280` labeled / `6,816` two-verdict excluded, `9,912` labeled / `6,600` two-verdict remaining across the other 15 classes) and explicitly simulates the `C:ALL pre:S` two-load indirection gadget visiting all 99/99 input words on a synthetic mod-8 base.
- **Standard tests & scope:** Program-size exclusions at every speed at standard width \(D = 1\) (matching [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md)); no deterministic time lower bound for unrestricted 3-SAT is claimed. Existing fixtures in `audits/six_slot_control_classes.tsv` are kept untouched to preserve backward compatibility of older audit scripts.
