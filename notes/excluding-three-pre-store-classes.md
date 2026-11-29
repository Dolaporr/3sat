# Excluding three `pre:S` five-slot-schedule classes moves the six-instruction map to `998/7/14`

In [excluding-last-two-load-class.md](excluding-last-two-load-class.md), removing the last two-load class brought the six-instruction map to `995/10/14`, leaving 10 single-load (`L1`) `REDUCES` classes. This note completely excludes three of the four `pre:S`-prologue five-slot-schedule classes at **every** admissible width \(D \ge 1\):

| Class | Labeled | Two-verdict (`2V`) | Width scope |
| --- | ---: | ---: | --- |
| `L1S2A1B2 C:AL pre:S,pre:S` | 264 | 120 | every \(D \ge 1\) |
| `L1S2A1B2 C:ALS pre:S` | 480 | 288 | every \(D \ge 1\) |
| `L1S2A1B2 C:ASL pre:S` | 480 | 288 | every \(D \ge 1\) |
| **Total (3 classes)** | **1,224** | **696** | **every \(D \ge 1\)** |

Advancing the six-instruction map conceptually from `995/10/14` to **`998/7/14`** (97.9% of all 1,019 classes excluded; only **7** `REDUCES` classes remain: 2 one-site classes and 5 five-slot-schedule classes).

Four new mechanisms — formalized in pure Lean 4 ([ThreePreStoreClasses.lean](../lean/ThreePreStoreClasses.lean), zero `sorry`, zero warnings) and audited ([three_pre_store_classes_audit.py](../audits/three_pre_store_classes_audit.py)) — handle the exact ways an odd prologue write `M[a*] ← v*` (or two prologue writes) can interact with a single-load cycle:

1. **Two-planted-cell mod-8 traps (`C:AL pre:S,pre:S`):** With `r ← M[y]` on the mod-8 base (`M[u] ≡ 0 mod 8` outside `{a_1*, a_2*}`), starting from \(y_0 \in \{0, n, w\} \subseteq 8\mathbb Z\), `y ← y ± r` stays in at most 3 of 8 residue classes (`two_preS_add_trap`) and `y ← r - y` stays in at most 5 of 8 residue classes (`two_preS_revSub_trap`, `five_residues_miss_three_mod8`).
2. **Unary reverse-link `x ← M[p]; M[x] ← p; p ← f(x)` with odd `pre:S`:** Every bitwise op satisfies \(f^3 = f\) (`bool_unary_cube_eq`, giving \(O_P(1)\) addresses); \(c - x\) is an involution; \(x \cdot c\) stays \(\equiv 0 \pmod 8\) after leaving \(\{a^*, c v^*\}\) on the mod-8 base; and \(x \pm c\) traps in a cycle of length \(\le 3\) on the homogeneous base once \(f(A)\) reads zero.
3. **Self-mark `M[p] ← p; p ← p ± x / x - p` even-lockout invariant (`C:ALS/C:ASL pre:S`):** On the homogeneous even-word base, the single visit to `a*` immediately overwrites `M[a*] ← a*` (even), and any odd excursion marks at most 4 odd addresses before returning to an even cursor (`2q` or `0`) with every even address holding an even word — locking `p` to even addresses forever (`even_memory_locks_even_cursor`, `selfMark_add_returns_even`, `selfMark_sub_returns_zero`).
4. **Unshifted reverse-link `M[x] ← p` with `p ← p ± x / x - p`:** Since `M[a] = M_0[a]` forever outside `H' = H ∪ {v*}` ([UnshiftedFunctionalScan.lean](../lean/UnshiftedFunctionalScan.lean)), on the homogeneous base the first visit to a sensitive tail cell \(r\) outside \(2|H'| + 2\) exceptions lands at \(q \in \{r+A, r-A, A-r\}\) with \(M[q] = M[-q] = 0\) forever, freezing `p ± x` at \(q\) and trapping `x - p` in \(\{q, -q\}\) (`unshifted_additive_freeze`, `unshifted_revSub_two_cycle`).

Also records why the fourth `pre:S` class (`L1S1A2B2 C:AAL pre:S`) stays open among the 7 survivors: the 6-instruction gadget `M[0] ← 1; loop: x ← M[p]; y ← y + x; p ← p + y` injects `1` into `y`, breaking the mod-4 / mod-8 parity invariant of Place B in [read-only-five-instructions-on-ordinary-sat.md](read-only-five-instructions-on-ordinary-sat.md).

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed.

---

## 1. Excluding `L1S2A1B2 C:AL pre:S,pre:S`

**Theorem 1.** *At every admissible width \(D \ge 1\), no program in `L1S2A1B2 C:AL pre:S,pre:S` (all 264 labeled graphs, 120 `2V` graphs) decides ordinary DIMACS SAT, at any speed.*

*Proof.* The 144 single-verdict (`1V`) graphs are excluded by Lemma V. Fix any `2V` graph. By Lemma 1 of [excluding-six-two-load-five-slot-classes.md](excluding-six-two-load-five-slot-classes.md), both branches of `B2` are reachable from `C:AL`, so the prologue is branch-free and executes two unconditional `STORE`s `M[a_1*] ← v_1*`, `M[a_2*] ← v_2*` with \(a_i^*, v_i^* \in \{0, n, w\} \cup \Lambda\). Every register enters the simple cycle `C:AL` (`d_L ← M[p_L]` and numerical site \(\iota\) writing \(y\)) with a native value in \(\{0, n, w\} \subseteq 8\mathbb Z\), and memory is static thereafter with image \(H' = H \cup \{v_1^*, v_2^*\}\).

- **If `d_L = y`:** Because `C:AL` is a simple cycle, \(y\) is overwritten from \(H'\) on every turn while all other registers stay in \(\{0, n, w\}\), confining \(y\) to \(O_P(1)\) distinct values for any opcode \(\iota\).
- **If `d_L ≠ y`:** \(y\) is never overwritten by `LOAD`, and starts even (\(y_0 \in \{0, n, w\} \subseteq 8\mathbb Z\)).
  - Site ignoring old \(y\); move, constant, comparison, bitwise, shift, rotation; \(y \gets c - y\): excluded on the mod-8 base with \(B' = H' \cup \{0, n, w\} \cup \Lambda\) (\(o(N/w)\) addresses).
  - Multiplication involving \(y\) (\(y \cdot y\), \(y \cdot c\), \(y \cdot r\)) and \(y \gets y \pm y\): since \(y_0\) is even and \(y\) is never overwritten by `LOAD`, \(y\) stays even forever, missing all odd sensitive tail words.
  - \(y \gets y \pm c\) (fixed literal \(c\)): excluded on the word-aligned two-party equality family by adding both public planted pairs \((a_1^*, v_1^*), (a_2^*, v_2^*)\) to \(B_0\) in \(O(w)\) bits and running the \(O_P(w)\)-bit cursor protocol.
  - \(y \gets y \pm r\) or \(y \gets r - y\) (\(r \ne y\)):
    - If `d_L ≠ r`: \(r \in \{0, n, w\} \subseteq 8\mathbb Z\) forever, so \(y \in 8\mathbb Z\) forever.
    - If `d_L = r` and `p_L` is a literal or register \(\notin \{y, r\}\): constant address (\(\le 1\) cell).
    - If `d_L = r` and `p_L = r`: static pointer chase in \(H'\), reading \(O_P(1)\) cells.
    - If `d_L = r` and `p_L = y`: on the mod-8 base (\(M[u] \equiv 0 \pmod 8\) for all \(u \notin \{a_1^*, a_2^*\}\)), in both cycle orderings (`L → A` and `A → L`, since \(r_0, y_0 \in 8\mathbb Z\) makes the first `A` output \(\equiv 0 \pmod 8\)), `two_preS_add_trap` keeps \(y \bmod 8\) in at most 3 of 8 classes for \(y \gets y \pm r\), and `two_preS_revSub_trap` + `five_residues_miss_three_mod8` keep \(y \bmod 8\) in at most 5 of 8 classes for \(y \gets r - y\), missing at least \(3/8\) of all sensitive tail words. \(\square\)

---

## 2. Excluding `L1S2A1B2 C:ALS pre:S` and `L1S2A1B2 C:ASL pre:S`

**Theorem 2.** *At every admissible width \(D \ge 1\), no program in `L1S2A1B2 C:ALS pre:S` (480 labeled, 288 `2V`) or `L1S2A1B2 C:ASL pre:S` (480 labeled, 288 `2V`) decides ordinary DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) graphs are excluded by Lemma V. Fix any `2V` graph. By Lemma 1 of [excluding-six-two-load-five-slot-classes.md](excluding-six-two-load-five-slot-classes.md), the prologue is branch-free and executes one public `pre:S` (`M[a*] ← v*`, \(a^*, v^* \in \{0, n, w\} \cup \Lambda\)). We verify every row of [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md):

1. **One fixed scratch address (`M[a] ← payload`):** Avoiding \(a\) and \(a^*\) makes \(M[a^*] = v^*\) public; the 2-query obstruction holds verbatim.
2. **Writing through the raw word (`M[x] ← x` or `M[x] ← c`):** Translating the \(t\) private sites away from \(B' = H \cup \{c, x_0, a^*, v^*\}\) leaves \(2^{|B'|} = O_P(1) \ll \Omega(2^t/t^2)\) contexts per site.
3. **Coincident destinations / self-addressed `x ← M[x]` with variable `STORE`:** Adding \(v^*\) enlarges \(H\) to \(H' = H \cup \{v^*\}\) of size \(h + 1 = O_P(1)\); all compulsory-read bounds hold verbatim.
4. **Unary cursor `p ← f(x)` with variable `STORE`:**
   - `STORE` through \(p\) before `LOAD`: destroys every original except at most \(a^*\).
   - `STORE` through \(p\) after `LOAD`: raw writeback `M[p] ← x` is read-only (`G{LA} pre:S`, already excluded by [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md)); fixed payload `M[p] ← c` gives bounded addresses \(f(H' \cup \{c\})\); self-mark `M[p] ← p` and mark-value `M[x] ← f(x)` explicitly retain \(O_P(1)\) prologue writes in [adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md).
   - **Old-cursor writeback `x ← M[p]; M[x] ← p; p ← f(x)`:** By [UnshiftedFunctionalScan.lean](../lean/UnshiftedFunctionalScan.lean), \(M[u] = M_0[u]\) forever for every \(u \notin H' = H \cup \{v^*\}\).
     - Constant, move, comparison, \(x - x\), \(x \oplus x\), shift/rot with \(x\) as count: \(O_P(w)\) image.
     - Shift/rot with \(x\) as data: \(O((h + 2)w)\) forward-orbit addresses.
     - Bitwise \(f(x) = \mathrm{op}(x, c)\): by `bool_unary_cube_eq`, \(f^3(x) = f(x)\) for all \(x\), so every cursor stays in \(\{p_0\} \cup H' \cup f(H' \cup \{p_0\}) \cup f^2(H' \cup \{p_0\})\) (\(O_P(1)\) addresses).
     - \(c - x\): involution (\(f^2 = \mathrm{id}\)), so \(O_P(1)\) addresses.
     - \(x + x\), even \(c \cdot x\), \(x \cdot x\): even or \(\in \{0, 1, 4\} \pmod 8\) (misses \(\ge 4/8\) of tail cells).
     - Odd \(c \cdot x\): on the mod-8 base, after leaving \(\{a^*, c v^*\}\) every read outside \(H'\) returns a multiple of 8, confining all subsequent cursors to \(8\mathbb Z\) (\(\le 2\) odd tail cells visited).
     - \(x \pm c\) (\(c \ne 0\)): on the homogeneous base (with \(A \in [\frac{9}{256}Q, \frac{127}{256}Q)\) and \(f(H) \cap ([0, L) \cup H' \cup \{a^*\}) = \emptyset\)), the first visit to a sensitive tail cell \(p_1\) steps \(p_1 \to q_A := f(A) \to f(0)\), and from \(f(0)\) the execution traps in a cycle of length \(\le 3\) (`{f(0)}`, `{f(0), f(h_0)}`, or `{a*, f(v*), f(h_1)}`).
5. **Public cursor `p ← f(p)` with variable `STORE`:** `pre:S` does not affect \(p\), so the even-base analysis still leaves only odd literal translation \(p \gets p + d\). Unshifted crossed scan (`M[x] ← p_old`) and shifted crossed scan (`M[x] ← p_new`) explicitly allow a preliminary public store in [unshifted-crossed-scan-without-a-clock.md](unshifted-crossed-scan-without-a-clock.md) and [arbitrary-stride-private-sign-erasure.md](arbitrary-stride-private-sign-erasure.md); `STORE` through \(p\) before `LOAD` destroys originals; after `LOAD`, raw writeback is read-only and self-mark/fixed-mark stabilizes in 3 periods on the equality family (\(O_P(w)\) bits).
6. **Mixed cursor `p ← f(p, x)` with variable `STORE`:**
   - Shifts, rotations, bitwise, comparisons: bounded palette \(H'\) misses \(\Theta(N/w)\) originals.
   - `p ← p * x`: \(p_0 \in \{0, n, w\}\) is even and never overwritten by `LOAD`, so \(p\) stays even forever regardless of \(v^*\).
   - `p ← p ± x` or `x - p`:
     - `M[x] ← x` or `M[x] ← c`: Row 2 above.
     - `M[p] ← ...` before `LOAD`: destroys originals except at most \(a^*\).
     - `M[p] ← x` after `LOAD`: static memory (`G{LA} pre:S`, already excluded).
     - `M[p] ← c` after `LOAD`: for odd \(c\), [odd-self-marked-cursors-without-a-clock.md](odd-self-marked-cursors-without-a-clock.md) explicitly allows finitely many prologue exceptions; for even nonzero \(c\), the translation/reflection graph decomposes into components with at most \(2|c|\) total bichromatic edges crossing \(J = \{p : \|p\| \le L\}\), so the exact same \(O_P(w)\)-bit color-interval splice applies (and \(c = 0\) freezes or 2-cycles on marked cells).
     - **Self-mark `M[p] ← p` after `LOAD`:** On the homogeneous even-word base, if \(a^*\) is odd or \(v^*\) is even then \(p\) stays even forever. If \(a^*\) is even and \(v^*\) is odd, the first visit to \(a^*\) immediately overwrites \(M[a^*] \gets a^*\) (even!), leaving every cell in memory even and sending \(p\) to \(p_1 \in \{a^* + v^*, a^* - v^*, v^* - a^*\}\) (odd). Every odd cell subsequently marked is at an odd address (`≤ 2` for `p ± x`, `≤ 4` for `x - p`), and upon hitting public zero memory \([L, Q)\) the second read returns \(p\) to an even address (`2 q` by `selfMark_add_returns_even`, or `0` by `selfMark_sub_returns_zero`). Because every even address in \(M\) holds an even word, `even_memory_locks_even_cursor` locks \(p\) to even addresses forever (at most 4 odd addresses visited overall!).
     - **Reverse-link `M[x] ← p`:** By [UnshiftedFunctionalScan.lean](../lean/UnshiftedFunctionalScan.lean), \(M[u] = M_0[u] = 0\) forever for every \(u \in [L, Q) \setminus (H' \cup \{a^*\})\). On the homogeneous base, the first visit to any sensitive tail cell \(r\) outside the at most \(2|H'| + 2\) cells with \(\pm q \in H' \cup \{a^*\}\) jumps to \(q \in \{r + A, r - A, A - r\} \in [L, Q)\) and freezes at \(q\) (`unshifted_additive_freeze`) or traps in \(\{q, -q\}\) (`unshifted_revSub_two_cycle`). \(\square\)

---

## 3. Verification, remaining 7 `REDUCES` classes, and standard tests

- **Lean 4 formalization:** [ThreePreStoreClasses.lean](../lean/ThreePreStoreClasses.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`two_preS_add_trap`, `two_preS_revSub_trap`, `five_residues_miss_three_mod8`, `bool_unary_cube_eq`, `even_memory_locks_even_cursor`, `selfMark_add_returns_even`, `selfMark_sub_returns_zero`, `unshifted_additive_freeze`, `unshifted_revSub_two_cycle`).
- **Executable audit:** [three_pre_store_classes_audit.py](../audits/three_pre_store_classes_audit.py) cross-checks TSV counts (`1,224` labeled / `696` `2V` excluded; `3,408` labeled / `1,968` `2V` remaining across 5 five-slot-schedule classes), simulates 2,000 random two-`pre:S` mod-8 traces (`max add = 3`, `max revSub = 5`), and tests unshifted unary `x + c` / `x * c` and self-mark `M[p] ← p` with odd `pre:S` at \(Q = 2^{16}\) (`max tail hits = 1`, `max odd hits = 1`, `max self-mark odd addrs = 4`).
- **Map status (`998/7/14`, 97.9% excluded):** Only **7 single-load (`L1`) `REDUCES` classes** remain across the entire 1,019-class six-instruction map (existing fixtures in `audits/six_slot_control_classes.tsv` remain untouched):
  - 2 one-site classes (`1,080` PRE): `L1S0A2B3 C:A C:AL |seq`, `L1S0A3B2 C:AL pre:A,pre:A`.
  - 5 five-slot-schedule classes (`1,968` `2V`): `L1S1A2B2 C:AAL pre:S`, `L1S0A3B2 C:AAL pre:A`, `L1S1A2B2 C:AL pre:A,pre:S`, `L1S1A2B2 C:ALS pre:A`, `L1S1A2B2 C:ASL pre:A`.
- **Standard tests:** Program-size exclusion at every speed across all \(D \ge 1\) (not a time lower bound for unrestricted 3-SAT); passes the same three standard checks as [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md).
