# Excluding `L1S1A2B2 C:AL pre:A,pre:S` moves the six-instruction map to `999/6/14`

In [excluding-three-pre-store-classes.md](excluding-three-pre-store-classes.md), excluding three `pre:S` five-slot-schedule classes brought the six-instruction map to `998/7/14`. This note completely excludes **`L1S1A2B2 C:AL pre:A,pre:S`** (all **528 labeled graphs**, **240 two-verdict graphs**) at standard width \(D = 1\) (\(w = 16\lceil\log_2(N+2)/16\rceil\)), advancing the six-instruction map conceptually from `998/7/14` to **`999/6/14`** (**98.0% of all 1,019 classes excluded**, leaving only **6** single-load `L1` `REDUCES` classes: 2 one-site classes and 4 five-slot-schedule classes).

Every case is closed by combining:
1. **Branch-free prologue (`B2` two-verdict topology):** Both branches are reachable from `C:AL`, so the prologue unconditionally runs one `pre:A` (`u ← op(α, β)` from `{0, n, w} ∪ Λ`) and one `pre:S` (`M[a*] ← v*` with `a*, v* ∈ {0, n, w, u} ∪ Λ`).
2. **Simple-cycle `d_L = y` collapse:** Because `C:AL` is a simple cycle, any `LOAD` targeting `y` overwrites `y` from `H ∪ {v*}` every turn, confining all registers to `O_P(1)` values.
3. **Arbitrary-entry multiplication & planted-cell mod-8 traps** (formalized in pure Lean 4, [PreArithPreStoreExclusion.lean](../lean/PreArithPreStoreExclusion.lean), zero `sorry`, zero warnings; audited in [pre_arith_pre_store_exclusion_audit.py](../audits/pre_arith_pre_store_exclusion_audit.py)):
   - For `y ← y · r` with arbitrary odd `(y_0, r_0)` and one planted odd cell `v*`: after at most one pre-load step `y_1 = y_0 · r_0`, every subsequent odd value of `y mod 8` stays in `{y_1, y_1 · v*}` since `(v*)^2 ≡ 1 (mod 8)` (`odd_sq_mod8`, `mul_preA_preS_invariant`), so across the entire run `y mod 8` visits at most **3 of 4** odd classes (`odd_three_miss_one_mod8`).
   - For `y ← y ± r` and `y ← r - y` with `r ← M[y]` in either cycle ordering (`L → A` or `A → L`), arbitrary entry `(y_0, r_0)` and one planted cell `M[a*] = v*` trap `y mod 8` in at most **3** classes for `y ± r` (`preA_preS_add_trap`) and at most **5** classes for `r - y` (`preA_preS_revSub_trap`), missing at least 3 of 8 residue classes mod 8.
4. **Exact \(q\)-block stride ownership for fixed prologue stride \(z \in \{0, n, w, u, v^*\}\):** Whenever `r` is constant (`d_L ≠ r`, or `r ← M[a*]`), `z` satisfies \(q' z = k' Q + \delta'\) with \(q' = 2^{s'} = O_P(1)\) and \(|\delta'| = O_P(w^2)\) at near-top power-of-two widths \(w = 16 \cdot 2^r\), yielding \(O_P(w^3) = o(k)\) communication on the near-top two-party equality family via [QBlockStrideOwnership.lean](../lean/QBlockStrideOwnership.lean).

Also records the exact remaining obstructions that keep the last 4 five-slot-schedule classes (`C:AAL pre:S`, `C:AAL pre:A`, `C:ALS pre:A`, `C:ASL pre:A`) open among the 6 survivors. No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed at standard width \(D = 1\).

---

## 1. Complete exclusion of `L1S1A2B2 C:AL pre:A,pre:S`

**Theorem 1.** *At standard width \(D = 1\), no program in `L1S1A2B2 C:AL pre:A,pre:S` (all 528 labeled graphs, 240 `2V` graphs) decides ordinary DIMACS SAT, at any speed.*

*Proof.* The 288 single-verdict (`1V`) graphs are excluded by Lemma V. Fix any `2V` graph. By Lemma 1 of [excluding-six-two-load-five-slot-classes.md](excluding-six-two-load-five-slot-classes.md), both branches of `B2` are reachable from `C:AL`, so the prologue is branch-free and executes one `pre:A` (`u ← op(α, β)` with \(\alpha, \beta \in \{0, n, w\} \cup \Lambda\)) and one `pre:S` (`M[a*] ← v*` with \(a^*, v^* \in \{0, n, w, u\} \cup \Lambda\)) in fixed order. At entry to `C:AL`, memory is static with image \(H' = H \cup \{v^*\}\) and every register holds a public value in \(Z_{\mathrm{entry}} \subseteq \{0, n, w, u\}\). At near-top power-of-two widths \(w = 16 \cdot 2^r\) (\(n = Q - m\), \(w \mid n\)), every \(z \in \{0, n, w, u, v^*\} \cup \Lambda\) satisfies \(q' z = k' Q + \delta'\) with \(q' = 2^{s'} = O_P(1)\), \(s' = 0 \lor k'\) odd, and \(|\delta'| = O_P(w^2)\) by Lemmas 1 and 2 of [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md).

Let `d_L ← M[p_L]` be the sole `LOAD` and \(\iota\) (destination \(y\)) the sole `ARITH` in the simple cycle `C:AL`.

- **Case 1 (`d_L = y`):** `LOAD` overwrites \(y\) from \(H'\) on every turn of the simple cycle while all other registers remain in \(Z_{\mathrm{entry}}\), confining every register to \(O_P(1)\) values and reading \(O_P(1)\) addresses.
- **Case 2 (`d_L ≠ y`):** \(y\) is never overwritten by `LOAD`.
  - *Site ignoring old \(y\); move, constant, comparison, bitwise, shift, rotation; \(y \gets c - y\):* Excluded on the mod-8 base with \(B' = H' \cup Z_{\mathrm{entry}} \cup \Lambda\) (\(o(N/w)\) addresses).
  - *\(y \gets y \pm y\):* Always even after turn 0 (at most 1 odd address \(y_0\)).
  - *\(y \gets y \pm c\) (fixed literal \(c\)):* Excluded on the two-party equality family by adding public \((a^*, v^*)\) and \(Z_{\mathrm{entry}}\) to \(B_0\) in \(O(w)\) bits (`O_P(w)`-bit cursor protocol).
  - *Multiplication involving \(y\):* For \(y \cdot y\), \(y^2 \equiv 1 \pmod 8\) for odd \(y\), giving \(\le 2\) odd classes mod 8. For \(y \cdot c\), \(c^2 \equiv 1 \pmod 8\) gives \(\le 2\) odd classes mod 8. For \(y \cdot r\) (\(r \ne y\)): if `d_L ≠ r`, `r` is constant \(r_0\) (\(\le 2\) odd classes); if `d_L = r`, after at most one pre-load multiplication \(y_1 = y_0 r_0 \bmod Q\) (in ordering `A → L`), every subsequent multiplier loaded from memory on the mod-8 base is either \(\equiv 0 \pmod 8\) or \(v^*\), so `mul_preA_preS_invariant` + `odd_three_miss_one_mod8` confine all odd values of \(y \bmod 8\) to at most 3 of 4 odd classes, missing \(\ge 1/8\) of all sensitive tail words.
  - *\(y \gets y \pm r\) or \(y \gets r - y\) (\(r \ne y\)):*
    - *If `d_L ≠ r`:* \(r = r_0 \in \{0, n, w, u\}\) is constant. For \(y \gets r - y\), \(y\) oscillates in a 2-cycle. For \(y \gets y \pm r_0\), on the near-top equality family Alice and Bob add public \((a^*, v^*)\) and \(Z_{\mathrm{entry}}\) to \(B_0\) (`O(w)` bits) and apply `QBlockStrideOwnership` (`≤ 2|δ'| = O_P(w^2)` handoffs/lap, \(O_P(w^3) = o(k)\) total communication).
    - *If `d_L = r` (`r ← M[p_L]`):*
      - `p_L` literal or fixed register \(\notin \{y, r\}\): constant \(r = M[p_L]\). If \(p_L \ne a^*\), on the mod-8 base \(r \equiv 0 \pmod 8\) forever (\(\le 3\) classes mod 8 even with 1 pre-load step). If \(p_L = a^*\), \(r = v^*\) is a public \(q'\)-stride excluded on the near-top equality family exactly as above.
      - `p_L = r`: static pointer chase in \(H'\), reading \(O_P(1)\) cells.
      - `p_L = y` (`r ← M[y]`): on the mod-8 base (\(M[x] \equiv 0 \pmod 8\) for all \(x \ne a^*\)), let \(y_1\) be \(y_0\) (in ordering `L → A`) or \(\iota(y_0, r_0)\) (in ordering `A → L`). Thereafter `r ← M[y]` precedes every \(\iota\), so `preA_preS_add_trap` confines \(y \bmod 8\) to \(\{y_0, y_1, a^* \pm v^*\}\) (\(\le 3\) classes) for \(y \gets y \pm r\), and `preA_preS_revSub_trap` confines \(y \bmod 8\) to \(\{y_0, y_1, -y_1, v^* - a^*, a^* - v^*\}\) (\(\le 5\) classes) for \(y \gets r - y\), missing at least \(3/8\) of all sensitive tail words. \(\square\)

---

## 2. Verification, final 6 `REDUCES` classes, and standard tests

- **Lean 4 formalization:** [PreArithPreStoreExclusion.lean](../lean/PreArithPreStoreExclusion.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`odd_sq_mod8`, `mul_preA_preS_invariant`, `odd_three_miss_one_mod8`, `preA_preS_add_trap`, `preA_preS_revSub_trap`).
- **Executable audit:** [pre_arith_pre_store_exclusion_audit.py](../audits/pre_arith_pre_store_exclusion_audit.py) verifies exact TSV counts (`528` labeled, `240` `2V`) and simulates 3,000 arbitrary-entry `A → L` mod-8 traces across multiplication, add/sub, and `revSub` (`max mul odd = 2`, `max add = 3`, `max revSub = 5`).
- **Map status (`999/6/14`, 98.0% excluded):** Only **6 single-load (`L1`) `REDUCES` classes** remain across the entire 1,019-class six-instruction map (existing fixtures in `audits/six_slot_control_classes.tsv` remain untouched):
  - **2 one-site classes (`1,080` PRE):**
    - `L1S0A2B3 C:A C:AL |seq` (`720` PRE): iterated prologue loop `C:A` computing stride \(z\).
    - `L1S0A3B2 C:AL pre:A,pre:A` (`360` PRE): two composed prologue `ARITH` ops (open case: shift by computed shift count `u mod w`, e.g. `n >> (n >> 1)`).
  - **4 five-slot-schedule classes (`1,728` `2V`):**
    - `L1S1A2B2 C:AAL pre:S` (`288` `2V`): open case `M[0] ← 1; x ← M[p]; y ← y + x; p ← p + y` breaks mod-4/mod-8 parity in Place B.
    - `L1S0A3B2 C:AAL pre:A` (`864` `2V`): open case `pre:A` supplies an odd initial `y_0` or `p_0` into Place B (`y ← y + x; p ← p + y`).
    - `L1S1A2B2 C:ALS pre:A` (`288` `2V`) and `L1S1A2B2 C:ASL pre:A` (`288` `2V`): open cases `q' ≥ 2` shifted crossed scan (`M[x] ← p + u; p ← p + u` with `u ≈ Q/2`) and `q' ≥ 2` odd marker `M[p] ← u` (`u ≈ Q/2`).
- **Standard tests:** Program-size exclusion at every speed at standard width \(D = 1\) (does not claim any deterministic time bound for unrestricted 3-SAT); passes the same three standard checks as [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md).
