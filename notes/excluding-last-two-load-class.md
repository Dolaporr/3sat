# Excluding the last two-load class `L2S0A2B2 C:AL pre:A,pre:L` moves the six-instruction map to `995/10/14`

In [excluding-six-two-load-five-slot-classes.md](excluding-six-two-load-five-slot-classes.md), excluding all six remaining five-slot-schedule two-load classes brought the six-instruction map to `994/11/14`, leaving only **one** two-load `REDUCES` class anywhere in the entire 1,019-class map: the one-site class **`L2S0A2B2 C:AL pre:A,pre:L`** (1,056 labeled graphs, 480 `PRE` graphs).

This note completely excludes `L2S0A2B2 C:AL pre:A,pre:L` at standard width \(D = 1\) (\(w = 16\lceil\log_2(N+2)/16\rceil\)), advancing the six-instruction map conceptually from `994/11/14` to **`995/10/14`** (97.6% of all 1,019 classes excluded). **Zero** two-load `REDUCES` classes remain anywhere in the six-instruction map: all 10 remaining `REDUCES` classes (2 one-site classes and 8 five-slot-schedule classes) are single-load (`L1`).

The proof closes the single remaining case — a length-dependent stride \(y \gets y \pm z\) where `pre:L` loads a public word \(v = M_0[a_{\mathrm{pre}}]\) before `pre:A` computes \(z = \mathrm{op}(\alpha, \beta)\) — via two exact number-theoretic regimes formalized in pure Lean 4 ([LastTwoLoadClassExclusion.lean](../lean/LastTwoLoadClassExclusion.lean), zero `sorry`, zero warnings) and audited ([last_two_load_class_audit.py](../audits/last_two_load_class_audit.py)):

1. **Exact coprime identities on the strict `p cnf` near-top equality family:** Aligning the interior header words \(1, \ldots, K\) to byte 0 (`h_hdr = "1" + "0"*(b-1) = allZeros(b) + 1`), setting word 0 to `"p cnf 1" + "0"*(b-7) = allZeros(b) + C_0` (\(C_0 = 264{,}115{,}762{,}425{,}920\)), and padding words \(K + 2, \ldots, 2w\) with `allSpaces(b)` ensures that for every public address \(a_{\mathrm{pre}} \in \{0, n, w\} \cup \Lambda\), the loaded word \(v = M_0[a_{\mathrm{pre}}]\) satisfies \(q_0 v = k_0 Q + \delta_0\) with \(q_0 \in \{1, 85, 255\}\) and \(|\delta_0| = O(1)\).
2. **Two-regime width split (`w = 16 · 2^r` vs. LTE `w = 16 · 3^a`):**
   - *Regime 1 (`w = 16 · 2^r`, so \(w \mid Q\)):* Covers every `pre:A` operation except shifts/rotations using \(v\) as the shift count (including `+`, `-`, `*`, all 16 bitwise ops, and shifts/rotations by `{0, n, w} ∪ Λ`, where negative literals satisfy \((-c) \bmod w = w - c\)), yielding \(q z = k Q + \delta\) with \(q \le 255^2 \cdot 2^{c_P} = O_P(1)\) and \(|\delta| = O_P(w^2)\).
   - *Regime 2 (Lifting-The-Exponent width `w = 16 · 3^a`, `b = 2 · 3^a`):* Proves \(3^{a+1} \mid (256^{2\cdot 3^a} - 1)\) by induction (`pow3_dvd_256_pow_sub_one`), hence \(w \mid \mathrm{allSpaces}(b)\) and \(w \mid \mathrm{allZeros}(b)\) (`w_dvd_allSpaces`, `w_dvd_allZeros`). Consequently \(v \bmod w \in \{0, 1, C_0\}\) is a **fixed universal constant independent of \(a\)** for all \(a \ge 31\)! Thus even when `pre:A` uses \(v\) as a data-dependent shift/rotation count, \(z\) still satisfies \(q z = k Q + \delta\) with \(q = O_P(1)\) and \(|\delta| = O_P(w)\).
3. **General coprime `q`-stride reduction (`reduce_general_q_stride`):** Dividing \(q z = k Q + \delta\) by \(g = \gcd(q, |k|)\) produces \(1 \le q' \le q\), \(|\delta'| \le |\delta|\), and \(\gcd(q', |k'|) = 1\), feeding directly into `coprime_no_intermediate_hit` of [TwoLoadPreStoreExclusion.lean](../lean/TwoLoadPreStoreExclusion.lean) for \(O_P(w^3) = o(k)\) equality communication.

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed at standard width \(D = 1\).

---

## 1. LTE divisibility for repeated-byte words and general coprime reduction

**Lemma 1 (LTE divisibility at \(w = 16 \cdot 3^a\)).** *For every integer \(a \ge 0\), with \(w = 16 \cdot 3^a\) and \(b = w/8 = 2 \cdot 3^a\):*
1. \(3^{a+1} \mid (256^b - 1)\).
2. \(w \mid \mathrm{allSpaces}(b)\) and \(w \mid \mathrm{allZeros}(b)\).
3. \((\mathrm{allZeros}(b) + 1) \bmod w = 1\), and for every \(a \ge 31\) (where \(w > C_0 = 264{,}115{,}762{,}425{,}920\)), \((\mathrm{allZeros}(b) + C_0) \bmod w = C_0\).

*Proof.* (1) By induction on \(a\): at \(a = 0\), \(256^2 - 1 = 65{,}535 = 3 \cdot 21{,}845\). For the step \(a \to a + 1\), put \(x = 256^{2\cdot 3^a}\); then \(256^{2\cdot 3^{a+1}} - 1 = x^3 - 1 = (x - 1)(x^2 + x + 1)\). Since \(3^{a+1} \mid (x - 1)\) implies \(x \equiv 1 \pmod 3\), we have \(x^2 + x + 1 \equiv 0 \pmod 3\), giving \(3^{a+2} \mid (x^3 - 1)\).
(2) Since \(255 \cdot \mathrm{repByte}(1, b) = 256^b - 1\) and \(255 = 3 \cdot 85\) with \(\gcd(3^a, 85) = 1\), dividing by 3 yields \(3^a \mid \mathrm{repByte}(1, b)\). Multiplying by \(32 = 16 \cdot 2\) or \(48 = 16 \cdot 3\) gives \(16 \cdot 3^a \mid \mathrm{allSpaces}(b)\) and \(16 \cdot 3^a \mid \mathrm{allZeros}(b)\).
(3) Immediate from (2). \(\square\)

**Lemma 2 (General coprime `q`-stride reduction).** *For every integer \(q \ge 1\) and integers \(Q, z, k, \delta\) with \(q z = k Q + \delta\), setting \(g = \gcd(q, |k|)\) yields \(q' = q/g \ge 1\), \(k' = k/g\), and \(\delta' = \delta/g\) satisfying \(q' \le q\), \(|\delta'| \le |\delta|\), \(\gcd(q', |k'|) = 1\), and \(q' z = k' Q + \delta'\).*

*Proof.* Since \(g \mid q\) and \(g \mid k\), \(g\) divides \(q z - k Q = \delta\). Canceling \(g > 0\) preserves the identity, does not increase \(q\) or \(|\delta|\), and makes \(\gcd(q', |k'|) = 1\) (`reduce_general_q_stride`). \(\square\)

---

## 2. Complete exclusion of `L2S0A2B2 C:AL pre:A,pre:L`

**Theorem 1.** *At standard width \(D = 1\), no program in `L2S0A2B2 C:AL pre:A,pre:L` (all 1,056 labeled graphs, 480 `PRE` graphs) decides ordinary DIMACS SAT, at any speed.*

*Proof.* The 576 single-verdict (`1V`) graphs are excluded by Lemma V. Fix any of the 480 `PRE` graphs. Because the class has no `STORE`, by Theorem 2 of [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md) every recurrent site \(\iota\) other than \(y \gets y \pm r\) (\(r \ne y\)) with an un-overwritten prologue-computed stride \(z = r_0\) is already excluded on the mod-8 base or the two-party equality family. Moreover, by Lemma 1 of [excluding-six-two-load-five-slot-classes.md](excluding-six-two-load-five-slot-classes.md), both branches of `B2` are reachable from `C:AL`, so the prologue is branch-free and executes `pre:A` and `pre:L` unconditionally in one fixed order:

- **Ordering 1 (`pre:A` before `pre:L`):** `pre:A` computes \(u = \mathrm{op}(\alpha, \beta)\) from \(\{0, n, w\} \cup \Lambda\), and `pre:L` loads \(v = M_0[\mathrm{addr}]\). If \(z = u\) (or \(z \in \{0, n, w\}\)), Lemma 1 and Theorem 1 of [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md) exclude it at near-top power-of-two widths (Alice and Bob first exchange the single `pre:L` word in \(w\) bits). If \(z = v\), then on the mod-8 base \(v \in H \subseteq 8\mathbb Z\), so \(y \bmod 8\) stays constant at \(y_0 \bmod 8\) forever, missing \(7/8\) of all tail words.

- **Ordering 2 (`pre:L` before `pre:A`):** `pre:L` loads \(v = M_0[a_{\mathrm{pre}}]\) at a public address \(a_{\mathrm{pre}} \in \{0, n, w\} \cup \Lambda\), and `pre:A` computes \(z = \mathrm{op}(\alpha, \beta)\) with \(\alpha, \beta \in \{0, n, w, v\} \cup \Lambda\). On the strict `p cnf` word-aligned two-party equality family of [communication-bound-for-public-crossed-scans.md](communication-bound-for-public-crossed-scans.md) with word 0 set to `"p cnf 1" + "0"*(b-7)` (length \(b\)), words \(1, \ldots, K\) set to `"1" + "0"*(b-1) = \mathrm{allZeros}(b) + 1\) (declaring variable bound \(V > 10^{Kb+1}\)), and words \(K + 2, \ldots, 2w\) padded with `allSpaces(b)`, at any near-top length \(n = Q - m\) (\(w \mid n\), \(m \le c_P + w = O_P(w)\)) we have \(c_P + 2 < K < w - 10\) for all sufficiently large \(w\), so:
  \[
  v \in \{0,\; \mathrm{allZeros}(b) + C_0,\; \mathrm{allZeros}(b) + 1,\; \mathrm{allSpaces}(b)\}.
  \]
  Each element of \(\{0, n, w, v\} \cup \Lambda\) satisfies \(q_0 u = k_0 Q + \delta_0\) with \(q_0 \in \{1, 85, 255\}\) and \(|\delta_0| = O_P(w)\), and has constant repeated bytes above byte \(B_0 = 7 + \lceil\log_{256}\max(m, w, c_P)\rceil\). Choose the width family according to the fixed opcode of `pre:A`:
  - **Regime 1 (`pre:A` is not a shift/rotation with \(v\) as the shift count):** Take \(w = 16 \cdot 2^r\) (so \(w \mid Q\), hence \((-c) \bmod w = w - c\)). Every move/comparison, `+`, `-`, `*` (\(q \le 255^2\)), all 16 bitwise ops (\(q = 255\), since above byte \(B_0\) every output byte is constant \(c_{\mathrm{out}}\) and \(255\,\mathrm{repByte}(c_{\mathrm{out}}, b) = c_{\mathrm{out}} Q - c_{\mathrm{out}}\)), and every shift/rotation by \(\beta \in \{0, n, w\} \cup \Lambda\) (`qstride_shr` and its left-shift/rotation counterparts, with shift count \(s \in \{0, c, w - c\}\)) satisfies \(q z = k Q + \delta\) with \(q = O_P(1)\) and \(|\delta| = O_P(w^2)\).
  - **Regime 2 (`pre:A` is a shift/rotation with \(v\) as the shift count):** Take \(w = 16 \cdot 3^a\) with \(a \ge 31\) (and \(n = Q - m\) with \(w \mid n\), \(c_P < m \le c_P + w\)). If the ISA saturates shifts at \(w\), then every nonzero \(v \ge w\) saturates to \(0\) or \(Q - 1\) (\(q = 1, |\delta| \le 1\)). If the ISA reduces shift counts modulo \(w\), then by Lemma 1, \(v \bmod w \in \{0, 1, C_0\}\) is a fixed constant independent of \(a\), so `qstride_shr` and its left-shift/rotation counterparts give \(q z = k Q + \delta\) with \(q \le 255 \cdot 2^{C_0} = O_P(1)\) and \(|\delta| = O_P(w)\).

  In both regimes, Lemma 2 reduces \((q, k, \delta)\) to coprime \((q', k', \delta')\) with \(1 \le q' \le q = O_P(1)\), \(|\delta'| \le |\delta| = O_P(w^2)\), and \(\gcd(q', |k'|) = 1\). For all sufficiently large \(r\) or \(a\), \(L = O(Q/w)\) satisfies \(q'(L + |\delta'|) < Q\). Alice and Bob exchange \(v = M_0[a_{\mathrm{pre}}]\), \(H\), and \(M_0[b]\) for \(b \in B_0 \cup \Lambda\) in \(O_P(w)\) bits, and simulate \(R\) via `coprime_no_intermediate_hit` of [TwoLoadPreStoreExclusion.lean](../lean/TwoLoadPreStoreExclusion.lean): each lap incurs at most \(2|\delta'| = O_P(w^2)\) handoffs, giving \(O_P(w^3) = o(Q/w^2) = o(k)\) total communication — contradicting the equality rectangle bound. \(\square\)

---

## 3. Verification, map milestone (`995/10/14`), and standard tests

- **Lean 4 formalization:** [LastTwoLoadClassExclusion.lean](../lean/LastTwoLoadClassExclusion.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`pow3_dvd_256_pow_sub_one`, `pow3_dvd_repByte_one`, `w_dvd_allSpaces`, `w_dvd_allZeros`, `headerWord_mod_w`, `headerWord_mul_85`, `word0_mul_85`, `reduce_general_q_stride`, `qstride_shr`).
- **Executable audit:** [last_two_load_class_audit.py](../audits/last_two_load_class_audit.py) verifies exact LTE divisibility and word identities across \(a = 0..6\) (up to \(b = 1{,}458\) bytes / \(11{,}664\)-bit words), checks `1,275` `pre:L → pre:A` opcode/operand combinations across both Regime 1 (\(w = 256\)) and Regime 2 (\(w = 432\)) with 0 coprime \(q\)-stride violations, and verifies exact TSV counts (`1,056` labeled, `480` PRE).
- **Map milestone (`995/10/14`, 97.6% excluded):** **Zero two-load `REDUCES` classes** and **zero `post:*` `REDUCES` classes** remain anywhere in the 1,019-class six-instruction map. Only **10 single-load (`L1`) `REDUCES` classes** remain (existing fixtures in `audits/six_slot_control_classes.tsv` are kept untouched):
  - 2 one-site classes (`1,080` PRE): `L1S0A2B3 C:A C:AL |seq`, `L1S0A3B2 C:AL pre:A,pre:A`.
  - 8 five-slot-schedule classes (`2,664` 2V): `L1S0A3B2 C:AAL pre:A`, `L1S1A2B2 C:AAL pre:S`, `L1S1A2B2 C:AL pre:A,pre:S`, `L1S1A2B2 C:ALS pre:A`, `L1S1A2B2 C:ASL pre:A`, `L1S2A1B2 C:AL pre:S,pre:S`, `L1S2A1B2 C:ALS pre:S`, `L1S2A1B2 C:ASL pre:S`.
- **Standard tests:** Program-size exclusion at every speed at standard width \(D = 1\) (does not extend to \(D \ge 2\) where near-top lengths do not exist, and makes no claim on deterministic running time of unrestricted 3-SAT). Passes the same three standard checks as [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md).
