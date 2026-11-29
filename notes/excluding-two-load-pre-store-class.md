# Excluding the two-load pre-store class `L2S1A1B2 C:ALL pre:S` moves the six-instruction map to `988/17/14`

In [excluding-eleven-five-slot-schedule-classes.md](excluding-eleven-five-slot-schedule-classes.md), we identified an explicit two-load indirection gadget in `L2S1A1B2 C:ALL pre:S` — `M[0] ← 1; loop: t ← M[y]; r ← M[t]; y ← r - y` — that breaks mod-8 parity traps by bouncing off public zero memory `M[Q - y] = 0` to step through every single input cell `1, 2, 3, ...` of a mod-8 DIMACS base.

This note proves that **every** program in `L2S1A1B2 C:ALL pre:S` (all **480 labeled graphs**, **288 two-verdict graphs**) nevertheless fails to decide DIMACS SAT at every speed at standard width \(D = 1\) (\(w = 16\lceil\log_2(N+2)/16\rceil\)), advancing the six-instruction map conceptually from `987/18/14` to **`988/17/14`** (17 `REDUCES` classes remaining: 3 one-site classes and 14 five-slot-schedule classes).

Four exact mechanisms — all formalized in pure Lean 4 ([TwoLoadPreStoreExclusion.lean](../lean/TwoLoadPreStoreExclusion.lean), zero `sorry`, zero warnings) and audited ([two_load_pre_store_exclusion_audit.py](../audits/two_load_pre_store_exclusion_audit.py)) — close every possible register wiring and instruction ordering of the two `LOAD`s and single `ARITH` site in the simple cycle `C:ALL`:

1. **Permanent 2-cycle exit trap for two-load indirection (`a* = 0`, both load orderings):** On the near-top two-party equality family (\(n = Q - m\), \(L < Q/512\), \(|v^*|_Q = O_P(w)\)), every nonzero ASCII word lies strictly inside \([\frac{9}{256} Q, \frac{127}{256} Q) \subset [L + |v^*|_Q, Q - L - |v^*|_Q]\). For `t ← M[y]; r ← M[t]`, `y ← y ± r` freezes permanently on \([1, L)\), while `y ← r - y` steps `y ↦ Q - y ↦ (y + v*) % Q` across \([1, L)\) and, the instant it exits \([1, L)\) into \([L, Q)\) (or hits \(0\)), is trapped forever in a 2-cycle inside public zero memory \([L, Q)\) (or fixed at \(0\)) — incurring **at most 1 owner handoff across the entire execution**. The 1-turn-delayed ordering `r ← M[t]; t ← M[y]` reduces identically to a 2-turn monotone stride \(-v^*\) with at most 2 handoffs.
2. **Double-lookup mod-8 collapse (`a* ≠ 0`, both load orderings):** At near-top length \(n = Q - m\) on the mod-8 property-1 base, every nonzero base word lies in \([\frac{9}{256} Q, \frac{127}{256} Q)\) while \(a^* \in \{n, w\} \cup (\Lambda \setminus \{0\})\) satisfies \(|a^*|_Q = O_P(w)\), so \(a^* \notin H\). Consequently \(M[M[x]] \equiv 0 \pmod 8\) for every \(x\) unless \(x = a^* \land v^* = a^* \land a^* \not\equiv 0 \pmod 8\), collapsing both orderings at \(a^* \ne 0\) to at most 3 residue classes modulo 8.
3. **Generalized coprime \(q\)-block stride ownership for pointer-chasing 3-cycles (`r ← M[r]`, `a* = 0`):** Using the strict `p cnf` word-aligned two-party equality family of [communication-bound-for-public-crossed-scans.md](communication-bound-for-public-crossed-scans.md) (with \(2w\) words of space padding after the header), every positive literal \(1 \le c \le c_P\) reads the repeated interior header word \(h_{\mathrm{hdr}} = \mathrm{allZeros}(b) + 256^6\) satisfying \(85 h_{\mathrm{hdr}} = 16 Q + (85\cdot 256^6 - 16)\) with \(\gcd(85, 16) = 1\), and \(v^* = w\) reads the all-spaces word \(h_{\mathrm{spaces}}\) satisfying \(255 h_{\mathrm{spaces}} = 32 Q - 32\) with \(\gcd(255, 32) = 1\). Extending `QBlockStrideOwnership.lean` from \(q = 2^s\) to arbitrary coprime \((q, |k|)\) — including the mid-cycle \(\pm v^*\) shift — proves zero intermediate input hits and \(O_P(w^2) = o(k)\) total communication.
4. **Exact 6-cycle identity for period-3 reverse subtraction:** Iterating \(y \mapsto 0 - y\), \(y \mapsto v^* - y\), \(y \mapsto h - y\) twice returns identically to \(y \bmod Q\) (orbit size \(\le 6\)).

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed in the five-slot machine at standard width \(D = 1\).

---

## 1. Near-top word separation and periodic ASCII identities

Fix the standard width \(w = 16 j\) (with \(b = w/8 = 2j\) bytes per word), \(Q = 2^w = 256^b\), and near-top length \(n = Q - m\) where \(m\) is the least multiple of \(w\) strictly above \(c_P\) (the maximum absolute value of every literal of \(P\)), so \(w \mid n\), \(w(n) = w\), and \(|n|_Q = m = O_P(w)\). On any ASCII DIMACS file of length \(n\), every nonzero word \(h \in H \setminus \{0\}\) has top byte in \([\mathtt{0x09}, \mathtt{0x7e}]\), hence for all sufficiently large \(w\) (with input word count \(L = O(Q/w)\) and \(V := \max(m, w, c_P) = O_P(w)\)):
\[
L + V \;<\; \frac{9}{256}\,Q \;\le\; h \;<\; \frac{127}{256}\,Q \;<\; Q - L - V.
\]
In particular:
- \((H \setminus \{0\}) \cap (\{0, n, w\} \cup \Lambda) = \emptyset\);
- \(M_0[h] = 0\) for every \(h \in H \setminus \{0\}\);
- \((v^* - h) \bmod Q \in [L, Q)\) for every \(h \in H \setminus \{0\}\) and every \(v^* \in \{0, n, w\} \cup \Lambda\).

On the word-aligned two-party equality family of [communication-bound-for-public-crossed-scans.md](communication-bound-for-public-crossed-scans.md) (strict `p cnf` at byte 0, \(K = \lceil\log_2(k+3)\rceil = w - 2\log_2 w - O(1)\), with \(2w\) words of space padding immediately after the public header):
- For all sufficiently large \(w\), \(c_P + 2 < K < w - 10\).
- Every word at index \(1 \le c \le c_P\) lies inside the repeated variable-bound header region and equals \(h_{\mathrm{hdr}} := \mathrm{allZeros}(b) + 256^6\) (all bytes `'0' = 0x30` except `'1' = 0x31` at byte offset 6).
- Word \(w\) lies in the post-header whitespace padding and equals \(h_{\mathrm{spaces}} := \mathrm{allSpaces}(b)\) (all bytes `' ' = 0x20`).

**Lemma 1 (Exact coprime identities for repeated-byte words).** *For every \(b \ge 7\):*
1. \(255 \cdot h_{\mathrm{spaces}} + 32 = 32 \cdot 256^b\), with \(\gcd(255, 32) = 1\).
2. \(85 \cdot h_{\mathrm{hdr}} + 16 = 16 \cdot 256^b + 85 \cdot 256^6\), with \(\gcd(85, 16) = 1\).

*Proof.* By induction on \(b\), \(255 \cdot \mathrm{repByte}(c, b) + c = c \cdot 256^b\) (`repByte_mul_255`). Setting \(c = 32\) gives (1); setting \(c = 48\), dividing by 3, and adding \(85 \cdot 256^6\) gives (2). \(\square\)

---

## 2. Generalized coprime \(q\)-block ownership and two-load lemmas

**Theorem 1 (Shifted coprime \(q\)-block no-intermediate-hit).** *Let \(q \ge 1\), \(Q > 0\), \(V \ge 0\), and suppose \(q z = k Q + \delta\) with \(\gcd(q, |k|) = 1\) and \(q(L + V + |\delta|) < Q\). Then for every \(x \in [0, L)\), every \(s \in [-V, V]\), and every \(1 \le r < q\),*
\[
(x + r z) \bmod Q \ge L \qquad\text{and}\qquad (x + r z + s) \bmod Q \ge L.
\]

*Proof.* First apply the coprime no-intermediate-hit argument (`coprime_no_intermediate_hit`) with enlarged interval \(L' = L + V\): if \(y := (x + r z) \bmod Q < L'\), writing \(x + r z = m Q + y\) yields \((r k - q m) Q = q(y - x) - r \delta\), whose absolute value is strictly below \(q(L' + |\delta|) < Q\), forcing \(r k = q m\); since \(\gcd(q, |k|) = 1\), Euclid's lemma gives \(q \mid r\), contradicting \(1 \le r < q\). Hence \((x + r z) \bmod Q \ge L + V \ge L\). For the shifted point: if \(s \ge 0\), apply the same lemma to \(x' = x + s \in [0, L + V)\); if \(s < 0\), subtracting \(|s| \le V\) from \((x + r z) \bmod Q \in [L + V, Q)\) stays in \([L, Q)\). \(\square\)

**Lemma 2 (Two-load indirection at \(a^* = 0\), both orderings).** *Suppose \(M[0] = v\), \(M[a] \in [L + V, Q - L - V]\) for \(a \in [1, L)\), \(M[a] = 0\) for \(a \in [L, Q)\), and \(2 L \le Q\).*
1. *(Ordering 1: `t ← M[y]; r ← M[t]; ι`)*
   - For \(y \gets y \pm r\): every \(y \in [1, L)\) is a fixed point (`two_load_add_freezes`).
   - For \(y \gets r - y\): every \(y \in [1, L)\) maps to \(Q - y \in [L, Q)\) on turn 1 and \((y + v) \bmod Q\) on turn 2 (`two_load_revSub_step2`). Once \(y \in [L, Q)\) has \(y' := (v - y) \bmod Q \in [L, Q)\), the execution bounces forever in the 2-cycle \(\{y, y'\} \subset [L, Q)\) (`two_load_revSub_exit_trap`). If it hits \(0\), it either freezes at \(0\) (if \(v = 0\) or \(v \ge L\)) or enters the permanent 2-cycle \(\{M[v], (v - M[v]) \bmod Q\} \subset [L, Q)\) (if \(1 \le v < L\)). Hence the entire run makes at most one monotone pass through \([1, L)\) and at most **1 owner handoff** between Alice \([0, L_A)\) and Bob \([L_A, L)\).
2. *(Ordering 2: `r ← M[t]; t ← M[y]; ι`)*
   - For \(y \gets y \pm r\): every state \((y, t)\) with \(y \in [1, L), t \ge L\) freezes \(y\) forever (`delayed_two_load_add_freezes`); entering \([1, L)\) from \([L, Q)\) moves at most once by \(\pm v\) before freezing.
   - For \(y \gets r - y\): every state \((y, 0)\) with \(y \in [1, L)\) and \((v - y) \bmod Q \in [L, Q)\) maps in 2 turns to \(((y - v) \bmod Q, 0)\) (`delayed_two_load_revSub_step2`). Once it exits \([1, L)\) into \([L, Q)\), hits \(0\), or enters the boundary strip \([1, |v|_Q)\), it is trapped in a short cycle of length \(\le 6\) that never crosses \(L_A\) (at most **2 owner handoffs** across the entire run).

**Lemma 3 (Double-lookup mod-8 collapse at \(a^* \ne 0\)).** *Suppose every word of \(M_0\) satisfies \(M_0[u] \equiv 0 \pmod 8\) and \(M_0[u] \ne a^*\), and \(M\) agrees with \(M_0\) except \(M[a^*] = v^*\). Then \(M[M[x]] \equiv 0 \pmod 8\) for every \(x\) unless \(x = a^* \land v^* = a^* \land a^* \not\equiv 0 \pmod 8\).*

*Proof.* If \(x \ne a^*\), then \(M[x] = M_0[x] \ne a^*\), so \(M[M[x]] = M_0[M_0[x]] \equiv 0 \pmod 8\). If \(x = a^*\) and \(v^* \ne a^*\), then \(M[M[x]] = M[v^*] = M_0[v^*] \equiv 0 \pmod 8\). Only \(x = v^* = a^* \not\equiv 0 \pmod 8\) can give a nonzero residue mod 8 (`double_lookup_mod8_collapse`). \(\square\)

---

## 3. Complete exclusion of `L2S1A1B2 C:ALL pre:S`

**Theorem 2.** *At the standard width \(D = 1\), no program in `L2S1A1B2 C:ALL pre:S` (all 480 labeled graphs, 288 two-verdict graphs) decides DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) graphs (192 of 480) are excluded by Lemma V. Take any `2V` graph of `L2S1A1B2 C:ALL pre:S`. The single `STORE` (`pre:S`) runs at most once before any `LOAD` or `ARITH`, writing \(M[a^*] \gets v^*\) with \(a^*, v^* \in \{0, n, w\} \cup \Lambda\). At entry to the simple cycle `C:ALL`, every register holds a value in \(\{0, n, w\} \subseteq 8\mathbb Z\). Because `C:ALL` is a simple cycle containing two `LOAD`s and one numerical site \(\iota\) (destination \(y\)), after at most two entry loads each turn executes `L_first`, `L_second`, and \(\iota\) in fixed cyclic order.

Every operation for \(\iota\) other than \(y \gets y \pm r\) or \(y \gets r - y\) (\(r \ne y\)) is excluded identically to Theorem 1 of [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md): memory is static after `pre:S` with image \(H \cup \{v^*\}\) (at most one odd word \(v^*\) on the mod-8 base), so non-\(y\) sites, bitwise/shift/rotation/\(c-y\), multiplication (`mul_misses_two_odd_classes`), \(y \pm y\), and fixed-literal cursor \(y \pm c\) (on the equality family) all fail.

Now assume \(\iota\) is \(y \gets y \pm r\) or \(y \gets r - y\) (\(r \ne y\)), with `L_first: d_1 ← M[p_1]` and `L_second: d_2 ← M[p_2]`:

- **Subcase A (`d_1 = y` or `d_2 = y`):** Because `C:ALL` is a simple cycle, \(y\) is overwritten from \(H \cup \{v^*\}\) on every turn, and \(r\) always lies in \(\{0, n, w\} \cup H \cup \{v^*\}\). Hence every register stays in a set of size \(O_P(1)\), reading at most \(O_P(1)\) addresses.
- **Subcase B (`d_1, d_2 ∉ {y, r}`):** \(r\) is never written after entry, so \(r \in \{0, n, w\} \subseteq 8\mathbb Z\) forever. On the mod-8 base, \(y \bmod 8\) stays in at most 2 residue classes while other registers read \(O_P(1)\) addresses.
- **Subcase C (`d_1, d_2 ≠ y` and at least one equals `r`):** Let `L_last: r ← M[p_last]` be the last `LOAD` in `(L_first, L_second)` writing \(r\), and `L_other: d_other ← M[p_other]` the other `LOAD`.
  - **C1 (`p_last` is a literal or register `u ∉ {y, r, d_other}`):** \(r = M[p_{\mathrm{last}}]\) is constant. If \(p_{\mathrm{last}} \ne a^*\), \(r \equiv 0 \pmod 8\) on the mod-8 base (at most 2 residue classes). If \(p_{\mathrm{last}} = a^*\), \(r = v^*\) with \(|v^*|_Q = O_P(w)\) on the near-top equality family, giving a 2-cycle for \(r - y\) or a \(q = 1\) fixed stride \(\pm v^*\) with \(O_P(w^2) = o(k)\) communication.
  - **C2 (`p_last = y`):** \(r = M[y]\) on every turn regardless of `L_other`; `preS_trap_invariant` traps \(y \bmod 8\) in at most 5 of 8 residue classes on the mod-8 base while `L_other` reads either \(y\) or \(O_P(1)\) addresses.
  - **C3 (`p_last = d_other`, including `d_other = r` when `L_other` precedes `L_last`):**
    - If `p_other ≠ y`, neither `LOAD` uses \(y\), so all loaded addresses lie in \(O_P(1)\) static closure values.
    - If `p_other = y` and \(a^* \ne 0\): on the near-top mod-8 base, \(a^* \notin H\), so Lemma 3 applies. If \(v^* \ne a^*\), then for every turn after turn 0, \(r \equiv 0 \pmod 8\), keeping \(y \bmod 8 \in \{0, v^*, -v^*\}\) (\(\le 3\) classes). If \(v^* = a^*\), either \(a^* \equiv 0 \pmod 8\) (every cell is \(\equiv 0 \pmod 8\)) or \(a^* \not\equiv 0 \pmod 8\) (since \(y_0, t_0 \in 8\mathbb Z\), by induction \(y_k \equiv 0 \pmod 8 \ne a^*\) and \(t_k \ne a^*\) forever, giving 1 residue class).
    - If `p_other = y` and \(a^* = 0\): Lemma 2 applies on the near-top equality family for both orderings (`L_other` before `L_last` and `L_last` before `L_other`), yielding \(O_P(w) = o(k)\) communication.
  - **C4 (`p_last = r`, with either `d_other ≠ r` or `L_other` also `r ← M[r]`):** Then \(r\) evolves autonomously by \(r \mapsto M[r]\) (once or twice per turn) from \(r_0 \in \{0, n, w\}\).
    - If \(a^* \ne 0\): on the near-top mod-8 base (\(a^* \notin H\)), \(r\) can hit \(a^*\) only at \(r_0 = a^*\). If \(v^* \ne a^*\), then \(r_k \equiv 0 \pmod 8\) for all \(k \ge 2\) (\(\le 4\) residue classes for \(y \bmod 8\)). If \(r_0 = v^* = a^*\), then \(r = a^*\) is constant with \(|a^*|_Q = O_P(w)\), excluded on the near-top equality family as in C1.
    - If \(a^* = 0\): on the strict near-top equality family with \(2w\) post-header space words, the orbit of \(r \mapsto M[r]\) (or \(M[M[r]]\)) enters either the fixed point \(0\), the 2-cycle \((0, v^*)\) (if \(v^* \ge L\), giving constant \(0/v^*\) or \(q = 1\) stride \(\pm v^*\)), or a 3-cycle \((0, v^*, h)\) with \(h \in \{h_{\mathrm{hdr}}, h_{\mathrm{spaces}}\}\). For \(y \gets r - y\), `revSub_period3_six_cycle` forces orbit length \(\le 6\). For \(y \gets y \pm r\), every 3 turns advances \(y\) by \(\pm z = \pm(v^* + h)\), where Lemma 1 gives \(q z = k Q + \delta\) with \((q, |k|) \in \{(85, 16), (255, 32)\}\), \(\gcd(q, |k|) = 1\), and \(|\delta| = O_P(w)\). For all sufficiently large \(w\), \(q(L + |v^*|_Q + |\delta|) < Q\), so Theorem 1 forbids all intermediate input hits (including the mid-cycle \(\pm v^*\) shift) across every phase of the 3-cycle, bounding handoffs by \(O_P(w)\) per lap and total communication by \(O_P(w^2) = o(k)\).

In every case the program fails at all sufficiently large lengths. \(\square\)

---

## 4. Verification and standard tests

- **Lean 4 formalization:** [TwoLoadPreStoreExclusion.lean](../lean/TwoLoadPreStoreExclusion.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings (`repByte_mul_255`, `allSpaces_mul_255`, `headerWord_mul_85`, `dvd_of_gcd_one_mul`, `coprime_no_intermediate_hit`, `coprime_no_intermediate_hit_shifted`, `two_load_add_freezes`, `two_load_revSub_step2`, `two_load_revSub_exit_trap`, `delayed_two_load_add_freezes`, `delayed_two_load_revSub_step2`, `double_lookup_mod8_collapse`, and `revSub_period3_six_cycle`).
- **Executable audit:** [two_load_pre_store_exclusion_audit.py](../audits/two_load_pre_store_exclusion_audit.py) verifies both word identities across 58 widths (\(b = 7..64\)), simulates both two-load `revSub` orderings across 10 \(v\)-values at \(Q = 2^{16}\) (0 violations, max handoffs \(= 1\) for both orderings), verifies 200 random period-3 `revSub` 6-cycles and 10 shifted coprime strides at \(Q = 2^{64}\) (0 intermediate hits), and checks the exact TSV counts (`480` labeled, `288` two-verdict).
- **Map status:** Conceptually **`988/17/14`** (`15,744` REDUCES labeled graphs remaining: `1,560` one-site PRE graphs across 3 classes and `6,312` two-verdict five-slot-schedule graphs across 14 classes, of which 6 are the remaining two-load classes `C:AAL / C:ALS / C:ASL` with off-cycle `pre:L` or `post:L`). Existing fixtures in `audits/six_slot_control_classes.tsv` remain untouched.
- **Standard tests:** Program-size exclusion at every speed at standard width \(D = 1\) (does not extend to \(D \ge 2\) where near-top lengths do not exist, and makes no claim on deterministic running time of unrestricted 3-SAT). Passes the same three standard checks as [q-block-stride-ownership-and-excluding-six-pre-arith-classes.md](q-block-stride-ownership-and-excluding-six-pre-arith-classes.md).
