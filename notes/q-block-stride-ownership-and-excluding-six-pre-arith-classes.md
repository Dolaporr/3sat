# Exact \(q\)-block stride ownership excludes six more one-site six-instruction classes

In [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md), the mod-8 property-1 base excluded `L1S1A1B3 G{LA} pre:S` completely and reduced all 9 remaining `S0` one-site classes of the six-instruction map (19,008 PRE graphs) to a single remaining recurrent instruction: a read-only length-dependent stride \(y \gets y \pm z \pmod Q\), where \(z = r_0\) is computed in the prologue and stays unchanged in \(r \ne y\) inside the LOAD-bearing recurrent part \(R\). Meanwhile, [length-dependent-markers-and-the-prologue-branch-classes.md](length-dependent-markers-and-the-prologue-branch-classes.md) (Section 5) left the \(q = 2^s\) stride forms (logical right shifts and right rotations) open even as a sketch for read-only/unshifted scans.

This note proves an exact, Lean-verified **\(q\)-block ownership bound** for arbitrary read-only strides \(y \gets y + z \pmod Q\) satisfying \(q \cdot z \equiv \delta \pmod Q\) (\(q = 2^s\), \(|\delta| = O_P(w^2)\)) at the standard width \(D = 1\) (\(w = 16\lceil\log_2(N+2)/16\rceil\)) and near-top lengths \(n = Q - m\) (\(w = 16 j\) with \(j\) a power of two):

1. **Exact \(2|\delta'|\) handoff bound per lap (both \(q = 1\) and \(q = 2^s\), even or odd \(z\)).** Passing to the minimal divisor \(q' = 2^{s'} \mid q\) with \(q' z = k' Q + \delta'\) (\(s' = 0\) or \(k'\) odd), whenever \(q'(L + |\delta'|) < Q\) every intermediate step \(1 \le r < q'\) from any input cell \(x \in [0, L)\) lands strictly in public zero memory \([L, Q)\), and step \(q'\) lands at \(x + \delta'\). Keeping ownership unchanged while traversing public zero memory forces **at most \(2|\delta'| = O_P(w^2)\) owner handoffs per complete lap**, yielding an \(O_P(w^3)\)-bit communication protocol against the \(k = \Theta(2^w / w^2)\)-bit word-aligned two-party equality family.
2. **Complete exclusion of all six single-`pre:A` one-site classes** at every speed (at the standard width \(D = 1\) of the six-instruction map):
   - `L1S0A2B3 C:- C:AL |seq pre:A` (432 labeled, 144 PRE)
   - `L1S0A2B3 C:AL pre:A` (10,656 labeled, 5,760 PRE)
   - `L1S0A2B3 G{LA} pre:A` (13,680 labeled, 9,648 PRE)
   - `L1S0A3B2 C:AL post:A,pre:A` (1,080 labeled, 792 PRE)
   - `L2S0A2B2 C:AL post:L,pre:A` (720 labeled, 528 PRE)
   - `L2S0A2B2 C:ALL pre:A` (960 labeled, 576 PRE)

   Together these remove **27,528 labeled graphs** (**17,448** of the remaining 19,008 one-site PRE graphs), advancing the six-instruction map from `970/35/14` to **`976/29/14`** (leaving only 3 one-site classes — `C:A C:AL |seq`, `C:AL pre:A,pre:A`, `C:AL pre:A,pre:L` — totaling just 1,560 PRE graphs out of the original 23,832, alongside the 26 five-slot-schedule classes).

No time lower bound for unrestricted 3-SAT is claimed; this is a program-size exclusion at every speed in the five-slot machine (\(D = 1\)).

---

## 1. Near-top arithmetic lemma for all one-instruction prologue forms (even and odd)

Fix the standard width \(w = 16 j\) with \(j\) a power of two, \(Q = 2^w\), and a near-top length \(n = Q - m\) where \(m\) is the least multiple of \(w\) strictly above \(c_P\) (the maximum absolute value of every literal in the program \(P\)), so \(w \mid n\), \(Q/2 < n + 2 < Q\), \(w(n) = w\), and \(m = O_P(w)\). Let \(s_P\) be the maximum absolute value of any shift/rotation literal of \(P\).

**Lemma 1 (One-instruction prologue strides, even or odd).** *For every numerical instruction \(z = \mathrm{op}(\alpha, \beta) \bmod Q\) of the five-slot machine with \(\alpha, \beta \in \{0, n, w\} \cup \Lambda\), there exist \(s \le s_P\) (with \(q = 2^s\)) and integers \(k, \delta\) such that*
\[
q \cdot z = k \cdot Q + \delta \qquad\text{and}\qquad |\delta| \le 2^{s+2} \max(m, w, c_P)^2 = O_P(w^2).
\]

*Proof.* Every case of the arithmetic lemma in [length-dependent-markers-and-the-prologue-branch-classes.md](length-dependent-markers-and-the-prologue-branch-classes.md) (Section 2) gives \(q \in \{1, 2^s\}\) and \(|\delta| = O_P(w)\) for both even and odd outputs — sums, differences, all 16 bitwise ops (since above bit \(\lfloor\log_2\max(m,w,c_P)\rfloor+2\) every bit of \(n\) is 1 and every bit of \(w\)/literals is constant), shifts and rotations by positive or negative literal counts (since \(j\) is a power of two, \(w \mid Q\), so \(-c \equiv w - c \pmod w\)), shifts/rotations by \(0, n, w \equiv 0 \pmod w\), moves, and comparisons. The only case omitted by the odd-only statement there is an **even product** among \(\{0, n, w\} \cup \Lambda\); since \(n \equiv -m \pmod Q\), every pairwise product of \(\{0, -m, w, c\}\) has circular norm at most \(\max(m, w, c_P)^2 = O_P(w^2)\), giving \(q = 1\) and \(|\delta| \le \max(m, w, c_P)^2\). \(\square\)

---

## 2. The \(q\)-block ownership theorem

**Lemma 2 (Minimal power-of-two reduction).** *If \(2 \mid Q\) and \(2^s z = k Q + \delta\), then there exist \(s' \le s\) and integers \(k', \delta'\) such that \(2^{s'} z = k' Q + \delta'\), \(|\delta'| \le |\delta|\), and either \(s' = 0\) or \(k'\) is odd.*

*Proof.* By induction on \(s\). If \(s = 0\) or \(k\) is odd we are done. Otherwise \(s = m + 1\) and \(k = 2 k_1\) is even; since \(2 \mid 2^{m+1} z\) and \(2 \mid k Q\), we have \(2 \mid \delta\), so dividing by 2 yields \(2^m z = k_1 Q + (\delta/2)\) with \(|\delta/2| \le |\delta|\), and the induction hypothesis applies. \(\square\)

Now let \(I = [0, L)\) be the active input word interval (\(L = n/w < Q/w\)), partitioned into Alice's prefix \(I_A = [0, L_A)\) and Bob's suffix \(I_B = [L_A, L)\), while every cell in \([L, Q)\) holds the public zero word.

**Theorem 1 (Exact \(2|\delta'|\) handoff bound per lap).** *Let \(q' = 2^{s'}\), \(q' z = k' Q + \delta'\) with \(s' = 0\) or \(k'\) odd, and assume \(q'(L + |\delta'|) < Q\). Then:*
1. *(No intermediate input hit):* *For every \(x \in [0, L)\) and every \(1 \le r < q'\), \((x + r z) \bmod Q \ge L\).*
2. *(Interior returns):* *For every \(x \in I_A\) with \(0 \le x + \delta' < L_A\), all \(q' - 1\) intermediate translates \(x + r z \bmod Q\) (\(1 \le r < q'\)) lie in public zero memory \([L, Q)\) and \((x + q' z) \bmod Q = x + \delta' \in I_A\). Symmetrically, for every \(x \in I_B\) with \(L_A \le x + \delta' < L\), all \(q' - 1\) intermediate translates lie in \([L, Q)\) and \((x + q' z) \bmod Q = x + \delta' \in I_B\).*
3. *(Lap handoff count):* *If Alice simulates \(I_A\), Bob simulates \(I_B\), and whichever party currently holds the baton continues simulating across public zero memory \([L, Q)\) without communication, then along any duplicate-free lap (complete or partial) of \(y \mapsto y + z \pmod Q\), at most \(|\delta'|\) points of \(I_A\) can precede a handoff to Bob and at most \(|\delta'|\) points of \(I_B\) can precede a handoff to Alice. Hence the total number of handoffs per lap is at most \(2|\delta'|\).*

*Proof.*
1. Suppose for contradiction that \(y := (x + r z) \bmod Q < L\) for some \(x \in [0, L)\) and \(1 \le r < q'\) (so \(s' \ge 1\) and \(k'\) is odd). Write \(x + r z = m Q + y\) with \(m \in \mathbb Z\). Multiplying \(r z - m Q = y - x\) by \(q'\) and substituting \(q' z = k' Q + \delta'\) gives
   \[
   (r k' - q' m) Q = q'(y - x) - r \delta'.
   \]
   Since \(|y - x| < L\) and \(1 \le r < q'\),
   \[
   |(r k' - q' m) Q| < q' L + q' |\delta'| = q'(L + |\delta'|) < Q.
   \]
   Hence \(r k' - q' m = 0\), so \(q' = 2^{s'}\) divides \(r k'\). Because \(k'\) is odd, \(q' \mid r\), contradicting \(1 \le r < q'\).
2. Immediately from (1) and \(x + q' z = (x + \delta') + k' Q \equiv x + \delta' \pmod Q\), since \(0 \le x + \delta' < Q\).
3. By (2), an interior point \(x \in I_A\) with \(x + \delta' \in I_A\) has its very next input-interval visit back inside \(I_A\) (at \(x + \delta'\)), so it can never be the last input visit before entering \(I_B\). Only the at-most-\(|\delta'|\) boundary points of \(I_A\) where \(x + \delta' \notin I_A\) (and symmetrically the at-most-\(|\delta'|\) boundary points of \(I_B\) where \(x + \delta' \notin I_B\)) can precede a handoff. Since no residue in \(\mathbb Z / Q \mathbb Z\) repeats in a single lap, at most \(2|\delta'|\) handoffs occur per lap. \(\square\)

---

## 3. Excluding all six single-`pre:A` one-site classes

**Theorem 2.** *At the standard width \(w = 16\lceil\log_2(N+2)/16\rceil\) (\(D = 1\)), no program in any of the six classes*
- `L1S0A2B3 C:- C:AL |seq pre:A`
- `L1S0A2B3 C:AL pre:A`
- `L1S0A2B3 G{LA} pre:A`
- `L1S0A3B2 C:AL post:A,pre:A`
- `L2S0A2B2 C:AL post:L,pre:A`
- `L2S0A2B2 C:ALL pre:A`

*decides DIMACS SAT, at any speed.*

*Proof.* Single-verdict (`1V`) graphs are already excluded by Lemma V of [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md). Take any `PRE` graph of these six classes. None of these six classes contains a `STORE` or a `pre:L`. Hence before entering \(R\), no cell is read and no cell is modified; every prologue branch depends solely on public \((N, w)\), and at every sufficiently large length the prologue either halts with a constant verdict (wrong immediately) or enters \(R\) with public entry registers \(Z_{\mathrm{entry}}\).

By Theorem 2 of [mod-eight-one-site-trap-and-excluding-pre-store.md](mod-eight-one-site-trap-and-excluding-pre-store.md), every recurrent site \(\iota\) (destination \(y\)) other than \(y \gets y \pm r\) (\(r \ne y\)) is already excluded at every sufficiently large length of the mod-8 property-1 base or the two-party equality family, regardless of \(Z_{\mathrm{entry}}\). (Note that in `C:AL post:A,pre:A` and `C:AL post:L,pre:A`, the `post` instruction runs only after exiting \(R\), handled by Lemma E.)

Now assume \(\iota\) is \(y \gets y \pm r\) (\(r \ne y\)). Consider whether any `LOAD` inside \(R\) has destination \(r\):

- **Case 1: Some `LOAD` inside \(R\) has destination \(r\).**
  - In the five classes with a single `LOAD` in \(R\) (`L1S0A2B3`, `L1S0A3B2`, `L2S0A2B2 C:AL post:L,pre:A`), the very first `LOAD` executed inside \(R\) on the mod-8 property-1 base overwrites \(r\) with a multiple of 8 (since memory is static and every word is \(\equiv 0 \pmod 8\)). From that moment onward \(r \equiv 0 \pmod 8\) forever, so every `LOAD` inside \(R\) occurs at the single residue class \(y_1 \bmod 8\) of that first load (missing \(7/8\) of all tail words; at most one `post:L` outside \(R\) adds at most one cell).
  - In `L2S0A2B2 C:ALL pre:A`, \(R = \text{`C:ALL`}\) is a **simple cycle**, so both `LOAD`s and \(\iota\) execute once per turn. On the very first turn on the mod-8 base, the `LOAD` targeting \(r\) overwrites \(r\) with a multiple of 8, freezing \(r \equiv 0 \pmod 8\) forever from turn 1 onward; thereafter \(y \bmod 8\) takes at most 3 residue classes \(\{0, y_0, y_1\} \pmod 8\) (after at most 2 loads on turn 0), missing at least \(5/8\) of all tail words.

- **Case 2: No `LOAD` inside \(R\) has destination \(r\).**
  Then \(r\) is **statically unwritten inside \(R\) on every input whatsoever**, so \(r\) holds a fixed public value \(z\) throughout \(R\) (either \(z = \mathrm{op}(\alpha,\beta)\) if `pre:A` ran, or \(z \in \{0, n, w\}\) if a prologue branch bypassed `pre:A`). Fix a sufficiently large power-of-two \(j\) and the near-top length \(n = Q - m\) (\(w = 16j\), \(Q = 2^w\), \(w \mid n\)). The word-aligned two-party equality family of [read-only-ram-with-one-arithmetic-site.md](read-only-ram-with-one-arithmetic-site.md) exists at byte-aligned length \(n\) with \(k = \Theta(n/\log^2 n) = \Theta(Q/w^2)\) private bits and \(|H| = O(1)\).

  By Lemma 1 and Lemma 2 (replacing \(z\) by \(-z\) if \(\iota\) is \(y \gets y - r\)), there exist \(q' = 2^{s'} \le 2^{s_P}\) and \(|\delta'| = O_P(w^2)\) with \(q' z = k' Q + \delta'\) and \(s' = 0 \lor k'\) odd. For all sufficiently large \(j\), \(L = n/w < Q/w\) satisfies \(q'(L + |\delta'|) < Q\). Alice and Bob exchange \(H\), compute the public entry state \(Z_{\mathrm{entry}}\), set \(B_0 := H \cup Z_{\mathrm{entry}}\), and exchange \(M[b]\) for all \(b \in B_0 \cup \Lambda\) in \(O_P(w)\) bits. Inside \(R\), every register other than \(y\) stays in \(B_0\), so any `LOAD` through a register \(\ne y\) or a literal is simulated locally at zero cost. Every `LOAD` resetting \(y\) leaves all registers in \(B_0\), so a halting run makes at most \(s |B_0|^r\) resets and at most \(s |B_0|^{r-1}\) laps per segment (same no-repetition bound on static memory as [read-only-ram-with-one-arithmetic-site.md](read-only-ram-with-one-arithmetic-site.md)). By Theorem 1, each lap incurs at most \(2|\delta'| = O_P(w^2)\) owner handoffs, each costing \(O(r w)\) bits, and any `post:L` after exiting \(R\) costs at most \(w\) bits. The total communication is \(O_P(w^3) = o(Q / w^2) = o(k)\), contradicting the equality rectangle bound. \(\square\)

---

## 4. Verification, remaining 3 one-site classes, and standard tests

- **Lean 4 formalization:** [QBlockStrideOwnership.lean](../lean/QBlockStrideOwnership.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, proving `reduce_q_stride`, `pow2_dvd_of_mul_odd`, `no_intermediate_hit`, `step_q_exact`, `alice_interior_returns`, and `bob_interior_returns`.
- **Executable audit:** [q_block_stride_ownership_audit.py](../audits/q_block_stride_ownership_audit.py) checks all 16,260 one-instruction prologue forms (both even and odd) at power-of-two \(j \in \{8, 16, 32\}\) with 0 violations (`max |delta|/w^2 = 2.0`), and simulates 120 full additive orbits at \(Q = 2^{16}, 2^{18}\) across \(q \in \{1,2,4,8,16,32\}\) with 0 intermediate hits and 0 handoff violations (`max handoffs/(2|delta'|) = 1.0`, showing exact tightness).
- **What remains in the one-site slice (3 of 22 classes, 1,560 PRE graphs):**
  1. `L1S0A2B3 C:A C:AL |seq` (720 PRE): `z` is an iterated prologue loop `C:A`, not one instruction.
  2. `L1S0A3B2 C:AL pre:A,pre:A` (360 PRE): `z` is composed from two prologue numerical instructions (e.g., `(n >> s) * c` or nested shifts/products; note that any 2-instruction composition over `{0, n, w, literals}` at near-top lengths still satisfies a \(q = 2^s\) congruence except possibly shift-by-computed-amount!).
  3. `L2S0A2B2 C:AL pre:A,pre:L` (480 PRE): `z` can depend on a private word loaded by `pre:L` (whose ASCII value is not near a multiple of \(Q/2^s\)).
- **Standard tests & scope:** Program-size exclusion at every speed for the five-slot machine at standard width \(D = 1\) (does not extend to \(D \ge 2\) where near-top lengths do not exist, and makes no claim about deterministic running time of unrestricted 3-SAT). Passes the same three standard checks as [one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md](one-verdict-loops-exit-code-and-load-loops-without-arithmetic.md). Existing fixtures in `audits/six_slot_control_classes.tsv` are kept untouched for backward compatibility of older audit scripts; conceptually the map stands at **`976/29/14`** (`27,504` REDUCES labeled graphs remaining).
