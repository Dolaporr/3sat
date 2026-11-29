# Sharp bit-length barrier for local 3-SAT compilers and guess compression

The [one-guess compiler barrier](short-branch-verification-and-the-one-guess-compiler-barrier.md) proves that at polynomial source clocks \(t = g^2\) or \(t = g^3\), any decision-preserving local compiler from native nondeterministic RAM instances (with at most \(g\) upfront binary guesses) to proper ASCII DIMACS 3-SAT must, on arbitrarily large instances of **each verdict separately**, satisfy the disjunction
\[
M > t/(\log_2(2+t))^B \quad\text{or}\quad v \ge (1 - o(1))\frac{g}{\log_2(4/3)},
\]
where \(M\) is the encoded bit-length and \(v\) is the number of occurring variables.

This note sharpens that obstruction in two ways and records its non-local consequences:

1. **Exact ASCII decimal spelling bound (no disjunction, quasilinear clock).** Every proper ASCII DIMACS file with \(v \ge 1\) occurring variables has encoded bit-length
   \[
   M \ge 8 \sum_{j=1}^{v}\bigl(1 + \operatorname{decDigits}(j)\bigr) \ge 8 v \lfloor \log_{10} v \rfloor.
   \]
   Combining this zero-error bound with the Moser–Scheder upfront guess budget \(h(v, s) \le (\log_2(4/3) + o(1))v\) lets the downward induction run at the **quasilinear clock** \(t(g) = g \cdot \lceil \log_2(g+4)\rceil^A\) with a **single length cutoff** and no disjunction in the conclusion: for every constant
   \[
   c_0 < c^* := \frac{8}{\log_2 10 \cdot \log_2(4/3)} \approx 5.802464
   \]
   (for instance \(c_0 = 5.8\)), every decision-preserving local compiler must emit
   \[
   M > c_0 \cdot g \log_2 g
   \]
   on arbitrarily large accepting instances and separately on arbitrarily large rejecting instances.
2. **Non-local guess compression, ETH, and SETH.** Dropping the locality requirement entirely, any uniform \(O(t \operatorname{polylog} t)\)-time reduction from \(\operatorname{NTIMEGUESS}_{\mathrm{RAM}}[t, g]\) to proper ASCII DIMACS 3-SAT of bit-length \(M \le c_0 \cdot g \log_2 g\) (\(c_0 < c^*\)) compresses \(g\) binary guesses to \((c_0/c^* + o(1))g\) binary guesses in \(O(t \operatorname{polylog} t)\) time; an \(o(t \log t)\)-bit reduction for binary-branching \(\operatorname{NTIME}_{\mathrm{RAM}}[t]\) collapses \(\operatorname{NTIME}_{\mathrm{RAM}}[t] \subseteq \operatorname{NTIMEGUESS}_{\mathrm{RAM}}[O(t \operatorname{polylog} t), o(t)] \subseteq \operatorname{DTIME}_{\mathrm{RAM}}[2^{o(t)}]\); and any \(2^{o(n)}\)-time reduction from \(k\)-SAT on \(n\) variables to proper ASCII DIMACS 3-SAT of bit-length \(\le c_0 \cdot n \log_2 n\) (\(c_0 < c^*\)) refutes SETH via deterministic Moser–Scheder search.

---

## 1. Zero-error ASCII decimal variable-spelling lower bound

Let \(\operatorname{decDigits}(n)\) be the number of base-10 digits of a positive integer \(n \ge 1\) (\(\operatorname{decDigits}(n) = 1 + \lfloor \log_{10} n \rfloor\)), and define
\[
\operatorname{tokenBytes}(j) := \operatorname{decDigits}(j) + 1, \qquad
\operatorname{canonicalBytes}(v) := \sum_{j=1}^{v} \operatorname{tokenBytes}(j).
\]

**Lemma 1 (ASCII decimal spelling bound).** *Let \(\Phi\) be a proper ASCII DIMACS CNF file of encoded bit-length \(M\) with \(v \ge 1\) distinct occurring variables. Then for every integer \(k \ge 0\) with \(10^k \le v\),*
\[
M \ge 8 \cdot \operatorname{canonicalBytes}(v) \ge 8 v k.
\]
*In particular, \(M \ge 8 v \lfloor \log_{10} v \rfloor > \frac{8}{\log_2 10} v \log_2 v - 8 v\) for every \(v \ge 1\).*

*Proof.* In proper ASCII DIMACS, every clause consists of signed positive integer literals separated by ASCII whitespace and terminated by the token `0`. Every variable literal token is therefore strictly followed by at least one ASCII whitespace byte (the terminating `0` is never a variable token). Picking the first occurrence of each of the \(v\) distinct occurring variable indices \(1 \le x_1 < x_2 < \dots < x_v\) produces \(v\) pairwise disjoint byte spans in the file, with the \(r\)-th span containing at least \(\operatorname{decDigits}(x_r)\) digit bytes plus its mandatory trailing whitespace byte, i.e., \(\operatorname{tokenBytes}(x_r)\) bytes.

Since \(x_1 < \dots < x_v\) are positive integers, \(r \le x_r\) for all \(r\), and monotonicity of \(\operatorname{decDigits}\) yields
\[
\sum_{r=1}^{v} \operatorname{tokenBytes}(x_r) \ge \sum_{r=1}^{v} \operatorname{tokenBytes}(r) = \operatorname{canonicalBytes}(v).
\]
At powers of ten, induction on \(k\) shows \(\operatorname{canonicalBytes}(10^k) \ge k \cdot 10^k\): the base \(k=0\) is \(0 \le 2\), and for the step \(k \to k+1\), every \(j \in (10^k, 10^{k+1}]\) satisfies \(\operatorname{decDigits}(j) \ge k+1\), so \(\operatorname{tokenBytes}(j) \ge k+2\), giving
\[
\operatorname{canonicalBytes}(10^{k+1})
\ge k \cdot 10^k + (10^{k+1} - 10^k)(k+2)
= (10k + 18) \cdot 10^k
\ge (10k + 10) \cdot 10^k
= (k+1) \cdot 10^{k+1}.
\]
Finally, for any \(v \ge 10^k\), every \(j \in (10^k, v]\) has \(\operatorname{tokenBytes}(j) \ge k+2 \ge k\), so
\[
\operatorname{canonicalBytes}(v)
\ge \operatorname{canonicalBytes}(10^k) + (v - 10^k)(k+2)
\ge k \cdot 10^k + (v - 10^k) k
= v k.
\]
Multiplying by 8 bits per ASCII byte gives \(M \ge 8 v k\). Taking \(k = \lfloor \log_{10} v \rfloor\) gives \(M \ge 8 v \lfloor \log_{10} v \rfloor\). \(\square\)

*Remark (separator independence and binary encodings).* Even if the trailing separator byte is omitted from the count, \(\sum_{j=1}^v \operatorname{decDigits}(j) = \operatorname{canonicalBytes}(v) - v \ge v \lfloor \log_{10} v \rfloor - v\), changing only the lower-order \(O(v)\) term and leaving the leading constant \(8/\log_2 10 \approx 2.40824\) bits per \(v \log_2 v\) untouched. Over an arbitrary fixed binary prefix-free encoding of variable identifiers, Kraft's inequality gives \(\ge v \log_2 v - O(v)\) bits for \(v\) distinct names, yielding the alphabet-independent constant \(c^*_{\mathrm{bin}} = 1/\log_2(4/3) \approx 2.40942\) bits per \(g \log_2 g\).

---

## 2. Unconditional \(5.802 \cdot g \log_2 g\) barrier at quasilinear clock

Fix a constant \(c_0 < c^* = \frac{8}{\log_2 10 \cdot \log_2(4/3)} \approx 5.802464\), and choose \(\varepsilon > 0\) so that \(c_0 < (1 - 2\varepsilon) c^*\).

**Theorem 1 (Sharp bit-length barrier for local 3-SAT compilers).** *Let \(\mathcal{C}\) be a decision-preserving compiler mapping native nondeterministic RAM instances (with unary clock \(t\), at most \(g\) upfront binary guesses after deterministic setup, and physical guest payload \(u_t = 4\lceil t^{1/12}\rceil\) specified by \(O(\log t)\) bits) to proper ASCII DIMACS 3-SAT, whose output bit-length \(M\) and individual output bits have deterministic random-access time \(O((\log_2(2+t))^{B_{\mathrm{idx}}})\) on those short-description payloads. Let \(B_{\mathrm{MS}}\) be the fixed polylogarithmic exponent of digit-trie parsing and Moser–Scheder single-branch verification from [short-branch-verification-and-the-one-guess-compiler-barrier.md](short-branch-verification-and-the-one-guess-compiler-barrier.md), and set \(A := B_{\mathrm{idx}} + B_{\mathrm{MS}} + 2\) and \(t(g) := g \cdot \lceil \log_2(g+4)\rceil^A\).*

*Then for every \(c_0 < c^* \approx 5.802464\) (in particular \(c_0 = 5.8\)), there exists a fixed native program \(V\) such that, **on each verdict separately** (accepting and rejecting), there are arbitrarily large \(g\) on which the compiled 3-SAT formula of \(V\) at guess budget \(g\) and clock \(t(g)\) satisfies*
\[
M > c_0 \cdot g \log_2 g.
\]

*Remark (compiler-independent clock).* Replacing \(t(g)\) by the super-polylogarithmic quasilinear clock \(t(g) = g \cdot \lceil 2^{\sqrt{\log_2(g+4)}}\rceil = g^{1+o(1)}\) removes the dependence of \(t(g)\) on \(B_{\mathrm{idx}}\), while preserving both \(t(g+1)/t(g) \to 1\) and the \(o(n^5)\) multitape simulation at the bottom of the descent.

*Proof.* Take a unary nondeterministic multitape language \(L \in \operatorname{NTIME}(n^6) \setminus \operatorname{NTIME}(n^5)\) by Seiferas–Fischer–Meyer (Theorem 5), decided by a fixed native RAM on \(1^n\) with \(g_0 = C n^6\) upfront binary guesses and \(O(n^6) \le t(g_0)\) deterministic steps.

Define the self-referential native program \(V\) as in [short-branch-verification-and-the-one-guess-compiler-barrier.md](short-branch-verification-and-the-one-guess-compiler-barrier.md), parameterized by \(n, g_0, g\), its own literal code, and a fallback bit \(b_{\mathrm{fb}} \in \{0, 1\}\), padded with \(4\lceil t(g)^{1/12}\rceil\) zero bits so that the native word width \(w = 12\lceil\log_2(u_{t(g)}+2)\rceil\) satisfies \(2^w \ge 4^{12} t(g)\).

- At \(g = g_0\), \(V\) runs the base simulation for \(1^n \in L\) using \(g_0\) upfront guesses.
- At \(g < g_0\), \(V\) forms the \(O(\log T)\)-bit descriptor of the predecessor instance \((n, g_0, g+1, b_{\mathrm{fb}})\) at clock \(T = t(g+1)\) and queries \(\mathcal{C}\)'s length oracle for the compiled 3-CNF \(\Phi_{g+1}\) of bit-length \(M\).
- **Single cutoff:** If \(M > c_0 \cdot (g+1)\log_2(g+1)\) (tested using exact integer arithmetic on \(\lfloor\log_2(g+1)\rfloor\) and a rational upper approximation to \(c_0\) still below \((1-2\varepsilon)c^*\)), \(V\) immediately returns \(b_{\mathrm{fb}}\).
- Otherwise \(M \le c_0 \cdot (g+1)\log_2(g+1)\). Now **two consequences hold automatically** for all sufficiently large \(g\):
  1. **Automatic guess budget:** By Lemma 1, the number \(v\) of occurring variables in \(\Phi_{g+1}\) satisfies
     \[
     \frac{8}{\log_2 10} v \log_2 v - 8 v < 8 v \lfloor \log_{10} v \rfloor \le M \le c_0 \cdot (g+1)\log_2(g+1).
     \]
     Since \(c_0 < (1 - 2\varepsilon) c^* = (1 - 2\varepsilon)\frac{8}{\log_2 10 \cdot \log_2(4/3)}\), any \(v \ge (1 - \varepsilon)\frac{g}{\log_2(4/3)}\) would give \(M \ge (1 - \varepsilon) c^* g \log_2 g - O(g) > c_0 (g+1)\log_2(g+1)\) for all sufficiently large \(g\). Hence \(v < (1 - \varepsilon)\frac{g}{\log_2(4/3)}\), and the computable Moser–Scheder upfront guess budget satisfies
     \[
     h(v, s) \le (\log_2(4/3) + o(1)) v \le (1 - \varepsilon/2) g < g.
     \]
     (For finite \(g\) below the threshold, \(V\) keeps a defensive check returning \(b_{\mathrm{fb}}\) if \(h(v, s) > g\); above the threshold this branch is never taken whenever the length cutoff passes.)
  2. **Deterministic verification time:** Scanning all \(M\) bits of \(\Phi_{g+1}\) via the local indexer, interning variable names in a digit trie, computing the degree census, and executing Moser–Scheder's single-branch checker costs
     \[
     O\bigl((1 + M) \cdot (\log_2(2+T))^{B_{\mathrm{idx}} + B_{\mathrm{MS}}} + u_T\bigr)
     = O\bigl(g \cdot (\log_2 g)^{B_{\mathrm{idx}} + B_{\mathrm{MS}} + 1} + t(g+1)^{1/12}\bigr).
     \]
     Because \(t(g) = g \cdot \lceil \log_2(g+4)\rceil^{B_{\mathrm{idx}} + B_{\mathrm{MS}} + 2}\) has one full extra factor of \(\log_2 g\) and \(t(g+1)/t(g) \to 1\), the entire verification fits strictly inside the clock \(t(g)\) for all sufficiently large \(g\).

Now fix a target verdict \(y \in \{0, 1\}\), and set \(b_{\mathrm{fb}} := 1 - y\). Suppose for contradiction that for all sufficiently large \(g\), every instance of \(V\) at guess budget \(g\) with true verdict \(y\) satisfies \(M \le c_0 \cdot g \log_2 g\). Then for all sufficiently large \(n\), downward induction from \(g = g_0\) to \(g_{\min} := n^4\) preserves the exact verdict of \(1^n \in L\):
- If the predecessor at \(g+1\) has true verdict \(y\), by hypothesis it passes the single length cutoff, automatically satisfies \(h(v, s) \le g\), and Moser–Scheder verifies \(\Phi_{g+1}\) truthfully within clock \(t(g)\).
- If the predecessor at \(g+1\) has true verdict \(1 - y = b_{\mathrm{fb}}\), then either it fails the cutoff and returns \(b_{\mathrm{fb}}\) (the exact right answer), or it passes the cutoff and Moser–Scheder returns \(1 - y\) (the exact right answer).

Executing **only the bottom instance** at \(g_{\min} = n^4\) decides \(1^n \in L\) in nondeterministic RAM time \(t(n^4) = O(n^4 \log^A n)\) with physical payload \(u_{t(n^4)} = O(n^{1/3} \log^{A/12} n)\) bits. Simulating this RAM run on a nondeterministic multitape Turing machine via chronological trace sorting takes \(O(n^4 \operatorname{polylog} n) = o(n^5)\) steps, contradicting \(L \notin \operatorname{NTIME}(n^5)\). \(\square\)

---

## 3. Non-local consequences: guess compression, ETH, and SETH

Removing the local random-access condition entirely still yields strong structural consequences whenever a uniform reduction beats the \(c^* g \log_2 g\) bit-length threshold. Write \(\operatorname{NTIMEGUESS}_{\mathrm{RAM}}[T, G]\) for languages decided by a logarithmic-word RAM using at most \(G\) binary guesses and deterministic running time \(T\).

**Theorem 2 (Uniform bit-length compression implies guess compression).**
*Suppose a uniform deterministic \(O(t \operatorname{polylog} t)\)-time reduction maps every \(\operatorname{NTIMEGUESS}_{\mathrm{RAM}}[t, g]\) instance to a decision-equivalent proper ASCII DIMACS 3-SAT formula of bit-length \(M\).*
1. *(Constant-factor compression below \(5.802\)):* *If \(M \le c_0 \cdot g \log_2 g\) for a constant \(c_0 < c^* \approx 5.802464\), then*
   \[
   \operatorname{NTIMEGUESS}_{\mathrm{RAM}}[t, g] \subseteq \operatorname{NTIMEGUESS}_{\mathrm{RAM}}\bigl[O(t \operatorname{polylog} t),\; (c_0/c^* + o(1)) g\bigr].
   \]
2. *(Sub-logarithmic bit blowup):* *If \(M = o(t \log t)\) on binary-branching \(\operatorname{NTIME}_{\mathrm{RAM}}[t]\) (where \(g = t\)), then*
   \[
   \operatorname{NTIME}_{\mathrm{RAM}}[t] \subseteq \operatorname{NTIMEGUESS}_{\mathrm{RAM}}\bigl[O(t \operatorname{polylog} t),\; o(t)\bigr] \subseteq \operatorname{DTIME}_{\mathrm{RAM}}[2^{o(t)}].
   \]
3. *(SETH / ETH barrier for arbitrary \(2^{o(n)}\)-time reductions):* *For any fixed \(k \ge 3\), any \(2^{o(n)}\)-time reduction from \(k\)-SAT on \(n\) variables to proper ASCII DIMACS 3-SAT of bit-length \(M \le c_0 \cdot n \log_2 n\) with \(c_0 < c^*\) yields a deterministic \(2^{(c_0/c^* + o(1)) n}\)-time algorithm for \(k\)-SAT via Moser–Scheder, refuting SETH; an \(o(n \log n)\)-bit reduction solves \(k\)-SAT in \(2^{o(n)}\) time, refuting ETH.*

*Proof.* Run the reduction, then apply Lemma 1 to the output formula \(\Phi\) of bit-length \(M\) and \(v\) occurring variables. In case (1), \(8 v \lfloor \log_{10} v \rfloor \le c_0 g \log_2 g\) forces \(v \le (c_0/c^* + o(1)) g / \log_2(4/3)\), so Moser–Scheder verifies \(\Phi\) with at most \((c_0/c^* + o(1)) g\) upfront binary guesses in deterministic time \(O((1+M)\operatorname{polylog}(2+M)) = O(t \operatorname{polylog} t)\). In case (2), \(M = o(t \log t)\) forces \(v = o(t)\) (since \(v = \Omega(t)\) would imply \(8 v \lfloor \log_{10} v \rfloor = \Omega(t \log t)\)), giving \(h(v, s) = o(t)\) binary guesses and hence deterministic simulation in \(2^{o(t)}\) time. In case (3), enumerating all \(2^{h(v, s)} = 2^{(c_0/c^* + o(1)) n}\) upfront guess strings of Moser–Scheder (or \(2^{o(n)}\) when \(M = o(n \log n)\)) decides \(k\)-SAT deterministically within the claimed bound. \(\square\)

---

## 4. Verification, scope, and barrier check

- **Lean 4 formalization:** [AsciiDimacsCompilerLengthBarrier.lean](../lean/AsciiDimacsCompilerLengthBarrier.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and proves `decDigits_mono`, `decDigits_ge_of_pow10`, `distinct_vars_ge_canonical`, `canonicalBytes_pow10`, `canonicalBytes_ge_v_mul_log10`, and the exact integer-power constant verification (`10^59 < 2^196`, `4^106 < 3^106 * 2^44`, `58 * 196 * 44 < 8 * 10 * 59 * 106`) certifying \(5.8 < c^*\).
- **Executable audit:** [ascii_dimacs_compiler_length_audit.py](../audits/ascii_dimacs_compiler_length_audit.py) exhaustively checks `canonicalBytes(v) >= v * floor(log10 v)` and `8 * canonicalBytes(v) >= (8/log2 10) * v * log2 v` for all \(v \in [1, 50000]\), verifies 200 random strictly increasing variable-index sets, confirms the exact Lean integer inequalities, and checks the single-cutoff guess ratio and clock ratio \(T/t \to 1\) up to \(g = 10^{15}\).
- **Scope and barrier honesty:**
  - Theorem 1 is an **unconditional lower bound on local 3-SAT compilers**, not a deterministic time lower bound for unrestricted 3-SAT. The verifier inside the downward induction uses \(g\) nondeterministic guesses, so the deterministic running-time question \(\text{3-SAT} \notin \operatorname{DTIME}_{\mathrm{RAM}}[O(N)]\) remains open.
  - Standard Cook–Levin / Tseitin compilers produce \(M = \Theta(t \log t)\) ASCII bits with a leading constant well above \(5.803\) (and non-local compilers fall outside Theorem 1, hitting Theorem 2 instead), so the barrier is consistent with all known reductions and with barrier (a)–(g) of [what-any-proof-of-superlinear-sat-time-must-get-past.md](what-any-proof-of-superlinear-sat-time-must-get-past.md).
  - As in [short-branch-verification-and-the-one-guess-compiler-barrier.md](short-branch-verification-and-the-one-guess-compiler-barrier.md), the lower bound exploits arbitrary accepting multiplicities; compilers defined solely on uniquely accepting sources fall outside this test.
