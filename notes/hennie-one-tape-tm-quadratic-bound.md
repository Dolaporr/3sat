# First-Principles Hennie (1965) Unconditional $\Omega(n^2 / \log |Q|)$ Deterministic 1-Tape Turing Machine Lower Bound for Palindromes (Batch 81)

## 1. Objective & Significance

Within Moonshot #1 (sequential machine / communication / space-time lower bounds), **Hennie's (1965) / Rabin's (1963) quadratic lower bound for Palindromes on deterministic 1-tape Turing machines** is the foundational crossing-sequence separation between 1-tape sequential machines ($\Theta(n^2)$) and 2-tape TMs / RAMs ($O(n)$).

Batch 81 proves this theorem **100% constructively from raw 1-tape TM step semantics** in pure Lean 4.19.0 core (zero Mathlib, zero real numbers, zero Classical axioms, zero `sorry`, zero warnings).

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/HennieOneTapeTmQuadraticBound.lean`](../lean/HennieOneTapeTmQuadraticBound.lean) — pure Lean 4.19.0 core (zero Mathlib, zero `sorry`, zero warnings, zero global/Classical axioms).
- **Executable audit:** [`audits/hennie_one_tape_tm_quadratic_audit.py`](../audits/hennie_one_tape_tm_quadratic_audit.py) — exits 0 (builds a live 9-state deterministic 1-tape palindrome TM, verifies 100% crossing-sequence injectivity across all $2^m$ centered palindromes for $m = 2..5$, exact crossing-length conservation, and live cut-and-paste verification across colliding random 1-tape TM runs).

## 3. Core Machine-Checked Theorems

1. **Concrete 1-Tape TM Semantics & Crossing-Length Conservation (`sum_crossing_lengths_le_time`):**
   - Formalizes `TM1`, `Config`, `stepTM1`, `runTM1`, `acceptsIn`, and `crossingSeq M w cut T` (recording the destination state on every boundary transition between cells `cut` and `cut + 1`).
   - Proves that every single step crosses at most one cut boundary (`sum_crossesCut_le_one`), giving exact conservation across any $B$ boundaries:
     $$\sum_{\mathrm{cut}=0}^{B-1} |\mathrm{crossingSeq}(M, w, \mathrm{cut}, T)| \le T.$$
2. **Excursion-Synchronized Cut-and-Paste Fooling Theorem (`cut_and_paste_general`, `crossingSeq_cut_and_paste`):**
   - Proves left-side and right-side zero-crossing excursion replay (`left_excursion_replay`, `right_excursion_replay`) and first-crossing decomposition (`split_first_crossing`).
   - By structural induction on the shared crossing sequence `cs`, if $M$ accepts both $L_1 \mathbin{\Vert} R_1$ and $L_2 \mathbin{\Vert} R_2$ ($|L_1| = |L_2| = \mathrm{cut} + 1$) with the **exact same crossing sequence** at boundary `cut`, then $M$ **must also accept** the spliced hybrid string $L_1 \mathbin{\Vert} R_2$ within $\le T_1 + T_2$ steps!
3. **Centered Palindromes & Pure-`Nat` Sequence-Counting Pigeonhole (`not_isPalindrome_hybrid`, `codeShortSeq_injective`, `sum_injective_seq_lengths_ge`):**
   - On centered palindromes `palInput m x := bitsOf m x ++ 0^m ++ (bitsOf m x).reverse` (length $n = 3m$), splicing $x \ne y$ at any middle cut $\mathrm{cut} \in [m, 2m - 1]$ yields a non-palindrome, forcing all $2^m$ crossing sequences at every middle cut to be **pairwise distinct**.
   - Encodes every sequence of length $< L$ over $< Q$ states injectively into $< Q^L$ (`codeShortSeq`), proving by pure-`Nat` pigeonhole (`injective_list_le_bound`) that $(N - Q^L) \cdot L \le \sum_{x < N} |\mathrm{seq}(x)|$.
4. **Hennie's Unconditional Quadratic Lower Bound (`hennie_1tape_tm_palindrome_quadratic`, `tm1_palindrome_beats_every_linear_c`):**
   - For every deterministic $Q$-state 1-tape TM ($Q \le 2^b$, $b \ge 1$) deciding `isPalindrome` on length $n = 3m$ ($m \ge 2$) with worst-case acceptance time $T_{\max}$:
     $$m \cdot \left\lfloor \frac{m - 1}{b} \right\rfloor \le 2 T_{\max}, \qquad n^2 \le 18 b \cdot T_{\max} + 3 b \cdot n,$$
     strictly refuting every linear bound $c \cdot n$ (`tm1_palindrome_beats_every_linear_c`).

## 4. Honest Scientific Scope & Open Barrier

This is an unconditional $\Omega(n^2 / \log |Q|)$ time lower bound for **deterministic 1-tape Turing machines** (whose single head enforces $O(1)$ information flow per crossing across a 1D cut). Adding a second independent tape or random-access memory collapses Palindromes to $O(n)$ time; an unconditional superlinear deterministic abstract-RAM lower bound for unrestricted 3-SAT remains open.
