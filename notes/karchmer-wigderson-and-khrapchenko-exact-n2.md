# First-Principles Karchmer–Wigderson (1990) Exact Two-Way Equivalence & Khrapchenko's (1971) Exact Tight Quadratic $n^2$ Lower Bound for `PARITY` (Batch 77, Moonshot #1)

## 1. Objective & Scientific Context

Karchmer and Wigderson (1990) proved that Boolean formula depth and size are **identically equivalent** to two-party deterministic communication complexity of the relation $R_f = \{(x, y, i) : f(x) = 1,\, f(y) = 0,\, x_i \ne y_i\}$, unifying circuit depth lower bounds (`NC^1` vs `P`, `ACC^0`, monotone depth) with communication complexity and rectangle partitions.

In Batch 77, we formalize **both** the exact two-way unsigned & monotone **Karchmer–Wigderson (1990) Equivalence** (100% constructively, with **zero Classical axioms**) and **Khrapchenko's (1971) exact tight quadratic $n^2$ lower bound for `PARITY_n`** via a direct structural-induction KW-rectangle Cauchy–Schwarz proof in pure Lean 4.19.0 core (zero Mathlib, zero real numbers, zero `sorry`, zero warnings, zero global axioms), improving Batch 75's Subbotovskaya $n^{3/2}$ bound all the way to the **exact optimal $n^2$** (and exact optimal depth $2\log_2 n$)!

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/KarchmerWigdersonAndKhrapchenko.lean`](../lean/KarchmerWigdersonAndKhrapchenko.lean) — compiles cleanly with zero errors, zero warnings, zero `sorry`, zero Classical/global axioms.
- **Executable audit:** [`audits/karchmer_wigderson_khrapchenko_audit.py`](../audits/karchmer_wigderson_khrapchenko_audit.py) — exits 0 (`150/150` two-way round-trip compilations exact for 75 general + 75 monotone formulas; exact tight equality $L = n^2$ and $2^d = n^2$ verified at every tree node for $n = 1, 2, 4, 8$).

## 3. Main Machine-Checked Theorems

1. **Exact Two-Way Unsigned & Monotone Karchmer–Wigderson Equivalence (`formula_to_kw_exact`, `kw_leaf_rectangle_monochromatic`, `kw_to_formula_exact`):**
   - **Formula $\to$ KW Protocol (`formula_to_kw_exact`):** Every De Morgan formula $\varphi$ compiles directly to an unsigned KW protocol `formulaToProto φ` solving `KW(evalDM φ)` with **exact depth** $\mathrm{protoDepth} = \mathrm{formulaDepth}(\varphi)$ and **exact leaf count** $\mathrm{protoLeaves} = \mathrm{leafSize}(\varphi)$ (on constant-free formulas), preserving monotonicity (`IsMonotoneDM → SolvesMonotoneKW`).
   - **Leaf-Rectangle Monochromaticity (`kw_leaf_rectangle_monochromatic`):** Every non-empty unsigned KW leaf rectangle $A \times B$ is automatically monochromatic: all $x \in A$ agree on bit $i$, all $y \in B$ agree on bit $i$, and the two bits are opposite.
   - **KW Protocol $\to$ Formula (`kw_to_formula_exact`):** Every unsigned KW protocol $P$ solving `KW` on finite lists $(A, B)$ (even with arbitrary dead branches!) compiles constructively via dead-branch pruning into a De Morgan formula `protoToFormulaOn A B P` separating $A$ from $B$ with $\mathrm{formulaDepth} \le \mathrm{protoDepth}(P)$, $\mathrm{leafSize} \le \mathrm{protoLeaves}(P)$, and automatic monotonicity when $P$ solves monotone KW.
2. **Pure-`Nat` KW-Rectangle Cauchy–Schwarz (`nat_cauchy_schwarz_two`, `kw_khrapchenko_bound`):**
   - By direct structural induction on any KW protocol $P$ over `Nat` bitvectors using pure-`Nat` AM–GM (`nat_four_mul_le_add_sq`) and 2-term Cauchy–Schwarz ($(e_1 + e_2)^2 \le (L_1 + L_2)(R_1 + R_2)$):
     $$(\mathrm{edgeCount}(n, A, B))^2 \le \mathrm{protoLeaves}(P) \cdot (|A| \cdot |B|).$$
3. **Khrapchenko's Exact Tight Quadratic Lower Bound for `PARITY_n` (`parity_kw_leaves_ge_n_sq`, `parity_demorgan_khrapchenko_n_sq`):**
   - For every $n \ge 1$ and every KW protocol $P$ solving `KW(PARITY_n)` (and hence every De Morgan formula $\varphi$ computing `PARITY_n`):
     $$n^2 \le \mathrm{protoLeaves}(P) = \mathrm{leafSize}(\varphi), \qquad n^2 \le 2^{\mathrm{protoDepth}(P)} = 2^{\mathrm{formulaDepth}(\varphi)}.$$
   - Tightly matched with **100% exact equality** by balanced XOR trees at $n = 1, 2, 4, 8$ ($L = 1, 4, 16, 64$ and $d = 0, 2, 4, 6$).

## 4. Honest Status & Boundary

This establishes the exact optimal quadratic lower bound $n^2$ (and depth $2 \log_2 n$) for `PARITY` over De Morgan formulas and deterministic KW communication games. Breaking $\Omega(n^2)$ for explicit functions requires moving beyond Khrapchenko's single-edge rectangle density (as in Nečiporuk's $\Omega(n^2/\log n)$ over full $B_2$ in Batch 72, or Andreev / Håstad shrinkage), while proving $\omega(\log n)$ KW-game depth for `NP`-complete problems like 3-SAT (which would separate `NP` from `NC^1`) remains a celebrated open frontier.
