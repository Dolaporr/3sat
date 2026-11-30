# Moonshot #1 Deep Engine: Full Recursive Height-`h` Cook–Mertz / Ben-Or–Cleve Constant-Register Catalytic Tree Evaluation (`3` Registers Across Arbitrary Depth `h`)

**Batch 66 — Recursive Constant-Register Restoration & $O(b + h)$ vs. $\Omega(h b)$ Space Separation**

- **Lean 4 formalization:** [`lean/RecursiveCookMertzTreeEval.lean`](../lean/RecursiveCookMertzTreeEval.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/recursive_cook_mertz_tree_eval_audit.py`](../audits/recursive_cook_mertz_tree_eval_audit.py) (all 2 checks passed)

---

## 1. Main Theorems Formalized (`RecursiveCookMertzTreeEval.lean`)

Lifting Batch 41's single-node Cook–Mertz engine recursively across **arbitrary-height** binary evaluation trees (`EvalTree`) with general bilinear/quadratic gates $f_u(x, y) = c_{11} x y + c_{10} x + c_{01} y + c_{00}$:

1. **Full Recursive 3-Register Bit-for-Bit Restoration (`catalyticTreeEval_exact_and_restore`):**
   Using **ONLY THREE word-sized registers `(rOut, rA, rB)`** across ALL recursion depths $h$ (dynamically rotating the roles of the 3 registers at each child call so the two non-target registers serve as catalytic scratch), induction on `EvalTree` proves for every tree $t$, multiplier $s \in \mathbb{Z}$, and arbitrary unknown initial garbage `(rOut, rA, rB)`:
   $$\mathrm{catalyticTreeEval}\;s\;t\;r_{\mathrm{Out}}\;r_A\;r_B = \big(r_{\mathrm{Out}} + s \cdot \mathrm{evalTree}\;t,\; r_A,\; r_B\big).$$
   Both catalytic registers $r_A, r_B$ are restored **bit-for-bit** at every level of recursion, and `catalyticTreeEvalMod_exact_and_restore` projects identically to every modular ring $\mathbb{Z}/m\mathbb{Z}$ (including $\mathbb{Z}/2^{64}\mathbb{Z}$ and $\mathbb{F}_p$).

2. **Universal `{NAND}` Exact Quadratic Time (`nand_tree_catalytic_calls_eq_pow4`):**
   Because the universal Boolean gate $\mathrm{NAND}(x, y) = 1 - x y$ has zero linear terms ($c_{10} = c_{01} = 0$), every complete binary `NAND` formula of height $h$ ($N = 2^h$ leaves) executes **EXACTLY $4^h = N^2$ leaf accesses** using only 3 word-sized registers!

3. **Asymptotic Space Separation Over Black Pebbling (`recursive_catalytic_beats_pebbling_space`):**
   Whereas classical black pebbling of a height-$h$ binary tree of $b$-bit words requires $(h + 1) b = \Omega(h b)$ bits of workspace, the recursive 3-register catalytic machine uses only $3 b + 4 h = O(b + h)$ bits (completely breaking the $h \cdot b$ product!), proved strictly smaller for every $h \ge 5, b \ge 7$.

---

## 2. Role in Moonshot #1

Together with Batch 48 (`WilliamsBlockGraphSqrtSpace.lean`) and Batch 61 (`WilliamsMultiRoundAlternationTrading.lean`), this completes the concrete end-to-end formalization of **how** catalytic register reuse breaks the classical pebbling space barrier ($O(b + h)$ vs. $\Omega(h b)$) on explicit trees and bounded-fan-in computation graphs — while Batch 48's `adaptive_ram_graph_description_wall` clarifies why extending this to unrestricted adaptive RAMs remains the core open frontier of Moonshot #1.
