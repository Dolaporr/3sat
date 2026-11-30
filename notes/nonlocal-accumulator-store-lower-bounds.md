# Quadratic $\Omega_{d,P}(N^{D+1}/\log^2 N)$ lower bounds and forward-chaining barriers for non-local accumulator stores in `L1S1A2B2`

In [one-load-one-store-two-alu-classification.md](one-load-one-store-two-alu-classification.md), all `14,400` distinct-register configurations of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` were classified, isolating `384` public-stride non-local accumulator-store tuples (`p ← p + d; x ← M[p]; y ← G(y, x); M[a_S] ← v_S` with `a_S ∈ {x, y}`).

This note refines all `32` `(a_S, v_S, op_y)` classes of those `384` non-local tuples (`12` support pairs per class), proving an **unconditional quadratic time lower bound $T(N) = \Omega_{d,P}(N^{D+1}/\log^2 N)$ ($\Omega_P(N^2/\log^2 N)$ at $D = 1$)** for **`15 / 32` classes (`180 / 384` tuples, `46.9%`)** via all-time bounded-dirty-set invariants, while exhibiting an explicit **same-lap forward-chaining obstruction** for `M[x] ← y` and a **linear-workspace obstruction** for additive `M[y] ← p`.

---

## 1. All-time bounded-dirty invariants & quadratic $\Omega_{d,P}(N^{D+1}/\log^2 N)$ lower bound

In [NonLocalAccumStoreLowerBound.lean](../lean/NonLocalAccumStoreLowerBound.lean):
1. **Raw-addressed bounded-payload stores `M[x] ← x` and `M[x] ← c` (`8 / 32` classes, `96` tuples, arbitrary nonlinear `G`):** `mx_nonp_nony_closure` proves that even with an arbitrary nonlinear accumulator `y ← G(y, x)`, every memory value, register `x`, and modified address remains forever inside $B = \mathrm{Im}(M_0) \cup \{0, c\}$ ($|B| \le h + 2 = O_P(1)$), with **zero** writes outside $B$.
2. **Bitwise accumulator stores `M[y] ← y / x / c` (`3 / 32` classes, `36` tuples):** `bitwise_my_nonp_closure` proves every memory value, `(x, y)`, and modified address remains forever inside the Boolean closure of $\mathrm{Im}(M_0) \cup \{0, c\}$ (size $\le 2^{h+2} = O_P(1)$).
3. **Comparison accumulator stores `M[y] ← v_S` (`4 / 32` classes, `48` tuples, any `v_S ∈ {p, y, x, c}`):** `cmp_my_two_cell_closure` proves zero writes ever occur outside `{0, 1}` ($|\mathrm{dirty}| \le 2$ forever).
4. **Unconditional quadratic lower bound (`bounded_dirty_quadratic_time_bound`):** Whenever dirty memory stays inside a fixed bounded set of size $K = O_P(1)$, each ownership handoff on the bounded-alphabet $k$-bit equality family transmits at most $(K + 3) w + c_0 = O_P(w)$ bits, yielding
   $$(k - B_0) Q \le (T + Q)\bigl(C ((K + 3) w + c_0)\bigr) \implies T(N) = \Omega_{d,P}\!\left(\frac{N^{D+1}}{\log^2 N}\right).$$

---

## 2. Exact remaining barriers (`17 / 32` classes, `204 / 384` tuples)

`nonlocal_all_classified` cleanly separates the two genuine obstructions audited in Check 3 of [nonlocal_accum_store_audit.py](../audits/nonlocal_accum_store_audit.py):
- **Barrier A — Same-lap forward chaining (`M[x] ← y`, `M[x] ← p`, `8 / 32` classes, `96` tuples):** Because `y` can exceed the current cursor `p`, writing `M[h] ← y` during `[0, L)` creates a dirty cell `y > h` that `p` reads *later on the very same Lap 1*, chaining beyond `h + 1` dirty cells within Lap 1 (`11 > 5` dirty cells on Lap 1 at $Q = 512, L = 64, h = 4$).
- **Barrier B — Linear-workspace accumulator store (`M[y] ← v_S` with `Arith/ShRot` `G` or bitwise `M[y] ← p`, `9 / 32` classes, `108` tuples):** `y ← y + x; M[y] ← p` dirties `129 >= 64 = L` cells in a single lap ($\Theta(N / \log N)$ workspace).

---

## 3. Verification and standard tests

- **Lean 4.19.0:** [NonLocalAccumStoreLowerBound.lean](../lean/NonLocalAccumStoreLowerBound.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`mx_nonp_nony_closure`, `bitwise_my_nonp_closure`, `cmp_my_two_cell_closure`, `bounded_dirty_quadratic_time_bound`, `nonlocal_all_classified`).
- **Audit:** [nonlocal_accum_store_audit.py](../audits/nonlocal_accum_store_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly separates the 15 quadratic-bounded classes from the 17 forward-chaining / linear-workspace barriers without overclaiming an unrestricted bound.
