# Superlinear $\Omega_{c,P}(N^{(D+1)/2}/\log N)$ time lower bound for monotone branch-steered adaptive cursors (`L1S0A2B3 G{LAA}`)

In [bicyclic-glaa-adaptive-core.md](bicyclic-glaa-adaptive-core.md), we isolated the branch-steered adaptive barrier of `L1S0A2B3 G{LAA}`:
$$
\text{if }\mathrm{cond}(p, y, x):\quad y \gets y + c \qquad\text{else:}\quad p \gets p + y; \qquad x \gets M[p].
$$
This note proves a sharp **displacement-to-crossing time lower bound** valid for **arbitrary-size read-only branching RAMs** whose cursor advances only by `p ← p + y` (or `p ← p - y`) with monotone velocity increments `y ← y + c` ($c > 0$ fixed odd), together with its exact $D = 1$ tightness mechanism and an MSB barrier for the XOR variant `p ← p ^ y`.

---

## 1. Quadratic cumulative displacement & $\Omega_{c,P}(N^{(D+1)/2}/\log N)$ lower bound

**Theorem.** *Fix any admissible width $D \ge 1$ ($Q = 2^w = \Theta(N^D)$) and any read-only deterministic RAM (`S = 0`, arbitrary number of branch instructions) starting from $(p_0, y_0) = (0, 0)$ whose cursor updates only by `p ← p + y` and whose velocity register updates only by `y ← y + c` ($c > 0$ fixed). Any such program deciding ordinary ASCII DIMACS 3-CNF requires worst-case time*
$$
T(N) = \Omega_{c,P}\!\left(\min\!\left(N^D,\ \frac{N^{(D+1)/2}}{\log N}\right)\right).
$$
*In particular, for **every** width coefficient $D > 1$ (e.g., $D = 1.5 \implies \Omega_P(N^{1.25}/\log N)$), this gives an unconditional **superlinear** time lower bound.*

*Proof.* If $T \ge Q / (2c)$, then $T = \Omega_c(Q) = \Omega_c(N^D)$ immediately. Otherwise $y_t \le c T < Q / 2$ throughout the run, so every `p ← p + y` step moves strictly forward without reversing direction.
1. **Exact AM-GM displacement bound (`four_mul_le_add_sq`, `totalDisp_le_prod`, `branch_steered_displacement_bound`):** Letting $a = \mathrm{countY}(tr)$ and $b = \mathrm{countP}(tr)$ ($a + b = T$), every `p`-step adds at most $c \cdot a$, so the total cumulative forward displacement satisfies
   $$4 \cdot \mathrm{totalDisp}(c, tr, 0) \le 4 \cdot b \cdot (c \cdot a) \le c \cdot T^2.$$
2. **Wraparound crossing bound (`branch_steered_time_lower_bound`):** On the contiguous-half $k$-bit equality family ($k = \Theta(N / \log N)$), each pair of crossings between Alice's half $[0, L/2)$ and Bob's complement $[L/2, Q)$ requires one full wrap around $\mathbb Z_Q$, so $\mathrm{wraps} \cdot Q \le \mathrm{totalDisp}$ and $C \le 2 \cdot \mathrm{wraps} + 2$. With read-only memory ($S = 0$), each handoff sends $B = O_P(w)$ bits (`k ≤ B_0 + C · B`), yielding
   $$2 (k - B_0) Q \le (4 Q + c T^2) B \implies T = \Omega_{c,P}\!\left(\sqrt{\frac{k Q}{w}}\right) = \Omega_{c,P}\!\left(\frac{N^{(D+1)/2}}{\log N}\right). \qquad \square$$

**Exact $D = 1$ tightness witness:** At $D = 1$ ($Q = \Theta(N)$, $L = \Theta(N / \log N)$), pumping `y` up to $L / 2$ takes $L / 2 = O(N / \log N)$ increments, after which `p ← p + y` jumps directly from Alice's cell $a$ to Bob's cell $a + L/2$ and wraps around $\mathbb Z_Q$ in $Q / (L / 2) = O(\log N)$ steps per bit — generating $\Theta(N / \log N)$ crossings in $O(N)$ total steps and pinpointing why the $\sqrt{k Q / w}$ bound hits $\Theta(N / \log N)$ at $D = 1$ and turns strictly superlinear for every $D > 1$.

**XOR variant (`xor_lt_pow2_closed`):** For `if cond: y ← y + c else: p ← p ^ y`, Lean proves $p < 2^r \land y < 2^r \implies (p \oplus y) < 2^r$, confining $p$ to $[0, 2^r)$ until at least $\lceil 2^r / c \rceil$ increment steps occur.

---

## 2. Verification and standard tests

- **Lean 4.19.0:** [BranchSteeredAdaptiveLowerBound.lean](../lean/BranchSteeredAdaptiveLowerBound.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`four_mul_le_add_sq`, `countY_add_countP`, `totalDisp_le_prod`, `branch_steered_displacement_bound`, `branch_steered_time_lower_bound`, `xor_lt_pow2_closed`).
- **Audit:** [branch_steered_adaptive_audit.py](../audits/branch_steered_adaptive_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly distinguishes $D > 1$ (strictly superlinear $\Omega_{c,P}(N^{(D+1)/2}/\log N)$) from $D = 1$ (where the `y = L/2` wraparound witness matches $O(N)$ crossings).
