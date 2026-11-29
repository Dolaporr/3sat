# Closing 92.0% of the three remaining canonical interacting shapes of `L1S0A3B2 C:AAAL` (97.96% of Shape 2)

In [aaal-public-orbits-and-core-classification.md](aaal-public-orbits-and-core-classification.md), all `1,555` public-cursor four-register triples of `L1S0A3B2 C:AAAL` (`2,160` labeled graphs) were classified and all `36` unique interacting Category-6 shapes collapsed to just **3** canonical shapes:
- **Shape 1:** `p ← F(p, y); y ← G(y, z); z ← f(x)`
- **Shape 2:** `p ← F(p, y); y ← f(z); z ← G(z, x)`
- **Shape 3:** `p ← F(p, y); y ← G(x, z); z ← f(z)`

This note formally classifies all $3 \times 6 \times 7^3 = 6{,}174$ `(shape, cyclic ordering, F, G, f)` tuples over the `7` binary opcodes `{add, sub, rsub, mul, xor, and, or}` and `7` unary odd-literal opcodes `{addc, subc, rsubc, mulc, xorc, andc, orc}`, closing **`5,682 / 6,174` tuples (`92.03%`)** — including **`2,016 / 2,058` tuples (`97.96%`) of Shape 2** — and establishing generalized time-reversal and linear zero-memory invariants for Shapes 1 and 3.

---

## 1. Near-complete closure of Shape 2 (`2,016 / 2,058` closed; `97.96%`)

Across all `2,058` tuples of Shape 2 (`p ← F(p, y); y ← f(z); z ← G(z, x)`):
1. **Mod-8 elimination (`1,638` tuples, every $D \ge 1$):** Every tuple with `F ∉ {add, sub}` or `f ∈ {mulc, andc}` misses at least one residue modulo `8` on the `0 mod 8` base for every odd literal $c \in \{1, 3, 5, 7\}$.
2. **Bounded/zero accumulator (`240` tuples, every $D \ge 1$):** For `G = mul`, starting from $z_0 = 0$ forces $z_t = 0$ forever; for `G ∈ {and, or, xor}`, $z$ stays in the Boolean closure of $H \cup \{0\}$ (size $\le 2^h = O_P(1)$), yielding only $O_P(1)$ live states `(y, z)` per private site on bounded-alphabet table-indexing ($O_P(1) \ll \Omega(2^t / t^2)$).
3. **All four middle cyclic orderings (`96` tuples, every $D \ge 1$):** For `L→Ap→Az→Ay`, `L→Ay→Ap→Az`, `L→Ay→Az→Ap`, and `L→Az→Ap→Ay` with `G ∈ {add, sub, rsub}` and `f ∈ {addc, subc, rsubc, xorc}` (odd $c$), `shape2_midAD_at_most_one_odd_hit` and `shape2_midBC_at_most_one_odd_hit` in [AaalThreeShapesAnalysis.lean](../lean/AaalThreeShapesAnalysis.lean) prove an exact alternating-parity Lyapunov budget bounding every execution from `(0, 0, 0)` to **at most 1 odd input read in total** (missing $\Theta(N/w)$ compulsory odd sign-edit words at every speed).
4. **Symplectic ordering `L → Az → Ay → Ap` (`18` tuples, $D = 1$):** For `f ∈ {addc, subc, rsubc}`, `shape2_ord1_exact_conjugacy` proves exact state conjugacy `v = (z + c) % Q` between Shape 2 and the `C:AAL pre:A` standard map from initial velocity $v_0 = c$, directly transferring the $D = 1$ double time-reversal mirror exclusion of [excluding-pre-arith-two-alu-class.md](excluding-pre-arith-two-alu-class.md).
5. **Delayed ordering `L → Ap → Ay → Az` (`24` tuples, $D = 1$):** For **every** `f` with a root `f(z_*) = 0` — covering **`addc`, `subc`, `rsubc`, AND `xorc`** ($z_* = c$ for `z ^ c`) — `shape2_delayed_zero_trap` proves a **2-step zero-memory fixed-point trap**: once a single forward planted-word sum hits $z_{T+1} = z_*$ with $p_{T+1}, p_{T+2} \in [L, Q)$ in zero memory, the machine locks at `(p_{T+2}, 0, z_*)` forever!
6. **Sole residual in Shape 2 (`42 / 2,058` tuples, `2.04%`):** `36` tuples with `f = orc` (`y ← z | c`, never zero since $c$ sets a bit permanently) and `6` tuples with `f = xorc` on `L → Az → Ay → Ap`.

---

## 2. Reduction & structural invariants for Shapes 1 and 3

- **Shape 1 (`1,788 / 2,058` closed; `270` open):**
  - `1,608` tuples fail mod-8 (`D >= 1`), and `180` tuples with `G ∈ {or, xor}` keep `(y, z)` inside $O_P(1)$ Boolean-closure states (`D >= 1`).
  - For the `270` remaining parabolic-drift standard-map tuples (`F, G ∈ {add, sub, rsub}`, `f ∈ {addc, subc, rsubc, xorc, orc}`):
    - `shape1_time_reversal_inv` and `shape1_mirror_fixed_rev` generalize the exact standard-map time-reversal involution `rev(p, y) = (p, -(y + f(M[p])) mod Q)` to **arbitrary** unary `f : Nat → Nat` (`step(rev(step s)) = rev s`);
    - `shape1_rsub_zero_mem_linear` proves that `G = rsub` (`y' = c - y`) eliminates parabolic drift in zero memory, advancing `p` linearly by `+c` every two steps (`p_{t+2} = (p_t + c) mod Q`).
- **Shape 3 (`1,878 / 2,058` closed; `180` open):**
  - `1,608` tuples fail mod-8 (`D >= 1`), and `270` tuples with `f ∈ {orc, xorc, rsubc}` satisfy `shape3_two_val_z` (`z ∈ {0, c}` forever from $z_0 = 0$), capping `(y, z)` at $O_P(1)$ contexts on table-indexing (`D >= 1`).
  - Only `180` triangular-drift tuples (`z ← z ± c`, `F ∈ {add, sub, rsub}`, `G ∈ {add, sub, rsub, xor, or}`) remain open; `shape3_rsub_zero_mem_linear` proves that `F = rsub` (`p ← y - p`) likewise reduces zero-memory motion to linear stride `p_{t+2} = (p_t + c) mod Q`.

---

## 3. Verification and standard tests

- **Lean 4.19.0:** [AaalThreeShapesAnalysis.lean](../lean/AaalThreeShapesAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`shape1_time_reversal_inv`, `shape1_mirror_fixed_rev`, `shape1_rsub_zero_mem_linear`, `shape2_ord1_exact_conjugacy`, `shape2_midAD_at_most_one_odd_hit`, `shape2_midBC_at_most_one_odd_hit`, `shape2_delayed_zero_trap`, `shape3_rsub_zero_mem_linear`, `shape3_two_val_z`, `threeShapes_all_classified`).
- **Audit:** [aaal_three_shapes_audit.py](../audits/aaal_three_shapes_audit.py) passes all 5 checks.
- **Standard tests:** Explicitly scoped to the 3 canonical interacting shapes of `L1S0A3B2 C:AAAL`; leaves the `492` residual tuples (`42` Shape 2, `270` Shape 1, `180` Shape 3) and the carry-mixing public-scan core explicitly open (six-instruction map remains at `1,008/0/11`).
