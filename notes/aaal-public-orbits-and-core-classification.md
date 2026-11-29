# Closing all public 2-register orbits and decomposing the interacting core of `L1S0A3B2 C:AAAL`

In [multi-accumulator-public-scans-and-eleven-open-barriers.md](multi-accumulator-public-scans-and-eleven-open-barriers.md), we proved an unconditional $\Omega_P(N^{D+1}/(r \log^2 N))$ time lower bound (quadratic $\Omega_P(N^2/\log^2 N)$ at $D = 1$) for the `195`-triple 2-accumulator public-unary core of `L1S0A3B2 C:AAAL`, and excluded the triangular and XOR-prefix public 2-register orbits at every speed.

This note completes the analysis of **all `1,555` public-cursor four-register triples** of `L1S0A3B2 C:AAAL` (`aaal_public_cursor_total`) and decomposes all `36` unique interacting Category-6 shapes (`67` ordered triples) down to just **3** canonical standard-map / triangular-drift shapes.

---

## 1. All 1,555 public-cursor triples of `L1S0A3B2 C:AAAL`

Of the $15^3 = 3{,}375$ unordered operand-support triples $(s_1, s_2, s_3)$ for $(A_1: p \gets \dots,\ A_2: y \gets \dots,\ A_3: z \gets \dots)$ with $L: x \gets M[p]$, exactly **`1,555`** have a 100% public cursor $p$ (independent of $x$):
- **`1,000` all-public triples:** Excluded at every speed ($D \ge 1$) by 2-bit XOR.
- **`180` public-unary + 1-accumulator triples:** Excluded at every speed ($D \ge 1$) by [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md).
- **`195` public-unary + 2-accumulator triples:** Require $\Omega_P(N^{D+1}/\log^2 N)$ time (quadratic at $D = 1$) by [multi-accumulator-public-scans-and-eleven-open-barriers.md](multi-accumulator-public-scans-and-eleven-open-barriers.md).
- **`180` public 2-register + 1-accumulator triples:** Exhaustive auditing of all `1,280` public 2-register orbits $(p \gets \mathrm{op}_1(p, y),\ y \gets \mathrm{op}_2(p\text{ or }y, c))$ (excluding header addresses $[0..3]$) reveals **zero** orbits visiting the file with more than `2` ownership switches per period! Every surviving family is closed in pure Lean 4 ([AaalPublicOrbitsAndCore.lean](../lean/AaalPublicOrbitsAndCore.lean)):
  1. **Triangular orbits** (`p ← p ± y; y ← y ± d`, $d$ odd): bijection on $[0, Q)$, exact reverse on $[Q, 2Q)$, period $2Q$ (`triangular_inj_mod_pow2`, `triangular_reverse_symmetry`, $\le 2$ switches).
  2. **XOR-increment 3-step orbit** (`p ← p ^ y; y ← p + 1`): proved exact 3-step closed form `(0, 2k) → (2k, 1) → (2k + 1, 2k + 1) → (0, (2k + 2) mod Q)` (`xor_inc_three_step`, `xor_inc_at_3k`, `xor_inc_period`), showing period $3Q/2$ and visiting every nonzero address $1, \dots, Q-1$ **exactly once** in strictly ascending order (only interleaved with public header word `M[0]`), yielding **exactly 1 ownership switch** per period!
  3. **Reverse-sub two-strand stride orbits** (`p ← y - p; y ← y + d`): `rev_sub_y_two_step` proves $p_{t+2} \equiv p_t + d \pmod Q$ ($\le 2$ switches per $2Q$ period).
  4. **Toggle-stuttered stride orbits** (`p ← p ± y; y ← c - y` or `y ^ c` or `y | c`): `toggle_sub_two_step` and `toggle_xor_two_step` prove $(p, 0) \mapsto^2 (p + c \bmod Q, 0)$ ($\le 2$ switches per $2Q$ period).

Hence **all `180` public 2-register + 1-accumulator triples** are excluded at **every** speed ($D \ge 1$) by the orbit-sorted multi-lap protocol of [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md), and **all `1,555` public-cursor triples** fail below $\Omega_P(N^{D+1}/\log^2 N)$ time!

---

## 2. Exact decomposition of the 36 unique interacting Category-6 shapes

Up to $y \leftrightarrow z$ symmetry, the `67` interacting triples (where $p$ depends on both $x$ and a literal $C$, and at least two of $\{p, y, z\}$ are self-dependent) collapse to **`36`** unique shapes:
- **`15` shapes with $p \gets f(x)$:** $p$ visits only $f(H)$ ($O_P(1)$ addresses), missing $\Theta(N/w)$ compulsory reads ($D \ge 1$).
- **`6` shapes with $p \gets f(y)$ and literal-free $y$:** On the `00`-low-bits base, $y$ stays in $\{0, 3\} \pmod 4$, so $p = f(y)$ hits at most $2$ residues modulo $4$ ($D \ge 1$).
- **`5` shapes with $p \gets F(p, y),\ y \gets f(x)$:** On the homogeneous `00`-low-bits base, arithmetic/bitwise $f$ traps in a zero-memory loop returning to $M[0]$, while comparison $f$ yields a monotone 1-pass scan with 1 accumulator $z$.
- **`6` shapes with $p \gets F(x, y)$ (Tuple 30):** Whenever $y \gets y + c$ and every file word lies in $[Q/8, Q/2)$, each file read jumps into zero memory where `tuple30_zero_reset` resets $p \gets (0 + y) \bmod Q = y$ completely independent of the private word read — making the sequence of file addresses read 100% public!
- **`1` shape with $p \gets y \pm z,\ y \gets y + c,\ z \gets z \pm x$ (Tuple 36):** On a homogeneous base with $M[r] = A = Q/4$ ($A \mid Q$), `tuple36_z_multiple_preserved` keeps $A \mid z$ forever, confining all file visits to $O(|c|)$ addresses ($\le 8/64$ across all 27 audited variants).
- **Only `3` remaining canonical interacting shapes** across all `3,375` four-register triples of `L1S0A3B2 C:AAAL`:
  1. `p ← F(p, y); y ← G(y, z); z ← f(x)` (shifted standard map $p_{t+1} - 2p_t + p_{t-1} = M[p_t] + c$, addressable at $D = 1$ by the double time-reversal mirror of [excluding-pre-arith-two-alu-class.md](excluding-pre-arith-two-alu-class.md));
  2. `p ← F(p, y); y ← f(z); z ← G(x, z)` (`C:AAL pre:A` standard map with constant drift $c$);
  3. `p ← F(p, y); y ← G(x, z); z ← z + c` (triangular-drift adaptive map $p_{t+1} = p_t + M[p_t] + c t$, the sole genuinely new 3-ALU adaptive cursor shape).

---

## 3. Verification

- **Lean 4.19.0:** [AaalPublicOrbitsAndCore.lean](../lean/AaalPublicOrbitsAndCore.lean) compiles with exit `0`, zero `sorry`s, and zero warnings (`xor_inc_three_step`, `xor_inc_at_3k`, `xor_inc_period`, `rev_sub_y_two_step`, `toggle_sub_two_step`, `toggle_xor_two_step`, `tuple30_zero_reset`, `tuple36_z_multiple_preserved`, `aaal_public_cursor_total`).
- **Audit:** [aaal_public_orbits_and_core_audit.py](../audits/aaal_public_orbits_and_core_audit.py) passes all 5 checks.
- **Standard tests:** Explicitly scoped to `L1S0A3B2 C:AAAL`; states the 3 remaining canonical interacting shapes honestly without overclaiming an unrestricted-RAM bound.
