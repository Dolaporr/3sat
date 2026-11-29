# Superlinear time lower bounds for multi-accumulator public scans and the barrier catalog of the 11 remaining `OPEN` six-instruction classes

Following the exclusion of `L2S0A2B2 {C:ALAL, C:AALL}` ([excluding-read-only-two-load-two-alu-classes.md](excluding-read-only-two-load-two-alu-classes.md)) and `L1S2A1B2 C:ASSL` ([excluding-one-load-two-store-assl-class.md](excluding-one-load-two-store-assl-class.md)), the `1,019`-class six-instruction control map stands at **`1,008/0/11`** (98.9% excluded).

This note establishes:
1. **An unconditional superlinear time lower bound $\Omega_{d,P}(N^{D+1} / (r \log^2 N))$** (at standard width $D = 1$: **quadratic $\Omega_P(N^2 / \log^2 N)$**) for **every** read-only separate-operation RAM (`S = 0`) with **arbitrarily many** ALU and branch sites and $r \ge 1$ arbitrary mixing accumulators $y_1, \dots, y_r$ driven by a fixed-stride public scan $p \gets p + d \pmod Q$ — covering both the `195`-pattern 2-accumulator carry-mixing core of `L1S0A3B2 C:AAAL` and the conditional-accumulator core of bicyclic `L1S0A2B3 G{LAA}`.
2. **A complete unary-orbit dichotomy from $p_0 = 0$**, plus **all-speed exclusions** for the triangular (`p ← p + y; y ← y + d`) and XOR-prefix (`p ← p ^ y; y ← y + d`) 2-register public orbits of `L1S0A3B2 C:AAAL`.
3. **An explicit carry-mixing separation witness** (`y ← y + x; z ← z ^ y`, 256/256 distinct nonlinear transfer maps on $w = 8, k = 8$) and the **concrete barrier catalog** explaining why each of the `11` remaining `OPEN` classes resists naive five-slot no-clock reductions.

No superlinear lower bound for unrestricted-cursor 3-SAT is claimed; the time lower bound applies to read-only programs of arbitrary size whose `LOAD` cursor follows a fixed-stride public scan.

---

## 1. Superlinear / quadratic time lower bound for $r$-accumulator mixing public scans

**Theorem 1.** *Fix any admissible width coefficient $D \ge 1$ ($Q = 2^w = \Theta_D(N^D)$) and any fixed read-only separate-operation RAM (`S = 0`) with arbitrarily many ALU and branch instructions, $r \ge 1$ mutable accumulator registers $y_1, \dots, y_r$ (updated by arbitrary mixtures of modular arithmetic, bitwise operations, shifts, rotations, comparisons, and data-dependent branches), and a public fixed-stride `LOAD` cursor $p \gets p + d \pmod Q$ ($d \ne 0$, with an optional bounded acyclic prologue and exit suffix). Any such program deciding ordinary comment-free ASCII DIMACS 3-CNF requires worst-case running time*
$$
T(N) = \Omega_{d,P}\!\left(\frac{N^{D+1}}{r \log^2 N}\right).
$$
*At standard logarithmic width $D = 1$ with fixed $r = O_P(1)$ (including the `195`-pattern 2-accumulator core of `L1S0A3B2 C:AAAL` and the conditional-branch accumulator core of `L1S0A2B3 G{LAA}`), this gives $T(N) = \Omega_P(N^2 / \log^2 N)$.*

*Proof.* On the two-zero-low-bits compulsory-read family, an even stride $d$ preserves $p \bmod 2$ and misses $\Theta(N/w)$ compulsory addresses; hence $d$ must be odd and the scan period is $L = Q = 2^w$. Use the contiguous-half two-party equality 3-CNF family of [equality-communication-for-five-slot-sat.md](equality-communication-for-five-slot-sat.md) with $k = \Theta(N / \log N)$ private bits per party (Alice holds the first contiguous interval of words, Bob holds its complement).

Simulate a bounded prologue jointly in $B_0 = O_P(w)$ bits (including any straddling word). Because $p$ moves by fixed displacement $d$ around $\mathbb Z_Q$ and no cell repeats within one lap of length $Q$, the owner of $p$ changes at most $C = 2|d| + 2$ times per lap. At each ownership handoff, the active owner transmits the $r$ accumulator words, the current cursor offset/phase, and control state — at most $B = r w + O_P(1)$ bits per crossing. Because memory is read-only (`S = 0`), no dirty memory cells ever need to be transmitted.

On a run taking $T$ steps ($P = \lceil T / Q \rceil$ laps, so $T \ge (P - 1) Q$), the total communication of the deterministic equality protocol is at most $B_0 + C P B$ bits. Since deterministic $k$-bit equality requires at least $k$ bits, `multi_accum_lap_lower_bound` and `multi_accum_time_lower_bound` in [MultiAccumulatorPublicScan.lean](../lean/MultiAccumulatorPublicScan.lean) give
$$
(k - B_0) Q \le (T + Q)(C B) \implies T = \Omega_{d,P}\!\left(\frac{k Q}{r w}\right) = \Omega_{d,P}\!\left(\frac{N^{D+1}}{r \log^2 N}\right). \qquad \square
$$

**Corollary 1 (Complete unary-orbit dichotomy from $p_0 = 0$).** *For every single unary ALU opcode $F(p)$ in the ISA starting from $p_0 = 0$ — multiplication (`unary_mul_from_zero`), logical/arithmetic right shift (`unary_shr_from_zero`), left shift (`unary_shl_from_zero`), rotations (fixing $0$), reverse subtraction (`unary_revSub_from_zero`, visiting only $\{0, c \bmod Q\}$), all 16 bitwise truth tables (`unary_bitwise_cube_eq`, $F^3 = F$, visiting $\le 2$ words), and comparisons ($\le 2$ words) — every non-translation opcode visits at most $2$ addresses and fails compulsory reads at every speed. Hence Theorem 1 covers **every** public unary-orbit cursor in `L1S0A3B2 C:AAAL` (all `1,375` public-unary triples out of `3,375`) and `L1S0A2B3 G{LAA}`.*

---

## 2. Explicit carry-mixing separation and `L1S0A3B2 C:AAAL` 2-register public orbits

Why does the no-clock transfer proof of [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md) stop at $r = 1$ accumulator while Theorem 1 still gives $\Omega_P(N^2 / \log^2 N)$ for every $r \ge 2$?

- **Carry-mixing separation witness (`y ← y + x; z ← z ^ y`):** For $r = 1$, every arithmetic update is affine mod $Q$ ($Q^2$ total transfer maps, $2w$ bits per run). For $r = 2$ mixing modular addition and XOR, the continuation transfer map $y_0 \mapsto z_{\mathrm{out}}(y_0) = \bigoplus_{t=1}^k (y_0 + P_t \bmod Q)$ accumulates nonlinear carry bits across all prefix sums $P_t$. Check 3 of [multi_accumulator_public_scan_audit.py](../audits/multi_accumulator_public_scan_audit.py) verifies at $w = 8, k = 8$ that all $2^8 = 256$ input strings induce **256 distinct nonlinear transfer maps** $y_0 \mapsto z_{\mathrm{out}}(y_0)$ — showing concretely why 1-lap summarization fails at unbounded laps.
- **Triangular public 2-register orbit (`p ← p + y; y ← y + d`, $d$ odd) + 1 accumulator `z` — excluded at EVERY speed ($D \ge 1$):**
  In [MultiAccumulatorPublicScan.lean](../lean/MultiAccumulatorPublicScan.lean), `tri_succ`, `triangular_inj_mod_pow2` (2-adic valuation proof), `triangular_reverse_symmetry`, and `triangular_period_2Q` prove that $T(t) = d \cdot \frac{t(t+1)}{2} \bmod 2^w$:
  1. is a **bijection** on $0 \le t < Q$;
  2. traverses the **exact reverse** order on $Q \le t < 2Q$ ($T(2Q - 1 - t) \equiv T(t) \pmod Q$); and
  3. has exact period $2Q$.
  Consequently, on the first-visit orbit-sorted equality partition of [one-accumulator-scan-without-a-clock.md](one-accumulator-scan-without-a-clock.md), the entire $2Q$-step period has **at most 2 ownership switches (4 runs: Alice forward, Bob forward, Bob reverse, Alice reverse)**! Exchanging $O(w^2)$ bits for those 4 runs defeats `p ← p + y; y ← y + d` with 1 accumulator at **every** speed ($D \ge 1$).
- **XOR-prefix public 2-register orbit (`p ← p ^ y; y ← y + d`, $d$ odd) — excluded at EVERY speed ($D \ge 1$):**
  By `xor_prefix_period8_mod4` and `xor_prefix_misses_2_mod4`, $(p, y) \mapsto (p \oplus y, y + d)$ has period $8$ modulo $4$ from $(0, 0)$ and **never visits $p \equiv 2 \pmod 4$**, missing $\Theta(N/w)$ compulsory addresses on the two-zero-low-bits base.

---

## 3. Concrete barrier catalog across all 11 remaining `OPEN` six-instruction classes

Systematic screening of all `11` remaining `OPEN` classes (`111,600` labeled graphs total) pinpoints an explicit six-instruction barrier gadget inside every remaining family:

| Remaining `OPEN` classes | Labeled graphs | Concrete 6-instruction barrier gadget | Current status / obstruction |
| --- | ---: | --- | --- |
| `L1S0A3B2 C:AAAL` (1) | 2,160 | `p ← p + 1; x ← M[p]; y ← y + x; z ← z ^ y` (and `p ← p ^ y; y ← p + 1` interleaving orbit) | Public-unary core requires $\Omega_P(N^{D+1}/\log^2 N)$ time (Theorem 1); carry-mixing breaks 1-lap transfer |
| `L1S2A1B2 {C:ALSS, C:ASLS}` (2) | 1,440 | `x ← M[p]; M[p] ← p; M[x] ← 1; p ← p + x` (1-bit-per-cell Langton's Ant / Collatz tape on $\mathbb Z_Q$) | Toggles every cell between `p` (doubles `2p`) and `1` (steps `+1`); visits all $Q$ cells |
| `L2S1A1B2 {C:ALLS, C:ALSL, C:ASLL}` (3) | 2,160 | (a) `x1 ← M[p]; x2 ← M[x1]; M[x1] ← 1; p ← p + 1` ($O(N)$ distinct-name equality solver); (b) `p ← p + d; M[x2] ← p; x1 ← M[p]; x2 ← M[x1]` ($|d| \ge 3$ 2-hop crossed scan) | (a) killed at every speed on bounded-alphabet table-indexing ($O(2^h)$ contexts); (b) injects private bits by Lap 5 for $|d| \ge 3$ |
| `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (3) | 2,160 | `p ← p + 1; y ← y + c; M[y] ← x; x ← M[p]` | Copies input into writable scratch tape |
| `L1S0A2B3 G{LAA}` (1) | 51,840 | `p ← p + 1; x ← M[p]; if y == x: y ← y + 1` (conditional breakpoint accumulator) | Public-scan core requires $\Omega_P(N^{D+1}/\log^2 N)$ time (Theorem 1); data-dependent guard creates $k$ piecewise breakpoints |
| `L1S1A1B3 G{LSA}` (1) | 51,840 | `p ← p + 1; x ← M[p]; if x == w_+: M[x] ← p` (conditional crossed scan) | Breaks unconditional-store erasure assumptions |

---

## 4. Verification and standard tests

- **Pure Lean 4.19.0 formalization:** [MultiAccumulatorPublicScan.lean](../lean/MultiAccumulatorPublicScan.lean) compiles with exit code `0`, zero `sorry`s, and zero warnings (`unary_mul_from_zero`, `unary_shr_from_zero`, `unary_shl_from_zero`, `unary_revSub_from_zero`, `unary_bitwise_cube_eq`, `tri_succ`, `triangular_reverse_symmetry`, `triangular_period_2Q`, `triangular_inj_mod_pow2`, `xor_prefix_period8_mod4`, `xor_prefix_misses_2_mod4`, `multi_accum_lap_lower_bound`, `multi_accum_time_lower_bound`).
- **Executable audit:** [multi_accumulator_public_scan_audit.py](../audits/multi_accumulator_public_scan_audit.py) passes all 5 checks: (1) TSV verification of the `11` remaining `OPEN` classes (`111,600` labeled); (2) exact classification of all `3,375` four-register `C:AAAL` triples; (3) carry-mixing separation witness (`256/256` distinct nonlinear transfer maps at $w = 8, k = 8$); (4) triangular orbit bijectivity/reverse-symmetry/$\le 2$-switch check and XOR-prefix mod-4 lockout across $w = 3..9$; (5) verification of the `L2S1A1B2 C:ALLS` $O(k)$ 4-bit equality gadget (256/256 pairs) and `L1S2A1B2 C:ALSS` Langton's Ant 1-bit tape machine (256/256 cells).
- **Standard tests:** Explicitly scoped to read-only fixed-stride public scans (Theorem 1) and specific `C:AAAL` 2-register public orbits; makes no claim of an unrestricted-RAM superlinear lower bound for 3-SAT.
