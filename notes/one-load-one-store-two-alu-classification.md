# Exhaustive classification of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}`: all-time exclusion of the scratch-tape input copier and $\Omega_P(N^{D+1}/\log^2 N)$ local-store tape bounds

This note analyzes all three writable two-ALU single-cycle `OPEN` classes `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`2,160` labeled graphs total) and establishes two clean separations:
1. **All-time exclusion of the scratch-tape input copier (`p ← F_1(p, y); y ← F_2(p, y); M[y] ← x; x ← M[p]`):** Previously listed as the canonical barrier gadget of `L1S1A2B2` in [multi-accumulator-public-scans-and-eleven-open-barriers.md](multi-accumulator-public-scans-and-eleven-open-barriers.md), the entire public-`(p, y)` copier family (`1,176` distinct-register support tuples across every stride pair `(d_1, d_2)` and both `L/S` orders!) is **completely excluded at every speed ($D \ge 1$)** via an exact **1-origin copy-propagation invariant** + first-principles 2-bit XOR decision impossibility.
2. **Superlinear $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time lower bound (quadratic $\Omega_P(N^2/\log^2 N)$ at $D = 1$) for local-store accumulator tape machines (`p ← p + d; x ← M[p]; y ← G(y, x); M[p] ← v_S` or `M[c] ← v_S`):** Because every write targets only the active owner's local cursor address `p` (or fixed scratch `c`), **zero** non-local dirty cells cross the two-party cut at ownership handoffs, extending Theorem 1 of [multi-accumulator-public-scans-and-eleven-open-barriers.md](multi-accumulator-public-scans-and-eleven-open-barriers.md) from read-only (`S = 0`) to local-store writable RAMs (including the prefix-sum tape machine `M[p] ← y`).

---

## 1. Exact 1-origin copy-propagation invariant & 2-bit XOR impossibility

Whenever `(p_t, y_t)` evolves independently of memory `x` and `S` writes either a public value (`p_t, y_t, c`) or copies `x` into a public address `a_S ∈ {p_t, y_t, c}` (in either `L → S` or `S → L` order), `one_origin_copy_step` and `one_origin_copy_run` in [OneLoadOneStoreTwoAluAnalysis.lean](../lean/OneLoadOneStoreTwoAluAnalysis.lean) prove that for every step $t \ge 0$ there is a **100% public** symbolic memory $T_t : \mathbb N \to \mathrm{CellTag}$ (each entry either `.pub v` or `.orig idx`) such that for **every** initial memory $M_0$,
$$
M_t[a] = \mathrm{evalTag}(M_0, T_t(a)) \quad \forall a, \qquad x_t = \mathrm{evalTag}(M_0, tx_t).
$$
Consequently, on any 2-bit XOR family with private sites $s_0 \ne s_1$, at **every** step $t \ge 0$ forever, the live register tuple `(p_t, y_t, x_t)` depends on **at most one** of `(b_0, b_1)`. `two_bit_single_site_cannot_xor` proves from first principles that no deterministic earliest-exit decision sequence whose step-$t$ verdict depends on at most one of `(b_0, b_1)` can compute `b_0 ⊕ b_1` at any time horizon $n$ — excluding all `1,176` public-`(p, y)` copier/public-write tuples at **every** speed ($D \ge 1$).

---

## 2. Local-store accumulator tape bound & exhaustive `14,400`-tuple map

For arbitrary-size public-stride scans (`p ← p + d`, $d$ odd) with $r$ accumulators and $s_c$ fixed scratch cells where every store writes only to the active party's local address `p` or to those $s_c$ fixed scratch cells, each of the $C = O(|d|)$ ownership handoffs per lap sends only $B = (r + s_c + 2)w + c_0$ bits (zero non-local dirty cells). `local_store_accum_time_lower_bound` proves
$$
(k - B_0) Q \le (T + Q)(C B) \implies T(N) = \Omega_{d,P}\!\left(\frac{N^{D+1}}{(r + s_c)\log^2 N}\right),
$$
yielding $\Omega_P(N^2 / \log^2 N)$ at $D = 1$ for the prefix-sum tape machine `p ← p + 1; x ← M[p]; y ← y + x; M[p] ← y`.

`l1s1a2_all_classified` exhaustively partitions all $4^3 \times 15 \times 15 = 14{,}400$ distinct-register `(a_L, a_S, v_S, s_p, s_y)` configurations (`0` uncovered):

| Classification tag | Tuples | Status / bound |
| --- | ---: | --- |
| `noCursorLoadDead` (`a_L = c`) | 3,600 | Closed ($D \ge 1$, reads $\le 1$ cell) |
| `public1OriginClosed` (public `p, y`, `a_S ∈ {p, y, c}`) | 1,176 | **Closed ($D \ge 1$, 1-origin + 2-bit XOR — kills all scratch-tape copiers!)** |
| `publicRawStoreClosed` (public `p, y`, `a_S = x`) | 392 | Closed ($D \ge 1$, shifted crossed scan / bounded alphabet) |
| `publicScanLocalStoreQuad` (public `p`, accum `y`, `a_S ∈ {p, c}`) | 384 | **$\Omega_{d,P}(N^{D+1}/\log^2 N)$ time (quadratic at $D = 1$)** |
| `openPublicScanNonLocalStore` (public `p`, accum `y`, `a_S ∈ {y, x}`) | 384 | **True barrier A:** non-local accumulator store `M[y] ← p` / `M[x] ← y` |
| `openAdaptiveCursorStore` (adaptive cursor `p` + store) | 8,464 | **True barrier B:** writable standard map / adaptive store |

---

## 3. Verification and standard tests

- **Lean 4.19.0:** [OneLoadOneStoreTwoAluAnalysis.lean](../lean/OneLoadOneStoreTwoAluAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`one_origin_copy_step`, `one_origin_copy_run`, `two_bit_single_site_cannot_xor`, `local_store_accum_time_lower_bound`, `l1s1a2_all_classified`).
- **Audit:** [one_load_one_store_two_alu_audit.py](../audits/one_load_one_store_two_alu_audit.py) passes all 4 checks.
- **Standard tests:** Explicitly scoped to `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}`; leaves the non-local accumulator-store (`384`) and adaptive-cursor-store (`8,464`) barriers explicitly open (six-instruction map remains at `1,008/0/11`).
