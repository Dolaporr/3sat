# Attacking the `L1S1A1B3 G{LSA}` Conditional Crossed-Scan Barrier

**Date:** 30 November 2026  
**Lean proof:** [`lean/ConditionalCrossedScanAnalysis.lean`](../lean/ConditionalCrossedScanAnalysis.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/conditional_crossed_scan_audit.py`](../audits/conditional_crossed_scan_audit.py) (all 3 checks passed)  
**Scope:** The `216`-tuple `openConditionalCrossedScan` sub-barrier of `L1S1A1B3 G{LSA}` (`51,840` labeled graphs), where a public-stride cursor `p ← p + d` runs alongside a single-load `x ← M[p]` and a **branch-guarded crossed store** `if cond(p, x): M[x] ← p`.

---

## 1. Summary of Results

In [`notes/bicyclic-writable-glsa-classification.md`](bicyclic-writable-glsa-classification.md), the `26,244` distinct-register configurations of `L1S1A1B3 G{LSA}` reduced to:
- `20,484` closed at every speed ($D \ge 1$),
- `864` quadratic-bounded ($\Omega_{d,P}(N^{D+1}/\log^2 N)$),
- `216` **conditional crossed-scan** configurations (`p ← p + d; x ← M[p]; if cond(p, x): M[x] ← p` or shifted `if cond(p, x): M[x] ← p; x ← M[p]`),
- `4,680` adaptive bicyclic writable configurations.

Here we attack the `216`-tuple conditional crossed-scan sub-barrier directly and prove:

1. **Unshifted conditional crossed scan — omniscient-oracle quadratic lower bound (`100%` of unshifted orderings):**  
   Even if an **omniscient oracle** decides at every step $t$ whether `S: M[x] ← p` executes or is skipped, the exact undirected-edge invariant
   $$\mathrm{EdgeInv}(M_0, M) \iff \forall a,\; M[a] = M_0[a] \;\lor\; M_0[M[a]] = a$$
   holds forever (`oracle_unshifted_edgeInv_step`, `oracle_unshifted_edgeInv_run`). Consequently, **every address $a \notin H = \mathrm{Im}(M_0)$ satisfies $M_t[a] = M_0[a]$ forever** (`oracle_unshifted_outside_image_preserved`). Total dirty memory is permanently capped at $\le |H| = h + 1 = O_P(1)$ cells regardless of the branch predicate `cond(p, x)`, yielding an **unconditional quadratic time lower bound** (`unshifted_cond_crossed_quadratic_bound`):
   $$T(N) = \Omega_{d,P}\!\left(\frac{N^{D+1}}{\log^2 N}\right) \qquad \left(\Omega_P\!\left(\frac{N^2}{\log^2 N}\right) \text{ at } D = 1\right).$$

2. **Shifted conditional crossed scan with single-word guard `cond(x, c)` — full dichotomy (`6 / 6` comparison opcodes):**  
   For every single-word comparison opcode $\mathrm{op} \in \{\mathtt{==}, \mathtt{!=}, \mathtt{<}, \mathtt{<=}, \mathtt{>}, \mathtt{>=}\}$ against a fixed program constant $c$, the predicate $\mathrm{evalCmp}(\mathrm{op}, x, c)$ is **100% constant** for all $x > c$ (`cmp_const_constant_above_c`):
   - **False above $c$ ($\mathrm{op} \in \{\mathtt{==}, \mathtt{<}, \mathtt{<=}\}$):** No address $a > c$ is **ever** written across any cursor trace or initial memory (`shifted_cond_false_never_writes_above_c`). Total dirty memory is permanently confined to the constant set $[0, c]$ of size $c + 1 = O_P(1)$, giving an unconditional $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time lower bound in general — and when file words are encoded strictly above $c$, only `x = 0` ever triggers `M[0] ← p`, closing it at **every speed ($D \ge 1$)** on zero-padded inputs with public header `M[0]`.
   - **True above $c$ ($\mathrm{op} \in \{\mathtt{!=}, \mathtt{>}, \mathtt{>=}\}$):** Placing private-site marker indices $i > c$ and file words $> c$ guarantees the guard fires **unconditionally** whenever `x_old = i`, executing `M[i] ← B_i + d` (`shifted_cond_true_erases_marker`) and preserving the shifted marker-erasure closure at every speed $D \ge 1$.

3. **Exact residual open slice inside the `216` conditional crossed scans:**  
   Only **shifted** conditional crossed scans whose branch guard depends on the cursor `p` (i.e. `cond(p, c)` or `cond(p, x)`) — where the guard can suppress marker erasure at `p = B_i` while still firing elsewhere on the file — remain open.

---

## 2. Lean 4 Theorem Map (`lean/ConditionalCrossedScanAnalysis.lean`)

| Theorem | Formal Statement Summary |
| :--- | :--- |
| `oracle_unshifted_edgeInv_step` | `EdgeInv M0 M → EdgeInv M0 (stepOracleUnshifted p b M)` for arbitrary oracle bit `b : Bool`. |
| `oracle_unshifted_edgeInv_run` | Inductive preservation of `EdgeInv` over arbitrary `(p, doStore)` traces `tr`. |
| `oracle_unshifted_outside_image_preserved` | `∀ a, (∀ b, M0 b ≠ a) → runOracleUnshifted tr M0 a = M0 a` (`\|dirty\| ≤ \|H\| = O_P(1)` forever). |
| `unshifted_cond_crossed_quadratic_bound` | `(k - B0) * Q ≤ (T + Q) * (C * ((H1 + 2) * w + c0))` — unconditional $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time bound. |
| `cmp_const_constant_above_c` | `c < x → evalCmp op x c = cmpValAboveC op` for all 6 comparison opcodes. |
| `shifted_cond_false_never_writes_above_c` | For `op ∈ {==, <, <=}`, `∀ a > c, (runShiftedCond op c ps M0 0).1 a = M0 a` (`\|dirty\| ≤ c + 1` forever). |
| `shifted_cond_true_erases_marker` | For `op ∈ {!=, >, >=}` and `i > c`, `(stepShiftedCond op c BiNext M i).1 i = BiNext`. |

---

## 3. Audit Verification (`audits/conditional_crossed_scan_audit.py`)

Running `python3 audits/conditional_crossed_scan_audit.py` verifies all three components empirically:
1. **Check 1 (Omniscient-oracle unshifted `EdgeInv`):** Over `50` independent trials × `1,000` random `(p, do_store)` steps (`50,000` steps total) at $Q = 256, L = 32, |H| = 5$, every cell satisfies `EdgeInv` and zero cells outside $H$ are ever modified.
2. **Check 2 (Shifted `cond(x, c)` with `op ∈ {==, <, <=}`):** Across `5` full stride-3 laps at $Q = 256, c = 15$ with arbitrary initial memory `M0`, zero addresses in `[c + 1, Q)` are ever modified.
3. **Check 3 (Shifted `cond(x, c)` with `op ∈ {!=, >, >=}`):** Across strides $d \in \{1, 3, 5, -1, -3\}$ at $Q = 256, c = 10, i = 25 > c$, marker `M[B_i] = i` unconditionally triggers erasure `M[i] ← (B_i + d) % Q`.

---

## 4. Relation to Unrestricted 3-SAT

These bounds apply strictly to the `L1S1A1B3 G{LSA}` six-instruction conditional crossed-scan slice (and arbitrary-size machines obeying the unshifted `EdgeInv` or constant-above-$c$ guard invariants). They do **not** establish an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT.
