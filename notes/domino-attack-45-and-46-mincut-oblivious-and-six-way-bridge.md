# Domino Attack #45 & #46 (Cycle #20 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Oblivious / Low-Adaptivity `3-SAT` RAMs (`MC-9`) & Complete 6-Way Unconditional Lower-Bound Bridge Audit (`MC-10`)

**Audit script:** [`audits/domino_chain45_and_46_mincut_attack.py`](../audits/domino_chain45_and_46_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 45` / `MC-9`):** Attack unrestricted-workspace `O(n)`-time `3-SAT` word RAMs with `K = 0` (oblivious memory accesses) or `K = o(n / log² n)` adaptive pointers — testing whether eliminating Beneš breaks `O_lin` or yields a direct superlinear lower bound!
- **Min-Cut Target #2 (`Chain 46` / `MC-10`):** Audit ALL 6 families of **actually proved** unconditional superlinear/exponential lower bounds (`AC^0`, Monotone `Clique`, De Morgan/`KW`, Branching Programs, Arithmetic/`LST`, `3.1 n` Gate Elimination) for ANY live bridge to unrestricted-workspace `3-SAT ∈ DTIME_RAM(O(n))`!

---

## 1. Chain 45 (`MC-9`) — Oblivious & Low-Adaptivity Unrestricted-Workspace `3-SAT` Word RAMs

1. **Exact Adaptivity-to-Circuit Trade-Off:** An unrestricted-workspace `O(n)`-time word RAM with `K` adaptive pointers compiles to `O(n log² n + K log⁴ K)` Boolean gates (`K = 0` eliminates Beneš, shaving `log² n` — e.g. `4096×` at `n = 2^{64}`!).
2. **Adaptive vs Oblivious Gap on `F(A, B)` (`1:1` `3-CNF` Element Distinctness):**
   - Verified with `0` mismatches at `M = 32, 128, 512`: adaptive hashing (`K = M`) solves `F(A, B)` in `0.51 M` word ops (`263` ops at `M = 512`), whereas oblivious (`K = 0`) Batcher bitonic sorting takes `23.50 M` ops (`12,031` ops; AKS takes `O(M log M)`). No `O(M)` oblivious algorithm is known — an `O(M)` oblivious `F(A, B)` RAM using `O(log M)`-gate word ops would yield `O(N)` linear-size Boolean circuits for `F(A, B)`!
3. **Oblivious `O_lin` Obstruction & Oblivious Williams Tightening:**
   - **Does `K = 0` break `O_lin`?** **NO!** `O_lin` STILL solves `3-SAT^{O_lin}` in `O(n)` steps on a **`K = 0` OBLIVIOUS oracle RAM** (issuing the oracle query at fixed step `t = n + 1`), so obliviousness alone does NOT escape algebrization!
   - On oblivious `NTIME_obliv(2^n)` (`O(2^n n^2)` `3-SAT` via Pippenger–Fischer), Valiant's `U_circ` tightens our `Π_2` Hard-Witness Wall one more log to **`SIZE(w) > 2^n / (4 n^5)`**!

---

## 2. Chain 46 (`MC-10`) — Complete 6-Way Disconnection Theorem for ALL Known Unconditional Lower-Bound Engines

| Proved Unconditional Lower-Bound Engine | Best Known Bound | Exact Disconnection from Unrestricted-Workspace `3-SAT ∈ DTIME_RAM(O(n))` |
| :--- | :--- | :--- |
| 1. `AC^0` / `AC^0[p]` (Håstad / Razborov–Smolensky) | `2^{Ω(n^{1/(2d)})}` | **DEPTH:** `3-SAT ∈ O(n)` yields depth `Θ(n)` (not `O(1)`). |
| 2. Monotone Circuits (Razborov / Alon–Boppana) | `2^{Ω(n^{1/3})}` | **NEGATION:** Tardos (1988) exponential monotone-vs-nonmonotone gap. |
| 3. De Morgan Formulas / `KW` Comm (Håstad / Tal) | `Ω(n^{3 - o(1)})` | **DEPTH:** `SIZE(O(n log⁴ n))` has depth `Θ(n)` (Valiant depth-reduction cuts `Ω(n log⁴ n / log log n) ≫ n` wires!). |
| 4. Branching Programs (Ajtai / BSSV) | `Ω(M √(log M))` | **SPACE:** Unrestricted workspace `S = Ω(N)` escapes the `S ≤ ε N` width cap. |
| 5. Arithmetic Formulas / Const-Depth (`Raz` / `LST`) | `n^{Ω(log n)}` | **MODEL & DEPTH:** Boolean depth-`Θ(n)` circuits, not constant-depth/multilinear arithmetic. |
| 6. General `B_2` Gate Elimination (Li–Yang 2022) | `3.1 n` | **SATURATION:** `O(1)` gates/variable = `O(n)` ceiling (`85.0%` survive fixing `n/2` inputs on `n log₂ n` butterfly, Attack #19). |

**Verdict:** **ZERO** of the 6 known unconditional superlinear/exponential lower-bound engines bridge to unrestricted-workspace `3-SAT ∈ DTIME_RAM(O(n))`.

---

## 3. Next Top-Down Min-Cut Targets (Cycle #21 — Load-Bearing Pure Lean 4 Kernel Verification + `MC-11`!)
- **Load-Bearing Pure Lean 4 Verification (`lean/DominoMinCutObstructions.lean`):** Kernel-verify the exact, brand-new load-bearing unrestricted-workspace Min-Cut obstructions discovered in Cycles #16–#20 (`mc5_fano_packing_query_lower_bound`, `mc7_hard_witness_existence_counting`, `mc1_shannon_lupanov_exact_cancellation`, and `mc6_multi_output_span_bound`) with zero imports, zero `sorry`, zero warnings!
- **Chain 47 (`MC-11` — `MA` / `AM` / `BQP` / `QMA` Speedup vs `O_lin` & Exact Necessary Conditions for Any Future Proof of `3-SAT ∉ DTIME_RAM(O(n))`!):** Audit whether quantum (`BQP`/`QMA`) or interactive (`MA`/`AM`) uniform speedup breaks `Õ_lin` on `3-SAT` and distill the complete necessary-condition theorem across ALL 47 chains!
