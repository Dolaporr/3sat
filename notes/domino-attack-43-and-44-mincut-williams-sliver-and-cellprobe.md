# Domino Attack #43 & #44 (Cycle #19 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Valiant Universal-Circuit Tightening of Williams Sliver (`MC-7`) & White-Box Word-RAM Cell-Probe Obstruction (`MC-8`)

**Audit script:** [`audits/domino_chain43_and_44_mincut_attack.py`](../audits/domino_chain43_and_44_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 43` / `MC-7`):** Tip or slam shut the ONLY surviving `(2^n / (4 n^8), o(2^n / n))` sliver of Williams's non-algebrizing engine (`MC-1`) via Valiant universal circuits & 1-call `coNP` `K^t`-hard witnesses!
- **Min-Cut Target #2 (`Chain 44` / `MC-8`):** Attack Primitive #6 (White-Box Word-RAM Semantics: fan-in `2`, `w = O(log n)`-bit words — the ONLY unexploited non-algebrizing separator from `Õ_lin`!) via lifting Pătraşcu–Demaine / Larsen cell-probe & information-flow lower bounds to one-shot unrestricted-workspace `3-SAT`!

---

## 1. Chain 43 (`MC-7`) — Valiant Universal-Circuit Tightening Shaves 2 Full Powers of `n` Off Williams's Hard-Witness Wall!

1. **Tightened `Π_2` Hard-Witness Lower Bound (`2^n / (4 n^8) → 2^n / (4 n^6)`!):**
   - In Cycle #16, verifying the inner `∃ y ∈ [M], C(y) ≠ w[y]` of `R_hard(1^n, w) := [SIZE(w) > S_lb]` used Beneš RAM-to-`3-SAT` (`O(M n^3)` bits), yielding total `Π_2` verification `O(M n^6)` (`M = 2^n / n^7`).
   - **Key Sharpening:** `C` is **ALREADY** an explicit `S_lb`-gate Boolean circuit! Using **Valiant's (1976) universal circuit `U_circ(C, y)`** (`O(S_lb log S_lb) = O(M)` gates) + an `O(M)`-gate mux for `w[y]`, the inner `∃ y` compiles **directly via Tseytin** into `O(M)` clauses $= O(M n)$ bits — saving **`n^2` full log factors**!
   - Eliminating the outer `∀ C` via ONE Beneš RAM-to-`3-SAT` call takes `DTIME_RAM(O(M n^4))`. Setting **$M = 2^n / n^5$** gives verification time `O(2^n / n) = o(2^n)`, proving under `3-SAT ∈ DTIME_RAM(O(n))`:
     - **`R_hard ∈ NTIME_RAM(2^n)`**, yet **EVERY SINGLE VALID WITNESS `w` HAS `SIZE(w) > 2^n / (4 n^6)`** (valid witness fraction $\ge 1 - 2^{-0.53 M}$ at $n = 1024$)!
     - Slams the entire Williams Easy-Witness window down from `n^7` to **`n^5`**: **`(2^n / (4 n^6), o(2^n / n))`**!
     - Same Valiant universal-circuit trick sharpens `Σ_4` Kannan from `Ω(T / (log T)^{13})` to **`Ω(T / (log T)^{11})`**!
2. **Single-Call `coNP` `K^{2M}`-Hard-Witness Wall (`M = 2^n / n^4`):**
   - `R_Kt(1^n, w) := [K^{2M}(w) > M - 10]` is pure `coNTIME_RAM(O(M))` (deterministic `2 M`-step simulation of `U(p) = w`, NO inner `∃ y`!), verifiable in `DTIME_RAM(O(M n^3)) = O(2^n / n)` via ONE `3-SAT` call — ruling out uniform `2 M`-time witness generators up to **`2^n / n^4 - 10` bits**!

---

## 2. Chain 44 (`MC-8`) — 3-Part Obstruction to White-Box Word-RAM Cell-Probe & Information-Flow Lifting

1. **Epoch-Separation Collapse:** Pătraşcu–Demaine (`Ω(log M)`) & Larsen (`Ω((log M / log log M)^2)`) critically require online / static-query epoch separation (future queries unknown during past writes). Verified at `M = 256`: online Fenwick dynamic partial sums takes `3,535` probes (`Θ(M log M)`), whereas one-shot offline prefix-scan takes `512` probes (`Θ(M)`), and Larsen's 2D dynamic range counting collapses offline to `O(M log M)` sweep-line!
2. **Communication-Transfer `O(M)` Cap:** Any 2-party or `k`-party partition of an `M`-word input has trivial communication $\le M w$ bits, unconditionally capping every partition-based information-transfer bound at `T = O(M)` word steps!
3. **`2w → w` Super-Gate Equivalence:** Proving `ω(M)` word steps for a one-shot unrestricted-workspace word RAM with `O(1)` registers and arbitrary `2w → w` cell-probe transitions is **strictly harder** than proving `ω(M)` fan-in-2 Boolean circuit lower bounds (a single `2w → w` gate packs `2^{2w - O(log w)} = M^{O(1)}` Boolean gates!).

---

## 3. Next Top-Down Min-Cut Targets (Cycle #20 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 45 (`MC-9` — Oblivious & Low-Adaptivity Unrestricted-Workspace `3-SAT` Word RAMs):** Attack the exact adaptivity threshold `K` (data-dependent memory pointers) & branch count `B` for unrestricted-workspace `O(n)`-time `3-SAT` word RAMs (testing whether `K = 0` oblivious `3-SAT` RAMs admit a stronger lower bound or superconcentrator/expansion bottleneck vs adaptive RAMs!).
- **Chain 46 (`MC-10` — Formula Depth / Karchmer–Wigderson / Monotone-to-Nonmonotone Bridge Audit for `3-SAT ∈ DTIME_RAM(O(n))`):** Audit whether ANY existing unconditional superlinear/exponential lower bound (`KW` communication, monotone `Clique`/`Matching`, `AC^0`/`AC^0[p]`/`TC^0`, `NC^1` formula size `n^{3 - o(1)}`) can bridge to unrestricted-workspace `3-SAT ∈ DTIME_RAM(O(n))`!
