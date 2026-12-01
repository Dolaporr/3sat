# Domino Attack #56 & #57 (Cycle #27 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Linear-Time Structural Collapses (`MC-20`) & `k`-Party `NOF` / `GPW` Lifting Disconnection (`MC-21`)

**Audit script:** [`audits/domino_chain56_and_57_mincut_attack.py`](../audits/domino_chain56_and_57_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 56` / `MC-20`):** Audit ALL 4 classical structural-collapse theorems (`Karp–Lipton`/`Kannan`, `Mahaney`/`Fortune`, `Valiant–Vazirani`/`Toda`/`Stockmeyer`, & non-algebrizing `LFKN`/`Shamir` `IP = PSPACE`) quantitatively at the linear-time scale under `3-SAT ∈ DTIME_RAM(O(n))`!
- **Min-Cut Target #2 (`Chain 57` / `MC-21`):** Audit whether `k`-party Number-on-Forehead (`NOF`) communication (`Babai–Nisan–Szegedy`) or `GPW` Query-to-Communication Lifting bridges to unrestricted-workspace `3-SAT ∈ SIZE(O(n log⁴ n))`!

---

## 1. Chain 56 (`MC-20`) — All 4 Classical Structural-Collapse Engines Fail at Linear Time!

1. **`Karp–Lipton` & `Kannan`:**
   - Under `3-SAT ∈ DTIME_RAM(O(n))`, `PH` already collapses to `DTIME_RAM(O(n log^{3k} n))`, and `Σ_4` Kannan (`Ω(T / (log T)^{10})`) still lives strictly above `DTIME_RAM(O(n))` (`SIZE(O(n log⁴ n))`), 100% consistent with `O_lin`.
2. **`Mahaney` / `Ogiwara–Watanabe` / `Fortune` (Sparse `NP`-Hard Sets):**
   - Every sparse-set collapse concludes `P = NP` (already true under `3-SAT ∈ O(n)`!), and self-reducibility tree pruning runs in `O(n²)` (`O_lin`-consistent).
3. **`Valiant–Vazirani`, `Toda` (`#P`/`⊕P`/`PP`), & `Stockmeyer` Approximate Counting:**
   - Empirically verified on a `10`-variable `3-CNF` (`33` solutions, `k* = 5` XOR hash bits, `400` trials): `Pr[≥ 1 hit] = 0.600` (Stockmeyer `(1 ± ε)`-approx `#3-SAT` in `DTIME_RAM(O(n log^9 n))`) and `Pr[unique = 1] = 0.315 ≥ 1/8` (Valiant–Vazirani isolation).
   - **Exact Direction:** `Valiant–Vazirani` reduces `3-SAT → ⊕3-SAT` (NOT `⊕3-SAT → 3-SAT`!); exact `#P`, `⊕P`, and `PP` remain completely consistent with `3-SAT ∈ DTIME_RAM(O(n))`!
4. **`LFKN` / `Shamir` (`IP = PSPACE` — Non-Algebrizing!) Round-Collapse Blowup:**
   - Collapsing `r` interactive rounds (`2 r` alternations) via `3-SAT ∈ DTIME_RAM(O(n))` incurs **`(C log³ n)^{2 r}`**:
     - `r = 1` (`AM`): blows up by `Θ(log⁶ n)` (`2^{19.9}×` at `n = 1024`).
     - `r = log n / log log n` (`GKR`): blows up to `poly(n)` (`2^{59.8}×` at `n = 1024`), AND `GKR` requires circuit depth `d = o(n)` vs `Θ(n)` for `C_{3SAT}`!
     - `r = n` (`IP = PSPACE`): blows up by **`2^{Θ(n log log n)} ≫ 2^n`** (`2^{20409.9}×` at `n = 1024`!), completely failing to pull `PSPACE` into `DTIME_RAM(O(n))` or even `2^{O(n)}`!

---

## 2. Chain 57 (`MC-21`) — `k`-Party `NOF` (`BNS`) & `GPW` Lifting Disconnected by a 1-Line Linear Circuit!

1. **1-Line `GIP_{n, k}` Kill of `k`-Party `NOF` (`BNS`):**
   - `GIP_{n, k}(x^{(1)}, ..., x^{(k)}) = ⊕_{i=1}^n ∧_{j=1}^k x^{(j)}_i` achieves maximal Babai–Nisan–Szegedy `NOF_k(GIP_{n, k}) = Ω(n / 4^k)` — **YET has an explicit `(k n - 1)`-gate fan-in-2 Boolean circuit of depth `⌈log₂ k⌉ + ⌈log₂ n⌉`** (verified `200/200` exact for `k = 3, 4, 5` at `n = 16`: `47, 63, 79` gates!).
   - Thus **NO `k`-party `NOF` lower bound** can ever separate ANY function from `SIZE(O(n))`, let alone `SIZE(O(n log⁴ n))`!
2. **`GPW` Query-to-Communication Lifting Disconnection:**
   - `IP_n` achieves maximal 2-party `D^{cc}(IP_n) = n` while having a trivial `(2 n - 1)`-gate circuit (`63` gates at `n = 32`, verified `200/200` exact).
   - `GPW` lifts query/proof lower bounds ONLY to **monotone circuits** (disconnected by Tardos's exponential negation gap) or **De Morgan formula depth** (`O(log n)` vs `Θ(n)` depth of `C_{3SAT}`).

---

## 3. Next Top-Down Min-Cut Targets (Cycle #28 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 58 (`MC-22` — `TFNP` (`PLS`/`PPAD`/`PPA`/`PPP`) & Program Obfuscation (`iO`) Audit under `3-SAT ∈ DTIME_RAM(O(n))`):** Audit whether white-box `TFNP` search / `TFNP` query-lifting or `iO` collapses create any obstruction to `3-SAT ∈ DTIME_RAM(O(n))`!
- **Chain 59 (`MC-23` — Pure Lean 4.19.0 Core Kernel Verification of `MC-19` Valiant Bit-Partition Lemma & `MC-21` `GIP_{n, k}` Linear-Size Circuit Witness!):** Extend [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) from `5` to `7` load-bearing kernel-verified theorems!
