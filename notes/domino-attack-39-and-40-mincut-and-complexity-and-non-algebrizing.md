# Domino Attack #39 & #40 (Cycle #17 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): `AND`-Gate / Multiplicative Complexity on Dense Inverse `3-SAT` (`MC-3`) & Full Non-Algebrizing Primitive Audit (`MC-4`)

**Audit script:** [`audits/domino_chain39_and_40_mincut_attack.py`](../audits/domino_chain39_and_40_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 39` / `MC-3`):** Prove `μ_AND(f) = ω(M log⁵ M)` (or break `> 3 N` via non-gate-elimination algebraic/differential-rank methods!) on an explicit `O(M)`-clause `3-SAT` subfamily — specifically Cycle #12's dense inverse bilinear form `f_G` (`3-SAT ∈ DTIME_RAM(O(n)) ⇒ μ_AND(f_G) ≤ O(M log⁵ M)` with unrestricted workspace!).
- **Min-Cut Target #2 (`Chain 40` / `MC-4`):** Systematically audit ALL 6 known non-algebrizing primitives against our calibrated `O_lin` / `Õ_lin` oracle to identify what concretely separates real `3-SAT` word RAMs from `Õ_lin` and test whether ANY spawns a live unrestricted-workspace chain!

---

## 1. Chain 39 (`MC-3`) — `AND`-Gate / Multiplicative Complexity on Dense Inverse `3-SAT` `f_G`

1. **Sharp Structural Separation (Fixed-`A` vs DAG vs Cyclic Expander Variable-`A`):**
   - **Fixed `A`:** $c^\top A^{-1} b \bmod 2$ has exact multiplicative complexity $\mu_{\mathrm{AND}} = M$ (`u = A^{-1} b` is linear ⇒ `0` `AND` gates!).
   - **Variable `A` on a DAG `G` (`I + E(e)` unit lower-triangular):** Forward substitution computes $x = (I + E(e))^{-1} b$ in $\le 3 M$ `AND` gates ⇒ $\mu_{\mathrm{AND}} \le 4 M$!
   - **Variable `A` on a CYCLIC `3`-regular expander `G` (`tw(G) = Ω(M)`):**
     $$f_G(e, b, c) := \bigl[\exists x \in \mathbb{F}_2^M,\ (I + E(e)) x = b \ \wedge\ c^\top x = 0\bigr]$$
     encodes in **`24 M` `3-SAT` clauses on `5 M` input bits** (`N = O(M log M)` bits) and has **NO known `o(M^2)` `AND`-gate circuit** (Wiedemann uses `O(M^2)` `AND` gates!), whereas `3-SAT ∈ DTIME_RAM(O(n))` forces **`μ_AND(f_G) ≤ O(M log^5 M)`**!
2. **Exact Small-`M` `𝔽_2` ANF Separation (Cyclic vs DAG):**
   - `DAG (M=3, 3 edges, N=9)`: ANF degree `4/9 (0.444 N)`, **`8` monomials**.
   - `Cyclic (M=3, 3-cycle, N=9)`: ANF degree **`7/9 (0.778 N)`**, **`28` monomials (`3.5×`)**.
   - `Cyclic (M=3, 4 edges, N=10)`: ANF degree **`8/10 (0.800 N)`**, **`58` monomials**.
   - `Cyclic (M=4, 4-cycle, N=12)`: ANF degree **`8/12 (0.667 N)`**, **`57` monomials**.
3. **Universal `N - 1` Ceiling Theorem Across ALL 4 Known Non-Gate-Elimination `μ_AND` Methods:**
   - **(a) Degree bound (Schnorr / Boyar–Peralta–Find):** $\mu_{\mathrm{AND}}(f) \ge \deg(f) - 1 \le N - 1$ (verified empirically for $k = 1..5$ `AND` gates: max ANF deg $= k + 1$).
   - **(b) Affine-subspace codimension bound:** Fixing at most $k$ linear equations kills all $k$ `AND` gates (making $f$ affine on a codimension-$\le k$ subspace); since EVERY Boolean function is affine on any 1-dimensional line (codimension $N - 1$), this caps at $\le N - 1$!
   - **(c) Quadratic rank & (d) Algebraic immunity:** Both cap at $\le N / 2$.
   - **(e) Natural Proofs:** $O(N \log N)$-gate PRFs have $\mu_{\mathrm{AND}} \le O(N \log N)$, blocking `P`-natural lower bounds above $O(N \log N)$ (unless we **exploit `3-SAT ∈ O(n)` itself to break PRFs** → `MC-5`!).

---

## 2. Chain 40 (`MC-4`) — Complete Audit of ALL 6 Non-Algebrizing Primitives vs `O_lin` / `Õ_lin`

| Non-Algebrizing Primitive | vs Algebrization | Exact Verdict vs Unrestricted-Workspace `3-SAT ∈ DTIME_RAM(O(n))` |
| :--- | :--- | :--- |
| 1. `IP = PSPACE` / Sumcheck | **ALGEBRIZES** | Killed by `Õ_lin` + Trace-Oracle Wall `W(r)` (Attack #15). |
| 2. `MIP = NEXP` / `PCP = NP` | **ALGEBRIZES** | Killed by `Õ_lin` + Li–Li `V = Ω(T log² T)` PCPP barrier (Attack #22). |
| 3. Williams `Circuit-SAT` Engine | **NON-ALGEBRIZING** | Squeezed to `(2^n/(4 n^8), o(2^n/n))` by Shannon–Lupanov + `Π_2` Hard-Witness Wall (Attack #37). |
| 4. `GCT` / `VP ≠ VNP` | **NON-ALGEBRIZING** | Broken downstream link from Boolean `3-SAT ∈ O(n)` (Attack #24). |
| 5. Meta-Complexity (`MKtP`/`K^t`/`Avoid`) | **NON-ALGEBRIZING** | Consistent with `P = NP` & `3-SAT ∈ O(n)` (no OWFs; Attack #21). |
| 6. White-Box Word-RAM / Circuit Semantics | **NON-ALGEBRIZING (LIVE)** | **ONLY unexploited separator from `Õ_lin`!** Kleene fixed-point self-application of `S` on `F_{D_S}` loses by exact Beneš `Θ(log³ n)` factor (`4096×` at `n=2^{16}`, `2.1×10^6×` at `n=2^{128}`). |

---

## 3. Next Top-Down Min-Cut Targets (Cycle #18 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 41 (`MC-5` — Razborov–Rudich Reversal / Self-Destructing Non-Natural Loop via `3-SAT ∈ DTIME_RAM(O(n))`):** Under `3-SAT ∈ DTIME_RAM(O(n))`, `P = NP` kills ALL PRFs and gives a concrete `O(S log S)` circuit-minimization (`MCSP`) / `CAPP` / `Avoid` engine — audit whether **CIKK (2016) / Oliveira–Santhanam (2018) / Chen–Kabanets–Kolokolova–Shaltiel–Zuckerman** learning-to-lower-bounds reversal yields a self-destructing contradiction with `3-SAT ∈ DTIME_RAM(O(n))`!
- **Chain 42 (`MC-6` — Direct-Sum / Multi-Instance `3-SAT^k` & Batch `AND`-Gate / Linear-Algebraic Complexity Beyond `N - 1`):** Since single-output `μ_AND` methods cap at `N - 1`, attack **MULTI-OUTPUT** `3-SAT` / `f_G(e, b, c_1..c_K)` (`K` outputs simultaneously, where single-output `N - 1` barriers BREAK — e.g. `K` outputs can have `μ_AND > N` cleanly!) vs `DTIME_RAM(O(n))` batching!
