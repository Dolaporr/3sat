# Domino Attack #37 & #38 (Cycle #16 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Williams Engine `Π_2` Hard-Witness Wall (`MC-1`) & `Perm(A, B)` Win-Win Fork (`MC-2`)

**Audit script:** [`audits/domino_chain37_and_38_mincut_attack.py`](../audits/domino_chain37_and_38_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 37` / `MC-1`):** Shave the `n^4 = (log T)^4` gap in Williams's non-algebrizing `Circuit-SAT` engine under `3-SAT ∈ DTIME_RAM(O(n))` to force `NTIME_RAM(2^n) ⊆ NTIME_RAM(o(2^n))` (`⇒ 3-SAT ∉ DTIME_RAM(O(n))` with unrestricted workspace!).
- **Min-Cut Target #2 (`Chain 38` / `MC-2`):** `Perm(A, B)` win-win fork — either beat Beneš's `O(T log² T)` gates for NP witness circuits (cutting `n^4 → n^2` in `MC-1`), OR prove `ω(N)` / `> 3.1 N` Boolean circuit gates on `Perm(A, B)` (cracking Archetype B's `3.1 N` gate barrier!).

---

## 1. Chain 37 (`MC-1`) — Two Exact Obstructions Pinning Down Williams's Non-Algebrizing Engine (`Domino W`)

Under `3-SAT ∈ DTIME_RAM(O(n))`, `Circuit-SAT` on `S`-gate general circuits is solvable in `O(S log S)` word-RAM steps, and `NTIME_RAM(2^n) ⊆ DTIME_RAM(O(2^n n^3)) ⊆ SIZE(O(2^n n^4))`. Attacking every variant of Williams's engine yields **two sharp exact obstructions**:

1. **Exact Shannon–Lupanov Cancellation (Bit-Clock AND Word-Clock):**
   For ANY `M`-bit PCP witness `π ∈ {0, 1}^M` (even an ideal `M = O(2^n)`-bit linear PCP with ZERO Beneš or Dinur log blowup!), Lupanov's circuit has size $S_{\mathrm{Lup}}(M) = M / \log_2 M$, whose description length and `O(S log S)` `Circuit-SAT` verification cost cancel **identically**:
   $$S_{\mathrm{Lup}}(M) \cdot \log_2 S_{\mathrm{Lup}}(M) = \Theta(M) = \Theta(2^n).$$
   (Verified at `n = 1024`: ratio `0.9902` for ideal `M = 2^n`, and `1.14×10^{18} = Ω(n^6)` for Beneš+Dinur `M = 2^n n^6`.) In word-clock, a `2^n`-word-step witness has `M = 2^n n` bits ⇒ `S_Lup = 2^n` gates ⇒ `O(2^n)` word steps — identical cancellation!
2. **NEW `Π_2` Hard-Witness Lower Bound (Under `3-SAT ∈ DTIME_RAM(O(n))`):**
   Define the relation `R_hard(1^n, w)` on `w ∈ {0, 1}^M` (`M = 2^n / n^7`) accepting iff $\mathrm{SIZE}(w) > S_{\mathrm{lb}} := M / (4 n) = 2^n / (4 n^8)$:
   $$\mathrm{SIZE}(w) > S_{\mathrm{lb}} \iff \forall C\ (|C| \le S_{\mathrm{lb}}),\ \exists y \in [M],\ C(y) \ne w[y].$$
   - Inner `∃ y` (`log₂ M` bits) evaluates `C(y)` in `O(S_lb log S_lb) = O(M)` word steps → `NTIME_RAM(O(M)) ⊆ DTIME_RAM(O(M n^3))`.
   - Outer `∀ C` (`O(M)` bits) eliminates via a second `3-SAT` call → **`DTIME_RAM(O(M n^6)) = DTIME_RAM(O(2^n / n)) = o(2^n)`**!
   - By counting, $> 1 - 2^{-0.60 M}$ of all `M`-bit strings satisfy `R_hard`, so `R_hard ∈ NTIME_RAM(2^n)`, yet **EVERY SINGLE VALID WITNESS `w` OF `R_hard` HAS `SIZE(w) > 2^n / (4 n^8)`** (description length `> 2^n / (4 n^7)` bits!).
   - Together with `Σ_4` Kannan (`SIZE(NTIME_RAM(T)) ≥ Ω(T / (log T)^{13})` under `3-SAT ∈ O(n)`), this **provably rules out** any Easy Witness Lemma better than `2^n / (4 n^8)` under `3-SAT ∈ O(n)`, squeezing the entire Williams Easy-Witness window to **`(2^n / (4 n^8), o(2^n / n))`**!

---

## 2. Chain 38 (`MC-2`) — `Perm(A, B)` Win-Win Fork Audit

1. **Exact `𝔽_2` ANF Degree Census (`N = 2 T w` bits):**
   - `(T=2, w=1, N=4)`: deg `3/4` (`11` terms); `(T=4, w=1, N=8)`: deg `7/8` (`107` terms); `(T=2, w=2, N=8)`: deg `6/8` (`161` terms); `(T=3, w=2, N=12)`: deg `8/12` (`1,785` terms).
2. **Upper-Bound Fork (5 Architectures Compared):**
   - **Histogram counting (`~8 T · 2^w` gates):** Beats Beneš (`~3 T w log₂ T` gates) for ALL `w ≤ w*(T) ≈ log₂ log₂ T` (`w ≤ 5` at `T = 2^{20}`, `w ≤ 8` at `T = 2^{128}`), giving linear `O(T)` circuits for any fixed `w = O(1)`!
   - **RAM regime (`w = 3 log₂ T`):** Histogram explodes to `2^{w+2} T`; **Nonuniform Adleman–Schwartz–Zippel** requires `k = T` fixed primes/points to union-bound over all `2^{2 T w}` inputs (`~10 T · N log w` gates, worse than Beneš!); Cycle #1 `Σ₂`-SZ (`~10 N log w` gates) crosses below Beneš at `T ≥ 2^{64}` ONLY because of `∀ r`; for NP witness circuits, Beneš (`~1.5 N log₂ T`) remains undefeated (blocked by Li–Li via Attack #3).
3. **Lower-Bound Fork Verdict:** Because `Perm(A, B)` is ALREADY in `SIZE(O(N log N))` unconditionally via Beneš, proving `Perm(A, B) ∉ SIZE(O(N))` cracks the `3.1 N` barrier but STILL cannot directly refute `3-SAT ∈ DTIME_RAM(O(n))` (which implies `SIZE(O(N log⁴ N))`). Direct Archetype B tipping must target an explicit `O(M)`-clause `3-SAT` subfamily NOT known to lie in `SIZE(O(N log⁴ N))`!

---

## 3. Next Top-Down Min-Cut Targets (Cycle #17 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 39 (`MC-3` — Non-Gate-Elimination `AND`-Gate / Multiplicative Complexity on `3-SAT`):** Attack **`> 3 N` / `ω(N)` `AND`-gate (multiplicative) complexity** on our Cycle #12 **`8M + 2`-clause dense inverse bilinear form `f_{A,b,c} = [cᵀ A^{-1} b = 0 mod 2]`** (and guarded `3-SAT`) via degree / differential-rank / Boyar–Peralta–Find algebraic methods beyond gate elimination!
- **Chain 40 (`MC-4` — Breaking `O_lin` / `Õ_lin` Algebrization Directly on `3-SAT`):** Audit ALL concrete non-algebrizing primitives (interactive proofs `IP`/`MIP`, `PCP`, `Circuit-SAT` / `NEXP`, algebraic circuit / arithmetic-vs-Boolean, Kolmogorov / `rKt` non-relativizing `3-SAT` properties) to identify what actually separates real `3-SAT` RAMs from `Õ_lin` and test whether ANY spawns a new live unrestricted-workspace chain!
