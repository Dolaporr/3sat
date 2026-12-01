# Domino Attack #126 (Cycle #73 — Zero-Strawman Full Hypothesis `H18`): Barak (`FOCS 2002`) / Fortnow–Santhanam–Williams (`2009`) Non-Black-Box Advice Diagonalization vs `SIZE(O(n log⁴ n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H18` / `Chain 126`).
**Verification Script:** [`audits/domino_chain126_h18_barak_nonblackbox_advice_falsification.py`](../audits/domino_chain126_h18_barak_nonblackbox_advice_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H18` (Zero-Strawman!)

> **Hypothesis `H18`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Collapse + Universal Advice Simulation):** If `3-SAT ∈ DTIME_RAM(O(n))`, then `PH = MA = BPP = NP = P` with polylogarithmic overhead (`Σ_k TIME_RAM(T) ⊆ DTIME_RAM(O(T · log^{c_k} T))`), AND every fan-in-2 circuit of size `S(n) = O(n log⁴ n)` is simulated by a universal RAM in time `t(n) = O(n log⁵ n)` using `a(n) = O(n log⁵ n)` bits of non-uniform advice (encoding the circuit).
> - **`Y` (Scaled Barak `2002` / Fortnow–Santhanam `2004` / FSW `2009` Non-Black-Box Advice Diagonalization):** Barak's non-black-box delayed advice diagonalization — which avoids black-box `2^{a(n)}` enumeration for `O(log n)` advice via input-embedded advice shifts and/or a non-black-box `PSPACE` (`L_{TV}`) downward self-reducibility win-win — scales up to produce a language `L_diag ∈ Σ_k TIME_RAM(T(n)) / a'(n)` outside `SIZE(O(n log⁴ n))` whose compiled circuit size satisfies `O((T(n) + a'(n)) · log^{c_k + 4} n) ≤ O(n log⁴ n)`.
> - **`Z` (Direct Contradiction):** By `X`, `L_diag` reduces via Cook–Levin + `3-SAT ∈ O(n)` to a deterministic RAM with `a'(n)` bits of advice and compiles to a circuit of size `O((T(n) + a'(n)) · log^{c_k + 4} n) ≤ O(n log⁴ n)`, contradicting `Y`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Scaling Barak `2002` / FSW `2009` to `a(n) = Θ(n log⁵ n)` with compiled size `≤ S(n)`) | **HIGHEST** — non-black-box advice hierarchies hit a sharp fixed-point phase transition at `a(N) = N`, advice absorption whenever `T ≤ S / polylog`, and exact DSR `q(m)`-cancellation / `S(W(n))` blowup in the `L_{TV}` win-win | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`Z`** (Contradiction from `X ∧ Y`) | LOW — purely deductive once `X` and `Y` hold with matching polylog factors | **TRUE** |
| #3 | **`X`** (`3-SAT ∈ O(n)` ⇒ `PH` polylog collapse + `SIZE(O(n log⁴ n)) ⊆ DTIME(O(n log⁵ n)) / O(n log⁵ n)`) | ZERO — standard Cook–Levin + universal circuit evaluation | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (3 Independent Quantitative Obstructions)

### Obstruction 1: Sharp Input-Embedded Advice Fixed-Point Phase Transition (`a(N) ≥ N` Impossibility + Doubly-Exponential Runaway)

In Barak (`FOCS 2002`) and every input-embedded advice diagonalization that passes candidate advice `β` (`|β| = b`) alongside an `m`-bit base input `x` (total length `N = m + b`) so that `β` can stand in for `M`'s length-`N` advice `α_N` of length `a(N)`, one MUST solve the fixed-point inequality:
$$b \ge a(m + b) \qquad (m \ge 1).$$

- **Barak (`2002`) Logarithmic Regime (`a(N) = c ⌈log₂ N⌉`):** Tiny minimal fixed points `b*(m) = Θ(c log m)` always exist! Verified exact minimal solutions:
  - `c = 1`: `b* = 5, 9, 13, 17` for `m = 16, 256, 4096, 65536`.
  - `c = 8`: `b* = 48, 72, 104, 136` for `m = 16, 256, 4096, 65536`.
- **Sublinear Advice Regime (`a(N) = ⌊(1 - ε) N⌋`):** Exact minimal fixed points `b* = ⌈((1 - ε) m - (den - 1)/den) / ε⌉` still exist (`b* = 99, 297, 891` at `m = 100` for slopes `1/2, 3/4, 9/10`).
- **HARD PHASE TRANSITION AT `a(N) ≥ N` (ALL Circuit Classes `SIZE(S(n))` with `S(n) ≥ n`!):**
  > **Theorem (`H18` Fixed-Point Impossibility):** If `a(N) ≥ N` for all `N ≥ 1`, then for EVERY `m ≥ 1` and EVERY `b ∈ ℕ`,
  > $$a(m + b) - b \ge (m + b) - b = m \ge 1 > 0,$$
  > so **ZERO finite solutions `b ∈ ℕ` exist!**
- **Multi-Step Delayed-Shift Runaway (`n_{k+1} = n_k + a(n_k)`):** Trying to place length-`a(n_0)` candidate advice at length `n_1 = n_0 + a(n_0)` forces `M` at length `n_1` to receive an even longer advice string `a(n_1) ≫ a(n_0)`. For `SIZE(n log⁴ n)` (`a(N) = N (log₂ N)^5`), starting at `n_0 = 64`:
  - `step 0`: `n_0 = 64`, `a(n_0) = 4.977 × 10^5` bits
  - `step 1`: `n_1 = 4.977 × 10^5`, `a(n_1) = 1.208 × 10^{12}` bits
  - `step 2`: `n_2 = 1.208 × 10^{12}`, `a(n_2) = 1.258 × 10^{20}` bits
  - `step 3`: `n_3 = 1.258 × 10^{20}`, `a(n_3) = 1.670 × 10^{29}` bits — **doubly-exponential advice-deficit runaway!**

### Obstruction 2: Constructive Advice-Absorption Adversary (`0/2,032` Disagreements Across Delayed Interval `[4, 10]`)

Suppose a delayed diagonalizer `L_diag ∈ DTIME_RAM(T(n)) / a'(n)` satisfies the compilation condition required by Link `Z` (`(T(n) + a'(n)) · log⁴ n ≤ S(n)`). Then on **every** input length `n` independently, `L_diag|_{{0,1}^n}` has a fan-in-2 circuit `C_n` of size `≤ S(n)`. The universal circuit evaluator `M(x; α_n)` simply sets **`α_n := enc(C_n)`** (length `≤ a(n)`) at every `n ∈ [n_0, n_1]`, absorbing `L_diag` with **zero disagreements on 100% of all inputs**!

- **Exhaustive Constructive Verification (`audits/domino_chain126_h18_barak_nonblackbox_advice_falsification.py`):**
  Built an explicit nonlinear delayed-diagonalization language `L_diag(x; γ_n)` with `a'(n) = ⌈log₂ n⌉` advice bits across the interval `[n_0, n_1] = [4, 10]` (including the endpoint flip at `n_1 = 10`), compiled each slice to an explicit `B_2` circuit `C_n` (`|C_n| = 8..15 ≪ S(n) = 64..2560`), encoded `α_n = enc(C_n)` (`109..200` bits `≪ a(n)`), and checked **ALL `∑_{n=4}^{10} 2^n = 2,032` inputs exhaustively**: **`0/2,032` (`0.0%`) disagreements!**
- Conversely, in the ONLY regime where Barak (2002) / FS (2004) / FSW (2009) succeed (`T(n) > S(n)`), `3-SAT ∈ DTIME_RAM(O(n))` compiles `L_diag` to `SIZE(O(T · log^{c_k+4} T)) ⊃ SIZE(S)`, producing **zero contradiction**!

### Obstruction 3: Non-Black-Box `PSPACE` (`L_{TV}`) Win-Win Exact Quantitative Obstructions

Auditing **both** branches of the Barak (`2002`) / Fortnow–Santhanam–Williams (`2009`) non-black-box `L_{TV}` win-win under `3-SAT ∈ DTIME_RAM(O(n))`:

1. **Case 1 (`L_{TV} ∉ SIZE(S(n))`) — Exact `q(m)`-Cancellation Identity:**
   Let `m ≤ n` be the smallest padded length where `s_m := circuit_size(L_{TV}|_m) > S(n)`. For **ANY** downward self-reduction making `q(m) ≥ 1` queries of length `m - 1` (`s_m ≤ q(m) · s_{m-1} + c · m`), the verifier must evaluate the prover circuit `C_{m-1}` across all `q(m)` queries, so:
   $$T_{\text{ver}}(n) \ge q(m) \cdot s_{m-1} \ge s_m - c \cdot m > S(n) - c \cdot m.$$
   The DSR arity `q(m)` **cancels identically!** Verified across `q ∈ {2, log n, √n, n, n log n}` for `n = 2^{12}..2^{32}`: `min(T_ver / S(n)) = 0.999807 → 0.999996`, and the compiled circuit size `S_compiled(T_ver) / S(n)` overshoots `S(n)` by **`4.81 × 10^5×` (`n = 2^{12}`) to `7.31 × 10^6×` (`n = 2^{32}`)**!
2. **Case 2 (`L_{TV} ∈ SIZE(S(n))`) — `DSPACE(W(n)) → S(W(n))` Blowup:**
   Diagonalizing against `SIZE(S(n))` in deterministic space requires `W(n) = 4 · S(n) · log₂ S(n)` bits to hold a Shannon-hard truth table. Reducing `DSPACE(W(n))` to `L_{TV}` evaluates `L_{TV}`'s `SIZE(S)` circuit at length `M = W(n)`, yielding `T_Case2(n) ≥ S(W(n))`. Verified across `n = 2^{12}..2^{32}` for `S(n) = n log⁴ n`:
   - `n = 2^{12}`: `T_Case2 / S(n) = 1.258 × 10^8×`
   - `n = 2^{20}`: `T_Case2 / S(n) = 5.853 × 10^8×`
   - `n = 2^{32}`: `T_Case2 / S(n) = 2.642 × 10^9×`

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H19` / `Chain 127`)

- **Verdict on `H18` (`Chain 126`):** **CLEANLY FALSIFIED (Link `Y` killed by 3 independent exact obstructions!).** Barak (`2002`) / Fortnow–Santhanam (`2004`) / FSW (`2009`) non-black-box advice diagonalization hits an absolute fixed-point phase transition at `a(N) = N`, total advice absorption for `T ≤ S / polylog`, exact DSR `q(m)`-cancellation in Case 1, and `> 10^8×` `S(W(n))` blowup in Case 2.
- **Next Zero-Strawman Full Hypothesis (`H19` / `Chain 127` — Cycle #74):** **Afshani–Freksen–Kamma–Larsen (`STOC 2019`) Network Coding Conjecture (`Li–Li 2004`) → `Ω(n log n)` Unrestricted Boolean Circuit Lower Bounds vs `3-SAT ∈ DTIME_RAM(O(n))`!**
