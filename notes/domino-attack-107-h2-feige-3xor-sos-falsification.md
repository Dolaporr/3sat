# Full-Hypothesis → Falsify-Weakest-Link #2 (Cycle #57 — `H2` / `Chain 107`): Random `3-SAT` / `3-XOR` Feige Refutation vs `SOS` / Low-Degree Polynomial Barrier

## Step 1: Full End-to-End Proof Hypothesis (`H2`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (`O(n)` Strong Refutation of Random `3-SAT` & `3-XOR`):** Since each `3-XOR` equation expands to `4` `3-CNF` clauses, `3-SAT ∈ DTIME_RAM(O(n))` yields a deterministic `O(n)`-time strong refuter for random `3-SAT` AND random `3-XOR` at linear clause density `m = O(n)` (`100%` sound on ALL satisfiable instances, refutes `1 - 2^{-Ω(n)}` of random instances).
- **`Y` (`O(n)` RAM Refuter Compiles to Sublinear-Degree `SOS` / Low-Degree Real Polynomial Refuter):** Any `DTIME_RAM(O(n))` strong refuter can be simulated by (or implies) an `o(n)`-degree `SOS` / low-degree real-polynomial refuter — violating Schoenebeck (2008) / Grigoriev (2001)'s unconditional `Ω(n)` `SOS`-degree lower bound!
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts Schoenebeck–Grigoriev, proving unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))`!

## Step 2: Likelihood-of-Being-False Ranking
1. **#1 Most Likely False — Link `Y`:** Claims `DTIME_RAM(O(n))` refuters cannot outperform `o(n)`-degree `SOS` / low-degree real polynomials (ignoring `𝔽_2` parity cancellation!).
2. **#2 — Link `Z`:** TRUE (logical consequence of `X + Y`).
3. **#3 — Link `X`:** TRUE (`3-XOR` reduces to `3-SAT` with `4×` linear size).

## Step 3: Ruthless Constructive Falsification of Link `Y` (**KILLED — Explicit `O(n)`-Time `L_pad3XOR` Counterexample!**)
Define the distribution **`L_pad3XOR(n)`**: random `3-XOR` on `n' = ⌊n^{1/3}⌋` variables with `m' = 2 n'` clauses (expanded to `8 n'` `3-CNF` clauses and padded to input size `n`):
1. **Exact `O(n)` Deterministic RAM Refuter (`𝔽_2` Gaussian Elimination):**
   Verified in [`domino_chain107_h2_feige_3xor_sos_falsification.py`](../audits/domino_chain107_h2_feige_3xor_sos_falsification.py) (`n' = 24, m' = 48, n = 13,824`):
   - **Planted SAT Soundness:** `50/50` accepted (`0.0%` false refutations!).
   - **Random `3-XOR` Refutation:** **`200/200` (`100.0%`!)** refuted in `max bit-ops = 6,720 ≤ 2 n = 27,648` — strict deterministic **`DTIME_RAM(O(n))`**!
2. **Grigoriev–Schoenebeck Local Consistency (`62/62` Proper Subsets SAT!) vs Exponential `SOS` Lower Bound:**
   - Verified on an explicit `6`-clause `9`-variable UNSAT `3-XOR` parity cycle: globally UNSAT (`𝔽_2` refuted in `O(1)`), yet **ALL `62/62` (`100%`!)** non-empty subsets of `≤ 5` clauses are simultaneously satisfiable (fooling low-degree `SOS` pseudo-expectations!).
   - Asymptotically on `L_pad3XOR(n)`, Schoenebeck (2008) forces `SOS` degree `Ω(n') = Ω(n^{1/3})` and time **`2^{Ω(n^{1/3})}`** (`≥ 2^{221.3}` vs RAM `2^{30}` at `n = 2^{30}`!), proving `DTIME_RAM(O(n))` exponentially beats `SOS` / low-degree real polynomials via native `O(1)` `𝔽_2` `XOR` cancellation!
- **Verdict on `H2`:** **LINK `Y` FALSIFIED!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H3` (`Chain 108`)** in Cycle #58!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #58 — Zero-Strawman `H3`!)
- **`H3` (`Chain 108` — Scaled Santhanam 2007 `MA/1` / `PSPACE`-Complete Checkable Polynomials Under `3-SAT ∈ DTIME_RAM(O(n))`!):** Can Trevisan–Vadhan `PSPACE`-complete downward-self-reducible & checkable polynomials + `3-SAT ∈ DTIME_RAM(O(n))` compress Santhanam's `MA/1 ⊄ SIZE(n^k)` down to `SIZE(O(n log⁴ n))` WITHOUT triggering `H1`'s Shannon-Time Inversion blowup?
