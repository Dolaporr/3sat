# Full-Hypothesis → Falsify-Weakest-Link #15 (Cycle #70 — Zero-Strawman `H15` / `Chain 122`): `c^3`-Locally Testable Codes (`2022`) & `O(1)`-Query `PCP`s vs `Ω(n)` `3-SAT` Input-Sensitivity Query Floor

## Step 1: Full End-to-End Proof Hypothesis (`H15`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (`c^3`-LTC + `O(1)`-Query `PCP` Sublinear `3-SAT` Verifier):** Combining `3-SAT ∈ DTIME_RAM(O(n))` with `2022` `c^3`-Locally Testable Codes (Panteleev–Kalachev / Dinur et al.: constant rate, constant relative distance, `O(1)` locality) and `O(1)`-query `PCP`s yields an `o(n)`-query randomized `3-SAT` verifier.
- **`Y` (Unconditional `Ω(n)` `3-SAT` Input-Sensitivity Query Lower Bound):** Every randomized algorithm deciding `3-SAT` with error `≤ 1/3` MUST query `≥ (m - 1)/3 = Ω(n)` clauses of `φ`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))`!

## Step 2 & Step 3: Likelihood Ranking & Ruthless Falsification of Link `X` (**KILLED — `98.4% → 100%` Untrusted-Prover `1`-Clause Forgery + `Ω(n)` Encoding Cost!**)
Verified in [`domino_chain122_h15_c3_ltc_pcp_query_falsification.py`](../audits/domino_chain122_h15_c3_ltc_pcp_query_falsification.py):
1. **Explicit `1`-Clause Sensitive `3-CNF` Family:** Define `φ_0` (SAT: `(x_0 ∨ x_0 ∨ x_0)` + `m - 1` copies of `(x_0 ∨ x_1 ∨ x_2)`) vs `φ_i` (UNSAT: identical EXCEPT clause `i` replaced by `(¬x_0 ∨ ¬x_0 ∨ ¬x_0)`). Relative Hamming distance between SAT `φ_0` and UNSAT `φ_i` is **`1 / m → 0`**!
2. **Untrusted-Prover `c^3`-LTC / `PCP` Soundness Breakdown (`98.4% → 100%` Forgery!):**
   - Computing `Enc_{LTC}(φ)` from raw `φ` ALREADY takes `Ω(n)` time (`O(1)`-query testing applies ONLY to pre-encoded `Enc_{LTC}(φ)`!).
   - If instead an untrusted prover supplies `(Enc_{LTC}(φ_0), π_0)` on UNSAT `φ_i`, EVERY `O(1)`-query LTC and PCP check passes with probability `1.0`, forcing the `q`-query verifier to catch the single flipped clause `i` in `q` raw queries. Even with generous `q = √m ≫ O(1)` (`5,000` trials):
     - `m = 64, q = 8`: `86.84%` forgery accept (exact `87.30%`)
     - `m = 256, q = 16`: `94.36%` forgery accept (exact `93.73%`)
     - `m = 1024, q = 32`: `97.18%` forgery accept (exact `96.87%`)
     - `m = 4096, q = 64`: **`98.38%` forgery accept (exact `98.44% → 100%`)**!
3. **Exact Yao Minimax Lower Bound:** For error `≤ 1/3`, every randomized decider MUST make **`q ≥ (m - 1)/3 = Ω(m)`** queries (`1,365` queries at `m = 4096`).
- **Verdict on `H15`:** **LINK `X` FALSIFIED!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H16` (`Chain 123`)** in Cycle #71!

## Next Zero-Strawman Full Hypothesis (Cycle #71 — `H16` / `Chain 123`)
- **`H16` (`Chain 123` — Query-to-Communication Lifting (`GGKS FOCS 2018` / `GPW 2018`) on `Search-Tseitin ∘ IND_m` vs `SIZE(O(n log⁴ n))`!):** `GGKS (2018)` proves unconditional `2^{Ω(n)}` monotone `KW` / DAG-communication lower bounds for `Search-Tseitin(G) ∘ IND_m` — testing whether lifting can force superlinear non-monotone `B_2` circuit size or collapses to explicit `O(N)` linear `B_2` circuits!
