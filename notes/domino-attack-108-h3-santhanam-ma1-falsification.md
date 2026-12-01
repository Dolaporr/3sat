# Full-Hypothesis → Falsify-Weakest-Link #3 (Cycle #58 — Zero-Strawman `H3` / `Chain 108`): Scaled Santhanam (2007) `MA/1` & Trevisan–Vadhan `PSPACE`-Complete Checkable Polynomials

## Step 1: Full End-to-End Proof Hypothesis (`H3`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (Fast `MA/1` Collapse Under `3-SAT ∈ DTIME_RAM(O(n))`):** Even generously assuming zero randomness penalty (i.e., `MA-TIME(T)/1` derandomizes to `NTIME(T)/1`), `3-SAT ∈ DTIME_RAM(O(n))` compiles `MA-TIME(T)/1` to `DTIME_RAM(O(T log^3 T))/1 ⊆ SIZE(O(T · log^7 T))`.
- **`Y` (Scaled Santhanam STOC 2007 + Trevisan–Vadhan Instance-Checkable `PSPACE` Polynomials):** Unlike `H1` (`O_2^P`), where verifying a hard truth table costs `S² log S`, Santhanam (2007) lets Merlin send a **minimal circuit `C_m` of size `s_m`** for the Trevisan–Vadhan `PSPACE`-complete language `L_TV` and lets Arthur verify `C_m` via a `poly(m)`-query instance checker `V^{C_m}(x)` — hypothesizing `MA-TIME(T(N))/1 ⊄ SIZE(S_LB(N))` with `S_LB(N) > T(N) · log^7 T(N)`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking
1. **#1 Most Likely False — Link `Y`:** Even after eliminating `H1`'s `S²` verification blowup, can Santhanam's Case 1 (`L_pad` via `C_m`) OR Case 2 (`PSPACE ⊆ SIZE(S)`) EVER achieve **`T_{MA}(N) < S_LB(N) / log^7 S_LB(N)`**?
2. **#2 — Link `X`:** Even for `MA-TIME(T)/1`, Adleman's union bound over all `2^T` Merlin proofs forces `O(T)` repetitions (`O(T²)` time!) unless `MA` derandomizes at polylog cost.
3. **#3 — Link `Z`:** TRUE (exact logical consequence of `X + Y`).

## Step 3: Ruthless Falsification of Link `Y` (**KILLED — Merlin Proof-Length Inversion Barrier in BOTH Cases!**)
Verified quantitatively in [`domino_chain108_h3_santhanam_ma1_falsification.py`](../audits/domino_chain108_h3_santhanam_ma1_falsification.py):
1. **Why `H3` Was Non-Trivial:** In Case 1 (`m = 256`), Trevisan–Vadhan instance checking **genuinely eliminates `H1`'s `S²` verification blowup**, beating `H1` by **`2^{12.0}×` to `2^{62.0}×`** across `s_m = m^2, m^6, 2^{√m}, 2^{m/4}`!
2. **Case 1 Still Fails — Merlin Proof-Length Inversion:**
   - To achieve circuit lower bound `S_LB(N) = s_m` on `L_pad`, Merlin MUST write down the minimal circuit `C_m` of size `s_m` (`|C_m| ≥ s_m log₂ s_m` bits), and Arthur runs `q(m) ≥ m` queries of `V^{C_m}(x)` ⇒ **`T_{MA}(N) ≥ max(s_m log₂ s_m, m · s_m) ≫ s_m = S_LB(N)`**!
   - **Downward Self-Reducibility Rescue Fails Too:** Even if Merlin sends `C_{m-1}` of size `s_{m-1}` and Arthur uses `q(m)` downward self-reduction queries, `s_m ≤ q(m) · s_{m-1}` ALWAYS forces Arthur's work **`q(m) · s_{m-1} ≥ s_m = S_LB(N)`**!
   - Across ALL 4 regimes (`m = 256`), `S_sim / S_LB` stays between **`2^{40.1}×` and `2^{51.2}×`** (whereas contradiction requires `< 1`!).
3. **Case 2 Still Fails (`PSPACE ⊆ SIZE(S)` Space Diagonalization):**
   - Space diagonalization against `SIZE(S_LB)` requires `DSPACE(S_LB log₂ S_LB)`, producing a Trevisan–Vadhan instance of input length **`m' ≥ S_LB log₂ S_LB`** ⇒ `T_{MA}(N) ≥ m' ≫ S_LB`, giving `S_sim / S_LB = 2^{41.5}×` to `2^{56.5}×` across `S_LB = 2^{32}..2^{128}`!
4. **Bonus Link `X` Failure:** Adleman derandomization of `MA-TIME(T)` over `2^T` Merlin proofs squares runtime (`2^{74}..2^{270}`).
- **Verdict on `H3`:** **LINK `Y` FALSIFIED (BOTH Case 1 & Case 2)!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H4` (`Chain 109`)** in Cycle #59!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #59 — Zero-Strawman `H4`!)
- **`H4` (`Chain 109` — Extended Frege `EF` Automatability / Pich–Santhanam `2019` / Cook–Reckhow Reflection Under `3-SAT ∈ DTIME_RAM(O(n))`!):** Under `3-SAT ∈ DTIME_RAM(O(n))`, does `EF` become `O(n log^c n)`-p-bounded / `O(n log^c n)`-automatable via Cook–Reckhow formalization of `M_{3SAT}`, and does that collide with Pich–Santhanam / Atserias–Müller / non-uniform `EF` proof-search lower bounds?
