# Full-Hypothesis → Falsify-Weakest-Link #4 (Cycle #59 — Zero-Strawman `H4` / `Chain 109`): Extended Frege (`EF`) Automatability, Cook–Reckhow Reflection, & Propositional Gödel Diagonalization

## Step 1: Full End-to-End Proof Hypothesis (`H4`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (Cook–Reckhow Reflection ⇒ Fast `EF` Refutations & Automatability):** If `M_{3SAT}` solves `3-SAT` in `DTIME_RAM(O(n))` (compiling to uniform `O(n log^4 n)` circuits `C_n`), formalizing `M_{3SAT}`'s soundness in `PV_1` / `S_2^1` makes **`Extended Frege` (`EF`)** (or the bespoke optimal proof system `P_M`) `O(n log^4 n)`-p-bounded and `O(n log^4 n)`-automatable.
- **`Y` (Propositional Gödel Diagonalization / Pudlák `Con_P(m)` / Pich–Santhanam / Atserias–Müller):** Constructing a propositional Gödel `3-CNF` `φ_diag` (asserting *"no `≤ S` proof/refutation of `φ_diag` exists"*) OR invoking Pudlák's `Con_P(m)` / Atserias–Müller / Pich–Santhanam forces refutation size `> n · log^5 n` on some tautology.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking
1. **#1A Most Likely False — Link `X` (for `EF` specifically):** `3-SAT ∈ DTIME_RAM(O(n))` does NOT imply `PV_1 ⊢ Sound(M_{3SAT})`; only the bespoke proof system `P_M(φ, ε) ≡ [M_{3SAT}(φ) = 0]` is guaranteed `O(n)`-p-bounded!
2. **#1B — Link `Y` (EVEN AFTER PATCHING `X` TO `P_M`!):** Can a propositional Gödel sentence `φ_diag` (or `Con_P(m)` / Atserias–Müller / Pich–Santhanam) break `P_M` in `O(n)` time?
3. **#3 — Link `Z`:** TRUE (logical consequence of `X + Y`).

## Step 3: Ruthless Falsification of BOTH Joints (`X` & Patched `Y` **KILLED!**)
Verified quantitatively in [`domino_chain109_h4_ef_automatability_and_godel_falsification.py`](../audits/domino_chain109_h4_ef_automatability_and_godel_falsification.py):
1. **Link `X` Fails for `EF`:** Cook–Reckhow (1979) / Krajíček–Pudlák (1989) show `NP = coNP` gives *some* p-bounded proof system (`P_M`), NOT necessarily `EF` (if `Sound(M_{3SAT})` is unprovable in `PV_1`).
2. **Patched Link `Y` (`P_M`) KILLED by Exact Gödelian Unrolling Fixed-Point Barrier:**
   - For a propositional Gödel `3-CNF` `φ_diag` asserting *"M_{3SAT}(φ_diag) does not output UNSAT within `T_target` steps"* to trigger a paradox, we MUST simultaneously have:
     1. `T_target ≥ c · |φ_diag|` (so `M`'s actual runtime falls inside `T_target`), AND
     2. `|φ_diag| ≥ Ω(T_target · log³ T_target)` (Cook–Levin / Beneš `3-CNF` unrolling of `T_target` RAM steps!).
   - These two inequalities are **strictly incompatible** (`c · log³ T_target ≤ 1` is impossible!): across `T_target = 2^{10}..2^{128}`, `M(φ_diag)` legitimately runs **`2^{11.0}×` to `2^{22.0}×` LONGER** than `T_target` (concrete Kleene-Quine check at `T_target = 64, 256, 1024`: `|φ_diag| = 288, 1056, 4128` clauses ⇒ `M` runs `576, 2112, 8256 > T_target` steps, **ZERO paradox!**).
   - **Equivalence to Wall A:** Compressing `T_target` steps of an arbitrary `tw = Θ(T)` RAM into an `o(T_target)`-size `3-CNF` is **LITERALLY Wall A**!
3. **Pudlák (1986), Atserias–Müller (2019), Pich–Santhanam (2019), & Krajíček–Pudlák (1998):**
   - Pudlák's `Con_P(m)` lower bound `Ω(m / log² m)` is **strictly sublinear** in `|Con_P(m)| = Θ(m log³ m)` (`LB / |Con_P| = 2^{-20}..2^{-35}` for `m = 2^{16}..2^{128}`!).
   - Atserias–Müller (`NP`-hardness of Resolution automatability), Krajíček–Pudlák (`EF` feasible interpolation vs `RSA`), and Pich–Santhanam (conditional on `EF` proving circuit LBs) ALL vanish under `3-SAT ∈ DTIME_RAM(O(n))` (`P = NP`, crypto broken)!
- **Verdict on `H4`:** **FALSIFIED AT BOTH JOINTS!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H5` (`Chain 110`)** in Cycle #60!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #60 — Zero-Strawman `H5`!)
- **`H5` (`Chain 110` — Unconditional `Ω(n log n)` / `Ω(n · α(n))` Dynamic Data-Structure / Cell-Probe / Sorting Lower Bounds Forced Onto `3-SAT ∈ DTIME_RAM(O(n))`!):** Can an `O(n)` unrestricted Word RAM `3-SAT` solver simulate **offline or online `n`-operation dynamic data structures** (Patrascu–Demaine `Ω(n log n)` / Fredman–Saks `Ω(n log n / log log n)` / Tarjan Union-Find `Ω(n · α(n))`) or **Element Distinctness** in `O(n)` time, colliding with known unconditional `ω(n)` cell-probe / word-RAM lower bounds?
