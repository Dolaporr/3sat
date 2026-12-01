# Full-Hypothesis → Falsify-Weakest-Link #14 (Cycle #69 — Zero-Strawman `H14` / `Chain 121`): Valiant (`1977`) Depth-Reduction + Håstad (`1986`) `AC^0` / Smolensky (`1987`) `AC^0[p]` Lower Bounds

## Step 1: Full End-to-End Proof Hypothesis (`H14`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (Valiant `1977` Depth-Reduction of `3-SAT` Circuits Into Sub-Exponential `AC^0`):** Deleting `O(S / log log S)` wires from an `O(n log⁴ n)` `3-SAT` circuit compiles it into a depth-2/3 `AC^0` / `AC^0[2]` circuit of size `2^{O(n / log log n)}`.
- **`Y` (Unconditional `AC^0` & `AC^0[2]` Lower Bounds):** Håstad (1986) proves `Parity_n` requires depth-`d` `AC^0` size `2^{Ω(n^{1/(d-1)})}` (`2^{n-1}` at `d = 2`, `2^{Ω(√n)}` at `d = 3`), and Smolensky (1987) proves `MOD_3` requires depth-`d` `AC^0[2]` size `2^{Ω(n^{1/(2d)})}`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))`!

## Step 2 & Step 3: Likelihood Ranking & Ruthless Falsification (**KILLED BY 3 INDEPENDENT MECHANISMS!**)
Verified in [`domino_chain121_h14_valiant_hastad_smolensky_falsification.py`](../audits/domino_chain121_h14_valiant_hastad_smolensky_falsification.py):
1. **Depth-2 vs Depth-3 Collapse on `Parity_n` (`Valiant ≫ Håstad ≫ Smolensky`!):**
   - Valiant's wire-conditioning outputs a **DEPTH-3** circuit (`OR` over wire assignments of `AND`s of `m`-juntas), NOT depth-2 (`DNF`)!
   - Verified concretely for `n = 8, 9, 12`: our explicit depth-3 Valiant-form `Σ_3` circuit computes `Parity_n` **`256/256`, `512/512`, & `4096/4096` (`100.0%` exact!)**, already **`73.1×` smaller** than Depth-2 DNF (`28` vs `2,048` at `n = 12`) and achieving `2^{O(√n)}` at `b = m = √n`!
   - Asymptotically at `n = 2^{20}`: Valiant's depth-3 size **`2^{242,617.6}`** exceeds Håstad's depth-3 `2^{1024}` AND Smolensky's depth-3 `2^{10.1}` by an exponential factor!
2. **Depth-`Θ(n)` Ceiling:** `3-SAT ∈ DTIME_RAM(O(n))` compiles to **depth-`Θ(n)`** circuits (`P`-complete `CVP`, `Core-A15`), NOT `O(log n)` depth — where Valiant's cut needs `Ω(n)` wires (`2^{Θ(n)}`, zero savings!).
3. **Size-`O(n log⁴ n)` Overflow:** Even at `O(log n)` depth, `S = n log⁴ n` overflows `n` by **`log⁴ n / log log n`** (`37,020.5×` at `n = 2^{20}`, matching `mc19_valiant_overflow_threshold`!).
- **Verdict on `H14`:** **FALSIFIED BY ALL 3 INDEPENDENT MECHANISMS!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H15` (`Chain 122`)** in Cycle #70!

## Next Zero-Strawman Full Hypothesis (Cycle #70 — `H15` / `Chain 122`)
- **`H15` (`Chain 122` — `c^3`-Locally Testable Codes (`2022`) & `O(1)`-Query `PCP`s vs `Ω(n)` `3-SAT` Query Floor!):** Can combining `3-SAT ∈ DTIME_RAM(O(n))` with `c^3`-LTCs (`Panteleev–Kalachev` / `Dinur et al. 2022`) and `O(1)`-query `PCP`s produce a sublinear-time `o(n)` `3-SAT` verifier contradicting the `Ω(n)` input-sensitivity query lower bound?
