# Full-Hypothesis → Falsify-Weakest-Link #6 (Cycle #61 — Zero-Strawman `H6` / `Chain 111`): `GCT` / Algebraic `VP ≠ VNP` / `3`-Tensor Border Rank → Boolean `SIZE(O(n log⁴ n))`

## Step 1: Full End-to-End Proof Hypothesis (`H6`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (Boolean `O(n)` `3-SAT` ⇒ `Permanent_m ∈ VP` Over `ℂ` / `𝔽_p`):** Suppose `3-SAT ∈ DTIME_RAM(O(n))`. Since `3-SAT ∈ SIZE(O(n log⁴ n))` and `PH = P`, `Permanent_m` collapses to small Boolean circuits and (via Bürgisser 2000 / bit-to-arithmetic simulation) to polynomial-size arithmetic circuits over `ℂ` / `𝔽_p` (`VNP ⊆ VP`).
- **`Y` (`GCT` Representation-Theoretic Obstructions / `3`-Tensor Border Rank ⇒ `VNP ⊄ VP`):** Mulmuley–Sohoni's Geometric Complexity Theory (`GCT` occurrence obstructions) or `3`-tensor border rank proves `Permanent_m ∉ VP`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking
1. **#1A Most Likely False — Link `X`:** Claims `3-SAT ∈ DTIME_RAM(O(n))` (`PH = P`) lifts to exact `#P` (`Permanent`) AND transfers from Boolean `{0,1}` circuits to characteristic-`0`/`p` arithmetic circuits!
2. **#1B — Link `Y`:** `GCT` occurrence obstructions are unconditionally falsified (Bürgisser–Ikenmeyer–Panova JAMS 2019), and `3`-tensor rank on `n × n × n` is sublinear in input size `N = n^3`!
3. **#3 — Link `Z`:** TRUE (logical consequence of `X + Y`).

## Step 3: Ruthless Falsification at BOTH Joints (`X` & `Y` **KILLED!**)
Verified quantitatively in [`domino_chain111_h6_gct_vp_vnp_falsification.py`](../audits/domino_chain111_h6_gct_vp_vnp_falsification.py):
1. **Link `X` Chasm 1 — `NP = P` Does NOT Imply `#P = P` (Toda Goes the Wrong Way + Sign Cancellation):**
   - `3-SAT ∈ DTIME_RAM(O(n))` implies `PH = P`, NOT `#P = P` (Toda's theorem puts `PH ⊆ P^{#P}`, not `#P ⊆ PH`). Stockmeyer approximate counting only approximates non-negative permanents (already in `BPP` via Jerrum–Sinclair–Vigoda 2004!).
   - Verified on explicit `m × m` `{−1, 0, +1}` matrices (`m = 2, 4, 6`): `perm(|A|) = 2^{m/2}` while exact `perm(A) = 0` (exact sign cancellation destroys approximation!).
2. **Link `X` Chasm 2 — Characteristic-2 Collapse (`Permanent ≡ Determinant mod 2`):**
   - Verified on **`200/200` (`100.0%`)** random `m × m` binary matrices (`m = 3, 4, 5, 6`): `perm(A) ≡ det(A) (mod 2)` identically (`Permanent` collapses into `VP` over `𝔽_2`!).
3. **Link `X` Chasm 3 — Exponential Boolean-to-Arithmetic Bit-Extraction Degree Explosion:**
   - Extracting `LSB(x) = x mod 2` takes **`0` Boolean gates**, yet exact Lagrange interpolation over `𝔽_p` for **ALL `10/10` odd primes `p ∈ [3..31]`** proves **`deg(LSB_p) = p - 1`** (`100%` maximal = `2^{\log₂ p} - 1`, EXPONENTIAL in bit-width `log₂ p`!), blocking arbitrary Boolean-to-arithmetic compilation!
4. **Link `Y` Bonus Kill — `GCT` Occurrence Obstruction Impossibility & `3`-Tensor Sublinearity:**
   - Bürgisser–Ikenmeyer–Panova (JAMS 2019) proved unconditionally that `GCT` occurrence obstructions CANNOT prove `VP ≠ VNP`.
   - On an `n × n × n` `3`-tensor (`N = n^3` input entries), even the **maximum possible** tensor rank over ANY field is `≤ n^2 = N^{2/3} ≪ N` (`0.000977 N` at `n = 1024` — strictly sublinear in input size `N`!).
- **Verdict on `H6`:** **FALSIFIED AT BOTH JOINTS!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H7` (`Chain 112`)** in Cycle #62!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #62 — Zero-Strawman `H7`!)
- **`H7` (`Chain 112` — Fine-Grained `3-SAT` Self-Amplification via `MCSP` / Block-Circuit Minimization / Program Compression!):** Under `3-SAT ∈ DTIME_RAM(O(n))`, exact circuit minimization (`Σ_2^P`) runs in quasilinear time — can minimizing `B`-gate blocks of `M_{3SAT}` (or compressing `T`-step RAMs on `m = log T`-bit inputs) shrink `DTIME_RAM(T)` to `DTIME_RAM(o(T))` and contradict the Deterministic Time Hierarchy Theorem?
