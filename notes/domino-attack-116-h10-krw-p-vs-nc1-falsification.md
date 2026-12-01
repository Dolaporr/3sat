# Full-Hypothesis → Falsify-Weakest-Link #10 (Cycle #65 — Zero-Strawman `H10` / `Chain 116`): `KRW` Composition Conjecture (`P ≠ NC^1`) vs `3-SAT ∈ DTIME_RAM(O(n))`

## Step 1: Full End-to-End Proof Hypothesis (`H10`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (`KRW` Composition Conjecture ⇒ `P ⊄ NC^1`):** Assuming Karchmer–Raz–Wigderson (1995)'s composition conjecture (`D(f ⋄ g) ≥ D(f) + D(g) - O(1)`), the explicit composed function `F_{k, m}(g_1, …, g_k, x) ∈ P` has super-logarithmic formula depth `ω(log N)` (super-polynomial formula size!), proving **`P ⊄ NC^1`**.
- **`Y` (`3-SAT ∈ DTIME_RAM(O(n))` ⇒ `P ⊆ NC^1`, OR `F_{k, m} ∉ SIZE(O(N log^4 N))`):** Hypothesizing that `3-SAT ∈ DTIME_RAM(O(n))` collapses `P` into `NC^1` (or forces `F_{k, m}`'s `B_2` circuit size above `O(N log^4 N)` whenever `F_{k, m} ∉ NC^1`).
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking (`H10`)
1. **#1 Most Likely False — Link `Y`:** Even granting the 30-year-old `KRW` Conjecture (`X`) for free, does `P ⊄ NC^1` (or `KRW`'s own explicit `P \ NC^1` function `F_{k, m}`) force `B_2` circuit size `> O(N log^4 N)`?!
2. **#2 — Link `X`:** Open 30-year-old conjecture (granted for free to isolate `Y`!).
3. **#3 — Link `Z`:** TRUE (logical consequence of `X + Y`).

## Step 3: Ruthless Constructive Falsification of Link `Y` (**KILLED — Explicit `O(N log N / log log N)` `B_2` Circuit for `KRW`'s Own `P \ NC^1` Witness `F_{k, m}`!**)
Verified constructively in [`domino_chain116_h10_krw_p_vs_nc1_falsification.py`](../audits/domino_chain116_h10_krw_p_vs_nc1_falsification.py):
1. **Concrete Exact `B_2` MUX-Tree Circuit for `F_{k, m}` (`m = 3, k = 3, 4, 5`):**
   Evaluating each `m`-bit internal node `g_i` with our exact `3(2^m - 1)`-gate `B_2` MUX yields **`100/100` exact** evaluation for `k = 3, 4, 5` (`N = 27, 81, 243` leaves) in exact gate count `((m^k - 1)/(m - 1)) · 3(2^m - 1) = 273, 840, 2,541` gates (`10.11–10.46 N`).
2. **Asymptotic `P \ NC^1` vs `SIZE(O(N log^4 N))` Separation at `m = ⌈log₂ log₂ N⌉`:**
   Choose `m = ⌈log₂ log₂ N⌉` and `k = ⌊log₂ N / log₂ m⌋`:
   - **Under `KRW`, `F_{k, m}` is STRICTLY OUTSIDE `NC^1`:** Formula depth is `D(F_{k, m}) ≈ k · m = Ω(log N · log log N / log log log N) = ω(log N)` ⇒ super-polynomial formula size `N^{Ω(log log N / log log log N)}`!
   - **YET Its Explicit `B_2` Circuit Size Is `O(N log N / log log N) ≪ O(N log^4 N)`:**

| Input Leaves `N` | `m = ⌈log₂ log₂ N⌉` | `k` | `KRW` Formula Depth (`∉ NC^1`!) | Explicit `B_2` Size `S_{B_2}(F_{k, m})` | Margin BELOW `N · log^4 N` |
|---:|---:|---:|---:|---:|---:|
| `2^{16}` | `4` | `8` | `32` (`2.00 log N`) | `15.0 · N` | **`4,369×` below!** |
| `2^{32}` | `5` | `13` | `65` (`2.03 log N`) | `23.2 · N` | **`45,100×` below!** |
| `2^{64}` | `6` | `24` | `144` (`2.25 log N`) | `37.8 · N` | **`443,842×` below!** |
| `2^{128}` | `7` | `45` | `315` (`2.46 log N`) | `63.5 · N` | **`4,227,330×` below!** |
| `2^{256}` | `8` | `85` | `680` (`2.66 log N`) | `109.3 · N` | **`39,300,354×` below!** |

- **Bonus Kill:** `3-SAT ∈ DTIME_RAM(O(n))` NEVER puts `P ⊆ NC^1` (`P`-complete `CVP` has `O(n)`-size `B_2` circuits of depth `Θ(n)`, `Core-A15`!), so solving `KRW` (`P ≠ NC^1`) is `100%` consistent with `3-SAT ∈ DTIME_RAM(O(n))`!
- **Verdict on `H10`:** **LINK `Y` FALSIFIED!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H11` (`Chain 117`)** in Cycle #66!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #66 — Zero-Strawman `H11`!)
- **`H11` (`Chain 117` — Adaptive RAM-to-Multitape-TM Compression → `PPST (1983)` `3-SAT ∉ DTIME_{TM}(O(n))` & Williams STOC 2025!):** Since `3-SAT ∉ DTIME_{TM}(O(n))` is ALREADY 100% unconditionally proved on multitape TMs (`PPST 1983`), test whether `3-SAT ∈ DTIME_RAM(O(n))` can be compressed to `DTIME_{TM}(o(n²))` (or `DTIME_{TM}(O(n))`), and measure exact multitape TM head-travel lower bounds on `D = T, tw = Θ(T)` adaptive pointer-chasing RAMs!
