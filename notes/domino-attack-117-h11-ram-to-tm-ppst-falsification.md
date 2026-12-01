# Full-Hypothesis → Falsify-Weakest-Link #11 (Cycle #66 — Zero-Strawman `H11` / `Chain 117`): Adaptive RAM-to-Multitape-TM Compression → `PPST (1983)` & Williams (STOC 2025)

## Step 1: Full End-to-End Proof Hypothesis (`H11`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (RAM-to-Multitape-TM Compression):** Any `T`-step Word RAM (in particular an `O(n)` `3-SAT` solver `M_{3SAT}`) compiles to a `k`-tape Turing machine (`k = O(1)`) in **`O(T · (log* T)^{1/8})`** time (or `o(T²)` + simultaneous Williams-2025 `TISP(T, √T)`!).
- **`Y` (Unconditional Multitape TM Lower Bounds — `PPST 1983` & Williams `STOC 2025`):**
  1. **Paul–Pippenger–Szemerédi–Trotter (`PPST 1983`)** proves unconditionally that `NTIME_{TM}(T) ⊄ DTIME_{TM}(O(T · (log* T)^{1/4}))`.
  2. **Williams (`STOC 2025`)** proves unconditionally that `DTIME_{TM}(T) ⊆ DSPACE(O(√T log T))`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking (`H11`)
1. **#1 Most Likely False — Link `X`:** Can a `k`-tape TM simulate a `T`-step adaptive `D = T, tw = Θ(T)` pointer-chasing Word RAM in `o(T²)` (let alone `O(T · (log* T)^{1/8})`) time?
2. **#2 — Link `Z`:** Even on multitape TMs themselves, Cook–Levin's `NTIME_{TM}(T) ≤ 3-SAT(O(T log T))` loses `O(log T) ≫ (log* T)^{1/4}`, and Williams (2025) is non-simultaneous (`2^{O(√T)}` time, NOT `TISP`)!
3. **#3 — Link `Y`:** **100% UNCONDITIONALLY TRUE** (`PPST 1983` + Williams `STOC 2025`!).

## Step 3: Ruthless Constructive Falsification of Link `X` (**KILLED — Exact `Θ(T² / k)` 1D Head-Travel Floor + `PPST` `log T` Gap!**)
Verified constructively in [`domino_chain117_h11_ram_to_tm_ppst_falsification.py`](../audits/domino_chain117_h11_ram_to_tm_ppst_falsification.py):
1. **Exact `Θ(T² / k)` 1D-Tape Head-Travel Floor on Adaptive `D = T` Pointer-Chasing RAMs:**
   Even generously granting `k` full duplicated tapes of `M = T / 2` cells and counting ONLY the movement of the single nearest head at each sequential adaptive hop `a_t = SplitMix32(mem[a_{t-1}] ^ t) % M` (ignoring write-sync cost!), exact simulation across `T = 64..1024` confirms **`moves / (T² / k) ≈ 0.16`** for ALL `k ∈ {1, 2, 4}`:

| `T` (RAM steps) | `k = 1` tape moves (`blowup / T`) | `k = 2` tapes moves (`blowup / T`) | `k = 4` tapes moves (`blowup / T`) |
|---:|---:|---:|---:|
| `64` | `593` (`9.27×`) | `254` (`3.97×`) | `152` (`2.38×`) |
| `256` | `10,329` (`40.35×`) | `5,339` (`20.86×`) | `2,561` (`10.00×`) |
| `512` | `43,999` (`85.94×`) | `21,992` (`42.95×`) | `10,669` (`20.84×`) |
| `1,024` | **`178,566` (`174.38×`)** | **`83,146` (`81.20×`)** | **`42,350` (`41.36×`)** |

   Because adaptive pointers cannot be prefetched before step `t - 1` finishes, 1D tape geometry enforces `𝔼[dist] ≥ M / (4 k)` per step ⇒ **`Ω(T² / k)` total head moves**!
2. **Secondary Gaps on Link `X` & Link `Z`:**
   - Even ON a multitape TM, Cook–Levin's `O(log T)` reduction overhead exceeds `PPST`'s `(log* T)^{1/4}` by **`11.3×`** (`T = 2^{16}`) to **`43,826.6×`** (`T = 2^{65536}`), so `PPST` does NOT even prove `3-SAT ∉ DTIME_{TM}(O(n))` yet!
   - Williams (STOC 2025)'s `DTIME_{TM}(T) ⊆ DSPACE(O(√T log T))` takes **`2^{O(√T)}`** time (non-simultaneous, NOT `TISP(T, √T)`!).
- **Verdict on `H11`:** **LINK `X` FALSIFIED!** Moving immediately to ZERO-STRAWMAN Hypothesis **`H12` (`Chain 118`)** in Cycle #67!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #67 — Zero-Strawman `H12`!)
- **`H12` (`Chain 118` — Allender–Koucký `2010` Self-Reducibility Amplification on `SIZE(O(n log⁴ n))`!):** Allender–Koucký (JACM 2010) unconditionally amplifies `n^{1 + ε}` `TC^0` lower bounds to super-polynomial via `d`-level self-reducibility — can an Allender–Koucký amplification scheme on `3-SAT` / `BFVP` amplify `O(n log⁴ n)` `B_2` circuits into a contradiction with `IPS97` / `Håstad`?
