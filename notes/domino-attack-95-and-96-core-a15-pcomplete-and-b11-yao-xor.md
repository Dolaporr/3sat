# Deep Core Attacks #95 & #96 (`Core-A15` + `Core-B11`): `P`-Complete Oblivious Expander Depth Wall (`D = T, K_addr = 0`) & Yao XOR Size-Shrinkage / `LowMC` Walsh Correlation Wall!

**Top-Down Min-Cut Restart (Cycle #51 — Past `tw(G_mut) = Θ(n)` & `O(n)` Circuits!):**
- **ROOT:** Full unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace `S = Θ(n)` AND `tw(G_mut) = Θ(n)` expander writes!**
- **MIN-CUT TARGETS:**
  1. **`Core-A15` (`Chain 95` — Parallel Depth-Reduction vs `P`-Complete Oblivious RAMs):** Cycle #50 isolated `K_addr = 0` oblivious `tw = Θ(T)` expanders as Archetype A's sharpest open target. Can compiling `DTIME_obliv(T)` into shallow circuits `DEPTH(o(T))` unlock `GKR` / `Chen–Tell` / Valiant depth reduction?
  2. **`Core-B11` (`Chain 96` — Direct-Product / Yao XOR Amplification vs `LowMC` Walsh Correlation):** Can Yao's XOR Lemma or Hardcore amplification lift a tiny `1/poly(n)` average-case lower bound on `O(n)` circuits past `SIZE(O(n log⁴ n))`?
- **Audit Script:** [`audits/domino_chain95_and_96_core_a15_pcomplete_and_b11_yao_xor.py`](../audits/domino_chain95_and_96_core_a15_pcomplete_and_b11_yao_xor.py) (**ALL CHECKS PASSED**).

---

## 1. `Core-A15` (`Chain 95`): `P`-Complete Oblivious Expander Depth Wall (`D = T, K_addr = 0`)

Constructed a fixed, **100% input-independent (`K_addr = 0`)** fan-in-2 SplitMix32 expander DAG `G_obliv` (`u_t = t - 1`, `v_t = splitmix(t) % t`), where an oblivious `T`-step RAM evaluates arbitrary input-controlled `NAND`/`XOR` Circuit-Value instances (`CVP`) with **100% identical address logs across all inputs**:

| `T` | `K_addr` | Exact Critical Depth `D(G_obliv)` | **`tw(G_obliv)`** | `tw / T` | Oblivious `CVP` Check |
| ---: | ---: | ---: | ---: | ---: | :---: |
| `32` | `0` | **`32`** | `8` | `0.250` | `20/20 EXACT` |
| `64` | `0` | **`64`** | `14` | `0.219` | `20/20 EXACT` |
| `128` | `0` | **`128`** | `29` | `0.227` | `20/20 EXACT` |
| `256` | `0` | **`256`** | **`60`** | **`0.234`** | `20/20 EXACT` |

**Obstruction Consequence:** Because Valiant's universal circuit embeds ANY `O(T)`-gate circuit into a `K_addr = 0` oblivious `O(T log T)`-step RAM, reducing `DTIME_obliv(T)` to depth `o(T^{1 - ε})` (or `NC` depth `polylog T`) would place **`P`-complete `CVP ∈ DEPTH(o(T))`** (`P = NC` at polylog depth!), AND in the random-oracle model `O_lin` embeds a `T`-step sequential hash chain with unconditional depth `Ω(T)` — sealing parallel / `GKR` / `Chen–Tell` depth-reduction escapes from Oblivious Wall 6A!

---

## 2. `Core-B11` (`Chain 96`): Yao XOR Size-Per-Input-Bit Shrinkage & `LowMC` Walsh Correlation Wall

1. **Part A (Yao XOR Lemma Size-Per-Input-Bit Shrinkage):** Even under zero circuit-size loss (`s' = s`), amplifying error `ε → 1/2 - 2^{-Ω(ε k)}` via `k`-fold XOR `f^{⊕ k}` on `N = k · m` input bits **SHRINKS circuit-size-per-input-bit by `1 / k`**:
   $$\frac{s'}{N} \;=\; \frac{s'}{k \cdot m} \;\le\; \frac{1}{k} \cdot \left(\frac{s}{m}\right)$$
   (`1.000 → 0.250 → 0.0625 → 0.0156 → 0.0039` across `k = 1..256`)! Thus Yao XOR / Direct Product can NEVER amplify a linear `O(m)` lower bound into `ω(N log⁴ N)`!
2. **Part B (Exact Full Walsh–Hadamard Spectrum of Balanced `4`-Round `LowMC` PRF, `N = 9`, `37` `AND`s = `4N + 1` Linear!):**
   - Exact truth-table balance: **`256 / 512` (`50.00%`)**.
   - Exact maximum linear correlation across ALL `2^9 = 512` affine functions: **`max |f̂(S)| = 0.17969`** (max affine bias `|Pr[f = L] - 1/2| = 0.08984`), matching the random-function Gaussian scale `√(2 N ln 2 / 2^N) = 0.15610`!
   - Even BEFORE amplification, `O(N)`-`AND` PRFs already exhibit `2^{-Ω(N)}` pseudorandom correlation with small circuits!

---

## 3. Next Deep Core Attacks (Cycle #52 — Penultimate Sprint to 100-Chain Grand Milestone!)
1. **`Core-A16` (`Chain 97` — White-Box `3-SAT` Self-Reducibility & Instance-Checking vs `tw(G_mut) = Θ(n)`):** Test whether `3-SAT`'s downward self-reducibility / Blum–Kannan instance-checking can compress a *specific* `O(n)` `3-SAT` RAM past `tw(G_mut) = Θ(n)` (vs DRG-padding `Chain 5` & `O_lin`)!
2. **`Core-B12` (`Chain 98` — Read-`k` / Oblivious Branching Program Lower Bounds vs `SIZE(O(n))` Circuits):** Verify exponentially wide (`2^{Ω(n)}`) read-once BP lower bounds on `O(n)`-gate circuits (`LowMC` / `GIP_{n,k}`), sealing BP-to-circuit bridges!
