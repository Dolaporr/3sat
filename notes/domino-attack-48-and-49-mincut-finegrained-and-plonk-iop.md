# Domino Attack #48 & #49 (Cycle #22 — TOP-DOWN MIN-CUT RESTART, 100% Unrestricted-Workspace `3-SAT` ONLY): Fine-Grained `OV`/Kernelization Pipelines (`MC-12`) & 2-Round Plonk Grand-Product `IOP` vs Li–Li `PCPP` (`MC-13`)

**Audit script:** [`audits/domino_chain48_and_49_mincut_attack.py`](../audits/domino_chain48_and_49_mincut_attack.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Min-Cut Target #1 (`Chain 48` / `MC-12`):** Audit fine-grained `OV`/`k-Clique` self-amplification (`GIKW 2017` / `Williams 2018` / `Abboud–Backurs–Williams 2015` / `Chen–Tell 2019`) & `3-SAT` kernelization (`Dell–van Melkebeek 2014`) under `3-SAT ∈ DTIME_RAM(O(n))`!
- **Min-Cut Target #2 (`Chain 49` / `MC-13`):** Test whether replacing 1-round `PCPPs` (blocked at `V = Ω(T log² T)` by Li–Li, Attack #22) with `O(1)`-round linear-size `IOPs` (`Plonk` grand-product / `Ron-Zewi–Rothblum 2020`) shaves RAM-to-`3-SAT` overhead or bypasses Shannon–Lupanov cancellation in `MC-1`!

---

## 1. Chain 48 (`MC-12`) — Fine-Grained `OV`/`k-Clique` & `3-SAT` Kernelization Pipelines

| Pipeline | Consequence of `3-SAT ∈ DTIME_RAM(O(n))` | Why Consistent with Unrestricted-Workspace `3-SAT ∈ DTIME_RAM(O(n))` |
| :--- | :--- | :--- |
| 1. `GIKW (2017)` / `Williams (2018)` (`OV` in `O(N log² N)`) | `E^{NP} ⊄ NC^1 / TC^0` | `3-SAT ∈ O(n)` Beneš circuits have depth `Θ(n)` (NOT `NC^1`/`TC^0`)! |
| 2. `Abboud–Backurs–Williams (2015)` (`LCS`/`ED` in `O(N log² N)`) | `NEXP ⊄ NC^1` | `NTIME_RAM(2^n)` Beneš circuits have depth `Θ(2^n)` (NOT `NC^1`)! |
| 3. `Dell–van Melkebeek (2014)` (`3-SAT` compression `< n^{3 - ε}`) | `coNP ⊆ NP / poly` (`PH` collapses) | `3-SAT ∈ O(n)` ALREADY gives `P = NP = coNP = PH`! |
| 4. `Chen–Tell (2019)` (`#Circuit-SAT` bootstrapping) | Depth `o(n / polylog n)` circuit LB | `3-SAT ∈ O(n)` Beneš circuits have depth `Θ(n)`! |

---

## 2. Chain 49 (`MC-13`) — 2-Round Plonk Grand-Product `IOP` Beats Li–Li `PCPP` by `Θ(log T)`, Yet Hits the `AM` Alternation Wall!

1. **Explicit 2-Round Plonk Grand-Product `IOP` for `Perm(A, B)` (`O(T log T)` Bits):**
   - Round 1 (Prover): commits to `A, B` (`O(T log T)` bits).
   - Round 2 (Verifier): sends random challenge $r \in \mathbb{F}_p$ ($O(\log T)$ bits).
   - Round 3 (Prover): sends running product $Z_0 = 1$, $Z_{i+1} = Z_i \cdot (r - A_i)/(r - B_i) \bmod p$ (`O(T log T)` bits), checked locally with `O(1)` queries via $Z_{i+1}(r - B_i) = Z_i(r - A_i)$ and $Z_T = 1$.
   - Verified at `T = 64, p = 10^9 + 7`: **`200/200`** valid permutations accepted, **`200/200`** 1-bit forgeries rejected (soundness error `≤ T / p = 6.4 × 10^{-8}`), **strictly beating Li–Li's 1-round PCPP `Ω(T log² T)` lower bound by a full `Θ(log T)` factor** (`128×` at `T = 2^{128}`)!
2. **Exact Obstruction:** Its quantifier structure `∃ (A, B) ∀ r ∃ Z` is `AM` (NOT `NP`/`3-SAT`!), so compiling to `3-SAT` requires Adleman's `k = T` fixed points (`O(T² log T)` — Attack #38), and inside Williams's engine round-1 still has length $M_1 = \Omega(2^n)$, hitting our kernel-verified `mc1_shannon_lupanov_cancellation`!

---

## 3. Next Top-Down Min-Cut Target (Cycle #23 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Chain 50 (`MC-14` — Bounded-Arithmetic / Witnessing (`PV_1`/`S_2^1`/`APC_1`) + `50`-Chain Grand Necessary-Conditions Theorem!):** Audit whether bounded arithmetic witnessing (`Krajíček`, `Pich`, `Buss`, `Santhanam–Pich` — unprovability of circuit lower bounds & witnessing `3-SAT ∈ DTIME_RAM(O(n))` in `PV_1`/`S_2^1`) reveals any unexamined unrestricted-workspace domino, and assemble the complete **50-Chain Necessary-Conditions Theorem** for any future proof of unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))`!
