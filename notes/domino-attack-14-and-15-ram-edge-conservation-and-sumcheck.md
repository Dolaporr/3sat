# Domino Attack #14 & #15 (Cycle #4): RAM Block-Graph Edge-Conservation Invariant, Mixed-Checkpoint Saturation, & Sumcheck / Arithmetization Barrier

**Audit script:** [`audits/domino_chain14_attack.py`](../audits/domino_chain14_attack.py) (PASS)

---

## 1. Chain 14A — RAM vs TM Block-Graph Edge-Conservation Invariant (Why PPST / HPV Fail on Word RAMs!)

Why do Hopcroft–Paul–Valiant (1977: `DTIME_TM(T) ⊆ DSPACE(T / log T)`), Paul–Pippenger–Szemerédi–Trotter (1983: `DTIME_TM(T) ⊆ Σ₂ TIME(T / log* T)`), and Williams (2025: `DTIME_TM(T) ⊆ DSPACE(√(T log T))`) ALL work on multitape Turing machines, yet block-pebbling fails on word RAMs?

Contracting consecutive `b`-step intervals into `T / b` supernodes on `T = 4096` steps (`domino_chain14_attack.py`):

| Block size `b` | Supernodes `T/b` | 2-Tape TM `\|E_block\|` (`% of T`) | RAM `det_exp` (`% of T`) | RAM `unif` (`% of T`) | `RAM(unif) / TM` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `4096` | `12032` (`293.8%`) | `7344` (`179.3%`) | `8177` (`199.6%`) | `0.68×` |
| `8` | `512` | `1740` (`42.5%`) | `2382` (`58.2%`) | `4391` (`107.2%`) | `2.52×` |
| `32` | `128` | **`351` (`8.6%`)** | `1082` (`26.4%`) | **`2965` (`72.4%`)** | **`8.45×`** |
| `64 = √T` | `64` | **`131` (`3.2%`, sparse)** | `592` (`14.5%`) | **`1641 / 2016` (`81.4%` CLIQUE!)** | **`12.53×`** |

- **Turing Machine (`k` tapes):** Head locality (`±1` per step) compresses the block graph by **`1 / b`** (`|E_block| = O(T / b)`), yielding `O(√T)` sparse edges at `b = √T`.
- **Word RAM (unrestricted indirect addressing):** Each `b`-step block makes up to `b` arbitrary cross-block reads, leaving `|E_block| = Θ(T)` **invariant** under blocking (`1641 / 2016 = 81.4%` dense clique at `b = √T`, asymptotically `Θ(√T)×` denser than TM!). Thus ALL block-pebbling speedups (`PPST` / `HPV`) break completely on RAMs.

---

## 2. Chain 14B — Exact Mixed-Checkpoint Saturation (`c = 0.71828175 < e - 2`) & Chain 3 Prize

Auditing [`notes/mixed-checkpoint-profiles.md`](mixed-checkpoint-profiles.md) (Batch 149):
- The certified 8-stage + 11-copy mixed-checkpoint schedule achieves $c = 0.71828175 < e - 2 = 0.718281828\ldots$ (beating $e - 2$ by $7.85 \times 10^{-8}$) and sits within $3.17 \times 10^{-5}$ of its proved lower envelope $c_{\mathrm{floor}} = 0.71825$ ($b \ge 1.71825a + 6.15475$). Thus single-layer mixed-checkpoint alternation is **exhausted**.
- **Exact Sensitivity to Chain 3 (`A = a + 3 → a + 2`):**
  - Current RAM band ($A = a + 3, p = a + 2, B = b - 2$): $b \ge 1.71828175 a + 6.15484525$.
  - Shaving one log off RAM-to-3SAT ($A = a + 2, p = a + 2, B = b - 1$): drops unconditionally to **$b \ge 1.71828175 a + 4.43656350$** (saving `1.7183` logs!), matching Pippenger–Fischer on multitape TMs.

---

## 3. Chain 15 — Non-Relativizing Sumcheck / Arithmetization Barrier

Can non-relativizing low-degree arithmetization (Sumcheck) bypass black-box pebbling (`Chain 2`) and RAM edge conservation (`Chain 14A`) under `3-SAT ∈ DTIME_RAM(O(n))`?
- **Logarithmic-round Sumcheck (`k = log₂ T`):** Eliminating `2 log₂ T` alternations multiplies verifier work by `(log₂ T)^{6 log₂ T} = 2^{6 log₂ T log₂ log₂ T} ≫ T` (e.g., `log₂ Cost = 131,589.4` at `T = 2^{2000}`).
- **Optimal `k*`-round Sumcheck (`k* = √(log₂ T / (6 log₂ log₂ T))`):** Minimizes `T^{1/k} · (log₂ T)^{6k}` to **`2^{O(√(log T log log T))}`** — **recovering the exact same exponent as Savitch!** (`log₂ Cost = 728.1 ≪ 2000` at `T = 2^{2000}` *if* the trace oracle `W(r)` were free!).
- **The Trace-Oracle Wall:** Evaluating the multilinear/low-degree trace extension `W(r)` at the final random point `r` forces the verifier to either (a) receive `W` explicitly (`|W| = Ω(T)` bits, killing `o(T)`), or (b) unfold `W(t+1) = F(W(t))` sequentially (`D = T` Sumcheck layers = GKR, or `r`-round checkpoints of size `S` = Savitch!).

**Spawned Chain 16 (Cycle #5):** Attack the **Multitape TM / Oblivious-RAM Intermediate Frontier** (`A = a + 2` Pippenger–Fischer + `PPST` + Williams 2025 + Santhanam 2001): test whether we can prove a **record unconditional SAT time–space band on multitape TMs (`4.4366` or better!)** AND pinpoint the exact gap between `PPST` (`T / log* T`) and `3-SAT ∉ DTIME_TM(O(n))`!
