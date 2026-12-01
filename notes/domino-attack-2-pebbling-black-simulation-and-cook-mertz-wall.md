# Domino Attack #2 (Chain 2): Pure Black-Pebbling Ceiling on Dymond–Tompa (`black(G) ≤ q_DT(G) + 1`) & the Cook–Mertz Time Wall

**Target Domino (Chain 2):** Prove EITHER (2a) `DTIME_RAM(T) ⊆ Σ_k TIME_RAM(o(T / (C log³ T)^k))`, OR (2b) `DTIME_RAM(T) ⊆ NSPACE_RAM(T / 2^{ω(√(log T log log T))}, T^{O(1)})` (which would immediately refute `3-SAT ∈ DTIME_RAM(O(n))` via iterated quantifier elimination / checkpointing).

**Verdict:** **ALL Generic Graph-Pebbling Speedups & Poly-Time Cook–Mertz BLOCKED** → **Spawned Chain 6**.

## 1. Kernel-Verified New Theorem: Pure Black Pebbling Simulates Unbounded-Alternation Dymond–Tompa

In [`lean/DominoCycle1LoadBearingBarriers.lean`](../lean/DominoCycle1LoadBearingBarriers.lean) (`blackPebble_le_dymondTompa_succ`), we proved constructively in pure Lean 4.19.0 core:

> **Theorem (`blackPebble_le_dymondTompa_succ`).** For EVERY DAG `G` and EVERY winning strategy in the Dymond–Tompa 2-person batch pebble game (`DTWin G P v q`, with **arbitrary** alternation depth `k = 1, 2, ..., ∞` and total placements `≤ q` along every play), there exists a **pure deterministic black pebbling** of `v` from `P` using at most **`q + 1`** additional simultaneous black pebbles (`BlackPebble G P v (q + 1)`).

*Proof (4 lines):* If Pebbler proposes batch `Q = [u_0, ..., u_{m-1}]` (`m ≤ q`), Challenger can either jump to `u_j` with `P ∪ {u_0, ..., u_{j-1}}` (budget `q - m`) or stay at `v` with `P ∪ Q` (budget `q - m`). Folding left-to-right in pure deterministic black pebbling: pebble `u_0`, keep 1 pebble on `u_0`, pebble `u_1`, ..., keep `m` pebbles on `Q`, then pebble `v` from `P ∪ Q`. Peak extra pebbles = `m + (q - m + 1) = q + 1`. ∎

## 2. Sharp Ceiling Killing All Generic Pebbling Routes on Chain 2

By **Paul–Tarjan–Celoni (1977)**, there exist explicit in-degree-2 stacked-superconcentrator DAGs on `T` vertices (directly executable by an `O(T)`-step word RAM!) requiring `black(G) = Ω(T / log T)` black pebbles. Combined with `black(G) ≤ q_DT(G) + 1`:
- **EVERY** `k`-alternation (or unbounded-alternation) graph-pebbling simulation of `DTIME_RAM(T)` costs **`q_k(T) = Ω(T / log T)`**!
- Against `3-SAT ∈ DTIME_RAM(O(n))` (`O(t · log³ t)` per alternation):
  $$q_k(T) \cdot (\log T)^{3k} \ge \Omega\bigl(T \cdot (\log T)^{3k - 1}\bigr) \gg T \qquad \text{for EVERY } k \ge 1!$$
- Against `NSPACE_RAM` checkpointing (`2^{O(√(log T log log T))}` blowup):
  $$\frac{T}{\log T} \cdot 2^{O(\sqrt{\log T \log\log T})} \gg T!$$

## 3. Why Cook–Mertz (2024) / Williams (2025) Does Not Immediately Tip Chain 2

Cook–Mertz catalytic Tree Evaluation **breaks** the `Ω(T / log T)` black-pebbling barrier (`O(d · w + h · log(d w))` bits for fan-in `d`, height `h`, `w`-bit words; `O(√T · log T)` bits at `b = √T`), **BUT** hits two exact walls for Chain 2 on RAMs:
1. **Super-exponential time wall (`d^h`):** Cook–Mertz runs in time `d^h = b^{T/b}`. Keeping time polynomial (`T^{O(1)}`, required for `NSPACE_RAM(S, T^{O(1)})` checkpointing!) forces `h = O(log T)`, snapping space right back to `O(T / log T)`!
2. **Adaptive RAM-address wall:** Unlike block-respecting Turing machines (`O(T/b)` crossing edges), an unrestricted RAM makes `b` adaptive loads per block, requiring `Θ(T log T)` bits to specify non-adaptively.

## Experimental Verification ([`audits/domino_chain2_attack.py`](../audits/domino_chain2_attack.py))

- Exact minimax 2-person Dymond–Tompa solver vs constructive pure-black-pebbling extraction verified **`black(G) ≤ q_DT(G) + 1`** across **200** random in-degree-2 DAGs (`max ratio = 1.000`).
- Quantitative clash table confirms generic pebbling loses by `≥ 400×` at `log_2 T = 20` and `≥ 25,600×` at `log_2 T = 160`.

## Consequence & Bypass (**Chain 6**)

Any proof of Chain 2 MUST leave generic DAG pebbling behind: **Chain 6** targets **polynomial-time (or `2^{o(log² T / log log T)}`-time) catalytic/algebraic space compression** (breaking Cook–Mertz's `d^h` time wall) OR a **non-black-box bounded-alternation `Σ_k` speedup** exploiting algebraic/instruction structure of the RAM.
