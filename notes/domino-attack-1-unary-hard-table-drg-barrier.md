# Domino Attack #1 (Chain 1): Depth-Robustness & Word-Crypto Barrier Against Unary Hard-Table Compression

**Target Domino (Chain 1):** Prove an unconditional nonuniform compression `s + q ≤ M / (log M)^{B+1}` for every fixed unary `O(M / log M)`-step deterministic word RAM outputting `Y_m ∈ {0, 1}^M` (which, combined with [output-linear-hard-tables.md](output-linear-hard-tables.md), would immediately imply `3-SAT ∉ DTIME_RAM(O(n))`).

**Verdict:** **BLOCKED by the Depth-Robust Memory-Hard Function (DRG / Random-Oracle) Barrier** → **Spawned Chain 5**.

## Exact Barrier Argument

Let `M = 2^m`, word width `w = 10 m = Θ(log M)`, and `T = M / w = Θ(M / log M)` word steps.
1. **Explicit `O(1)`-step in-degree-2 DRG (`det_exp` / DRSample):** By Erdős–Graham–Szemerédi (1975) and Alwen–Blocki–Pietrzak (2017, DRSample), there exist explicit in-degree-2 DAGs on `T` vertices (`parents(i) = {i - 1, p(i)}` with `p(i)` computable in `O(1)` native word steps from `i`) that are `(e, d)`-depth-robust with `e = Ω(T / log T)` and `d = Ω(T)`.
2. **Unary RAM Instantiation:** Define a fixed `O(T) = O(M / log M)`-step unary word RAM computing `X_i = H(i, X_{i-1}, X_{p(i)})` (`w`-bit words) and outputting `Y_m = (X_0, ..., X_{T-1})`, where `H` is a random oracle (or any `O(1)`-word-step cryptographic mixing function on `10 m`-bit words, e.g., Speck / SplitMix64 / 4-round multiply-XOR-shift Feistel).
3. **Matching `(s, q)` Lower Bound:** Any evaluator with advice `s` bits can effectively pre-store at most `O(s / w)` vertices of `G`. Whenever `s < c_1 · e · w = Ω(T / log T · log T) = Ω(M / log M)` bits, deleting the pre-stored vertices still leaves a directed path of length `d = Ω(T) = Ω(M / log M)` whose endpoint requires `q = Ω(M / log M)` sequential calls to `H`. Thus:
   $$s + q = \Omega\!\left(\frac{M}{\log M}\right) \gg \frac{M}{(\log M)^B} \quad \text{for EVERY } B \ge 2$$
   (and even beats the quadratic-SAT target `M^{1/4} / polylog` by `M^{3/4}`!).

## Experimental Verification ([`audits/domino_chain1_attack.py`](../audits/domino_chain1_attack.py))

On a 100% deterministic `O(1)`-instruction unary RAM DAG (`det_exp`: `g = ((i * 2654435761) >> 16) % bit_length(i)`):
- At `T = 2048` (`log_2 T = 11`), Valiant's `s = 2`-bit block cut removes `386` vertices (`18.8%`) yet leaves `depth = 442` and `max_cone = 686` (`33.5%`).
- Under adaptive longest-path-midpoint deletion at budget `e = ⌊T / (2 log_2 T)⌋`:

| `T` | `log_2 T` | `e = ⌊T / (2 log_2 T)⌋` | `depth(G \ C)` | `depth / T` | `max_cone(G \ C)` | `cone / T` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 8 | 16 | 146 | 0.570 | 203 | 0.793 |
| 512 | 9 | 28 | 372 | 0.727 | 456 | 0.891 |
| 1024 | 10 | 51 | 750 | 0.732 | 919 | 0.897 |
| 2048 | 11 | 93 | 1543 | 0.753 | 1871 | 0.914 |
| 4096 | 12 | 170 | 2848 | 0.695 | 3760 | 0.918 |

## Consequence & Bypass (**Chain 5**)

Proving Chain 1's Domino unconditionally would refute the existence of **any** `O(1)`-word-step memory-hard mixing function on `O(log M)`-bit words (and is outright false in the Random Oracle Model). To bypass this wall, **Chain 5** targets the **specific structure of a `3-SAT` solver's execution trace** on locally-indexed UNSAT formulas `F_x`, rather than arbitrary unary RAMs.
