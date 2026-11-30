# First-Principles Pure-`Nat` Andreev (1987) $\Omega(n^{5/2} / \log^{O(1)} n)$ De Morgan Formula Lower Bound: Breaking Khrapchenko's Quadratic $n^2$ Barrier Unconditionally! (Batch 80)

## 1. Objective & Breakthrough

In Batches 75 and 77 we proved unconditional $\Omega(n^{3/2})$ (Subbotovskaya shrinkage) and exact tight $n^2$ (Khrapchenko / Karchmer–Wigderson) De Morgan formula lower bounds for `PARITY`. Since `PARITY` admits an explicit $O(n^2)$ De Morgan formula (and Khrapchenko's method itself cannot exceed $n^2$ for any Boolean function!), breaking the quadratic $n^2$ barrier requires combining **random-restriction shrinkage** with **Shannon counting** on an explicit universal truth-table-indexed function.

Batch 80 proves **Andreev's (1987) unconditional $\Omega\!\left(\frac{n^{5/2}}{(\log n)^{3/2}(\log\log n)^{5/2}}\right)$ De Morgan formula lower bound** **100% from first principles in pure `Nat`**, with **ZERO Mathlib, ZERO real numbers, ZERO probability measure, ZERO factorials/binomials, and ZERO Classical axioms**!

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/AndreevSuperQuadraticFormulaBound.lean`](../lean/AndreevSuperQuadraticFormulaBound.lean) — pure Lean 4.19.0 core (zero Mathlib, zero `sorry`, zero warnings, zero global/Classical axioms).
- **Executable audit:** [`audits/andreev_super_quadratic_formula_audit.py`](../audits/andreev_super_quadratic_formula_audit.py) — exits 0 (`200/200` random prefix-code & base-$B$ round-trips, exact falling-factorial block-kill counting & Bernoulli decay, and dyadic super-quadratic crossover table).

## 3. Core Machine-Checked Theorems

1. **Constructive Prefix Coding & Shannon Counting (`decodeDM_encodeDM`, `exists_uncovered_nat`, `exists_hard_truth_table`):**
   - Eliminates constants (`elimConst_spec`) without increasing `leafSize`, encodes every `constFree` formula on $< m$ variables via a prefix-free Polish code of exact length $2 \cdot \mathrm{leafSize}(\varphi) - 1$ over alphabet $B = 2m + 4$, and packs it injectively into $< B^{2L}$ (`packBase_lt`, `unpackBase_packBase`).
   - By constructive list pigeonhole (`exists_uncovered_nat`, zero Classical axioms!), whenever $2m + 4 \le 2^k$ and $2k < 2^m$, there exists a concrete truth-table bitmask $t < 2^{2^m}$ such that **every** De Morgan formula on $< m$ variables computing `truthTableOf t` satisfies
     $$2^m \le 2k \cdot \mathrm{leafSize}(\varphi).$$
2. **Universal `size2` Subbotovskaya Ordered-Deletion Shrinkage (`cleanDM_spec`, `subbotovskaya_one_step_size2`, `sumSeqSize2_sq_bound`):**
   - Defines a 100% computable fuel-bounded Subbotovskaya cleaner `cleanDM` (well-founded on `dmRank = 2*leafSize + nodeCount`) and truncated leaf size `size2 φ := if leafSize φ ≤ 1 then 0 else leafSize φ`, making Subbotovskaya's 1-step $(2|V|-3)$ shrinkage hold **unconditionally for every clean formula of every size** (including sizes `0` and `1`!).
   - Telescoping with `(2k - 3)^2 * k^3 ≤ (2k)^2 * (k - 1)^3` (`subbotovskaya_cubic_step`) over all `totalSeqsVal steps K` ordered deletion sequences gives:
     $$(\mathrm{sumSeqSize2}\;\mathrm{steps}\;\varphi\;V)^2 \cdot |V|^3 \le (\mathrm{totalSeqsVal}\;\mathrm{steps}\;K)^2 \cdot K^3 \cdot (\mathrm{leafSize}\;\varphi)^2.$$
3. **Exact Pure-`Nat` Block-Kill Falling-Factorial Identity & 3/4 Survival Guarantee (`count_blockKilled_exact`, `bernoulli_half_pow`, `count_allBlocksAlive_ge_three_quarters`):**
   - Proves the exact identity `countPredSeqs (blockKilled i r) steps V * falling |V| K = totalSeqsVal steps K * falling (|V| - c) K`, combines it with `falling (M - r) K * M^K ≤ falling M K * (M - r)^K` (`falling_ratio_le_pow`) and pure-`Nat` Bernoulli decay `2 * (m - 1)^m ≤ m^m` (`bernoulli_half_pow`), and proves by union bound that for $K = m \cdot d$ with $2^d \ge 4m$, **at least $3/4$ of all ordered deletion sequences preserve at least one live variable in every single parity block**!
4. **Andreev's Super-Quadratic Lower Bound (`andreev_demorgan_general_lb`, `andreev_demorgan_dyadic_n5_lb`, `andreev_beats_every_quadratic_c`):**
   - On the concrete Andreev function `andreevEval m r ρ := ρ (m * r + bitMaskVal m (blockParity r ρ))`, fixing the $2^m$ truth-table variables to $t$ and collapsing every surviving good sequence down to 1 variable per block (`andreev_good_seq_size_lb`) yields:
     $$9 \cdot (2^m)^2 \cdot (m \cdot r)^3 \le 64 \cdot k^2 \cdot (m \cdot d)^3 \cdot (\mathrm{leafSize}\;\varphi)^2.$$
   - For dyadic parameters $m = 2^q$ ($q \ge 3$), $r = 2^{2^q - q}$, with **exact** input length $n = 2^{2^q + 1}$ ($m = \log_2(n/2)$, $q = \log_2\log_2(n/2)$):
     $$9 \cdot n^5 \le 2048 \cdot (q + 2)^5 \cdot (2^q)^3 \cdot (\mathrm{leafSize}\;\varphi)^2.$$
   - **Strictly beats every quadratic bound (`andreev_beats_every_quadratic_c`):** for **every** $c \in \mathbb{N}$, there exists $q \ge 3$ ($n = 2^{2^q + 1}$) such that every De Morgan formula computing `Andreev` on $n$ bits satisfies **$c \cdot n^2 < \mathrm{leafSize}(\varphi)$**!

## 4. Honest Scientific Scope & Open Barrier

This is an unconditional super-quadratic $\tilde{\Omega}(n^{2.5})$ lower bound for **De Morgan Boolean formulas** (fan-out 1 over $\{\land, \lor\}$ with literals), breaking both linear bounds and Khrapchenko's $n^2$ barrier. Extending superlinear lower bounds from formulas (tree-structured DAGs) to **general fan-out circuits** (DAGs with gate reuse) or **unrestricted deterministic abstract RAMs** for 3-SAT remains one of the central open problems in complexity theory.
