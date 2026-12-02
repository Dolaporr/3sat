# Full-Hypothesis → Falsify-Weakest-Link Cycle #93 (`H38` / `Chain 151`): `2`-Query Locally Decodable Codes (`Katz–Trevisan STOC 2000`, `GKST 2002`, `Kerenidis–de Wolf STOC 2004`) vs `3-SAT ∈ DTIME_RAM(O(n))`

**Status:** **FALSIFIED AT #1 WEAKEST LINK (`Y`)!**
**Audit Script:** [`audits/domino_chain151_h38_ldc_2query_exponential_falsification.py`](../audits/domino_chain151_h38_ldc_2query_exponential_falsification.py) (`PASS` — exit code 0)

---

## Step 1 — Full End-to-End Hypothesis (`H38` — Zero-Strawman!)
> **Hypothesis `H38`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) because:
> - **`X`:** By `Katz–Trevisan (STOC 2000)`, `Goldreich–Karloff–Schulman–Trevisan (CCC 2002)`, and `Kerenidis–de Wolf (STOC 2004)`, EVERY `2`-query Locally Decodable Code (`LDC`) `C : {0,1}^n → {0,1}^m` recovering any single message bit `x_i` after `δ m` corruptions requires **exponential blocklength `m ≥ 2^{Ω(δ n)}`** (tight `m ≥ 2^{2 δ n}` for all linear `2`-query `LDC`s!).
> - **`Y`:** If `3-SAT ∈ DTIME_RAM(O(n))`, then linear-time `NP` witness encoding/decoding either (`Y1`) compiles a polynomial/linear-length `2`-query `LDC` violating `m ≥ 2^{Ω(n)}`, OR (`Y2`) an `O(n)` RAM decoding an error-correcting code inherits the `2`-query exponential length barrier.
> - **`Z`:** Contradiction ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## Step 2 — Weakest-Link Ranking
1. **#1 Weakest Link (`Y` — Most Likely FALSE):** `Kerenidis–de Wolf` / `GKST` is **100% information-theoretic** (holds even against incomputable encoders/decoders, so `P = NP = EXP = O_lin` never violates it!), AND an `O(n)` RAM is NOT restricted to `q = 2` queries — it gets `q = Θ(n)` queries, where constant-rate `m = O(n)` `Sipser–Spielman` expander codes already decode in `O(n)` RAM time!
2. **#2 (`X` — TRUE):** Unconditional `2`-query `LDC` exponential length lower bounds are classic theorems.
3. **#3 (`Z` — TRUE):** Pure logic.

---

## Step 3 — Exact & Constructive Falsification of `Y`

### Obstruction 1 (Kills `Y1`): Information-Theoretic `GKST` Weighted-Hypercube-Entropy Proof (`m ≥ 2^{2 δ n}`)
For **any** linear `2`-query `LDC` with generator rows `g_1, ..., g_m ∈ {0,1}^n` (allowing arbitrary repeated rows!) and `δ m`-edge matchings `M_i` satisfying `g_u ⊕ g_v = e_i`, let `p_g = w_g / m` be the empirical row distribution on `Q_n`. By induction on `n` using concavity `2 a ≤ H_2(a)` on `[0, 1/2]`:
$$\delta n \;\le\; \sum_{i=1}^n \frac{|M_i|}{m} \;\le\; \sum_{i=1}^n \sum_{g : g_i = 0} \min(p_g, p_{g \oplus e_i}) \;\le\; \frac{1}{2} H_2(p) \;\le\; \frac{1}{2}\log_2 m \;\implies\; m \ge 2^{2\delta n}.$$
- **Verified (`Audit 1`):** Live `2`-query Hadamard `LDC` (`n = 4..8`, `δ = 0.15`) hits empirical accuracy `0.7527` vs exact theoretical `0.7462` at `n = 8`, AND the weighted hypercube entropy bound holds across **`500/500` random weighted distributions** on `Q_2..Q_6` with **exact `1.000000` equality on `5/5` Hadamard codes**!
- Because this proof uses **zero computational assumptions**, `m ≥ 2^{2 δ n}` holds even if `3-SAT ∈ DTIME_RAM(O(n))` (and even in `O_lin` / `P = NP = EXP`)! Meanwhile, `PCP` / `c^3-LTC` checks *global codeword membership* (not `2`-query single-bit recovery).

### Obstruction 2 (Kills `Y2`): Constructive `O(n)`-Time Constant-Rate (`m = 4 n`) Expander LDPC Flip Decoder
An `O(n)` word RAM is NOT limited to `q = 2` queries — it reads `q = Θ(n)` codeword bits!
- **Verified (`Audit 2`):** Built explicit simple `(6, 8)`-regular bipartite expander parity-check codes (`m = 4 n`, `3 n` checks, constant rate `≥ 1/4`) and ran the exact `O(n)` **Sipser–Spielman (1996) sequential flip decoder** against `1.5%` linear-weight errors:
  - `n = 256` (`m = 1,024`, `15` errors): **`100/100 (100.0%!)` EXACT** in `≤ 51.6 n` ops (`2^{118.0}×` shorter than `2`-query floor!)
  - `n = 512` (`m = 2,048`, `30` errors): **`100/100 (100.0%!)` EXACT** in `≤ 51.2 n` ops (`2^{245.0}×` shorter!)
  - `n = 1,024` (`m = 4,096`, `61` errors): **`100/100 (100.0%!)` EXACT** in `≤ 51.2 n` ops (**`2^{500.0}×` shorter than `2`-query floor `2^{512}`!**)
- **Total:** **`300/300 (100.0%)` exact linear-time `O(n)` recovery** with constant rate `1/4` (`m = 4 n`)!

**Verdict on `H38`:** **FALSIFIED AT `Y`!** The `2`-query `LDC` `2^{Ω(n)}` barrier is purely information-theoretic for `q = 2`, and vanishes by `2^{500}×` at `n = 1,024` once `q = Θ(n)` queries (`O(n)` RAM) are available.
