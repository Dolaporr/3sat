# Route A & Route B/C Unrestricted-RAM Breakthrough Thresholds & Compact RAM-to-DIMACS Compilers

**Batch 189 (Wave 31 Moonshot #4)** — Pure Lean 4.19.0 core formalization (`456` lines, zero imports, zero warnings):
- Proof: [`lean/RouteABBreakthroughThresholdsAndCompactCompilers.lean`](../lean/RouteABBreakthroughThresholdsAndCompactCompilers.lean)
- Audit: [`audits/route_ab_breakthrough_thresholds_audit.py`](../audits/route_ab_breakthrough_thresholds_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof formalizes the exact quantitative breakthrough thresholds for BOTH remaining routes to an unconditional superlinear unrestricted-RAM `3-SAT` time lower bound (Route A and Route B/C), together with all core theorems of:
- `notes/compact-compilers-and-linear-sat-time.md`
- `notes/what-any-proof-of-superlinear-sat-time-must-get-past.md`

### 1. Route B Compact-Compiler Breakthrough Threshold (`β + a < 1` & `o(s log s)`)
- `long_occurrence_block_packing`: Distinct starts of `> h`-byte decimal names lie in strictly distinct `h`-byte blocks (`i / h < j / h`), capping long-name assignment slots at `M / h + 1`.
- `rolling_hash_collision_free_base_exists`: Constructive finite pigeonhole proving that over any prime `p > numPairs · degBound`, there exists a base `a* < p` avoiding ALL hash collisions across all equal-length distinct-name pairs.
- `clock_halving_rounds_bound` & `compact_compiler_power_trade_threshold`: Self-iterated halving `t_r · 2^r ≤ t_0` drops `C n^2` below `n^{3/2}` in `⌈2 log₂(n + 2)⌉` rounds whenever compiler output length `O(s L^β)` satisfies `β + a < 1` (and `o(s log s)` at `a = 0`).
- `odd_dvd_of_dvd_pow2_mul` & `count_preserving_odd_part_lb`: Unconditional `Ω(s log² s)` lower bound for EVERY count-preserving / parsimonious compiler (`mult · (2^B - 1) = 2^{V - v} K'`, `K' ≤ 2^v`, `B ≥ 2` forces **`B ≤ v`** regardless of `V`, `mult`, or time assumptions!).

### 2. Route A Characteristic-Sensitive Trivalent-Network Breakthrough Threshold (`K > c_sim`)
- `routeA_volume_beats_ram_simulation`: Any lower bound `V_net ≥ c_lb · N · L^K` with `K > a + c_sim` refutes every `O(N · L^a)` deterministic RAM once `C_sim < c_lb · L^{K - a - c_sim}`.
- `routeA_characteristic_sensitivity_mandatory`: Proves why ANY Route A breakthrough MUST separate `𝔽_2` from `𝔽_3`: since `G_d = [AB = C over 𝔽_3]` has an `O(d² log² d)` (`K = 2`) network over `𝔽_3` and Price/List-Distinctness cap at `K = 1`, while known RAM simulations have `c_sim = 2` (linear projection) and `c_sim = 3` (journal projection), only a characteristic-sensitive `𝔽_2` bound with **`K ≥ 3`** (`K ≥ 4` for journal projection) crosses the superlinear RAM threshold!

### 3. Route B/C Barrier-Survival & Non-Description-First Alternation Threshold (`s > k(a + 3)`)
- `signed_window_barrier_d_arithmetic`: Exact cleared Barrier (d) signed-window exponent check (`5/6 < 1` at `c = r = 1, e = d = 1/3, b = 1/2`).
- `k_block_alternation_speedup_contradicts_J`: Any non-algebrizing, non-description-first `k`-block alternating speedup `Σ_k TIME[C_alt · n² / L^s]` of the deterministic diagonal `J` with **`s > k · (a + 3)`** unconditionally refutes `3-SAT ∈ DTIME_RAM[O(N · L^a)]`!

## Scope & Scientific Honesty
These theorems establish the exact sufficient quantitative thresholds for Route A (`K > c_sim` over `𝔽_2`) and Route B/C (`β + a < 1` non-parsimonious compact compiler, or `s > k(a + 3)` non-description-first `k`-block alternation speedup of `J`), alongside the unconditional `Ω(s log² s)` barrier against parsimonious compilers. Neither the Route A lower bound (`K ≥ 3`) nor the Route B/C non-algebrizing speedup/compiler has yet been constructed.
