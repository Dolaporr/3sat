# Domino Attack #3 (Chain 3): Nondeterministic Cut-Paste Equivalence to `k`-Pairs Network Coding (`Ω(T log² T)` Li–Li Barrier) vs `O(T log T log log T)` `Σ_2` Checking

**Target Domino (Chain 3):** Construct a **non-parsimonious** (satisfiability-preserving only) locally bit-indexed RAM-to-3SAT compiler in `o(T log² T)` Boolean gates — specifically verifying block permutation `B = π(A)` (or chronological memory consistency `ReadSet = WriteSet`) for `T` records of `w = Θ(log T)` bits in `o(T · w · log T)` gates (shaving `log T` off Beneš routing to improve `A = a + 3 → a + 2` in the unconditional SAT time-space band).

**Verdict:** **BLOCKED for NP (`∃` witness) by the Li–Li Network Coding Conjecture (AFKL 2019); CRACKED for `Σ_2` (`∃ trace ∀ x ∈ 𝔽_q`) at `O(T log T log log T)` gates!**

## 1. Nondeterministic Cut-Paste Equivalence to Undirected `k`-Pairs Network Coding

Let `C(A, B, y)` be **ANY** fan-in-2 nondeterministic Boolean circuit of size `G` (arbitrary nonlinear gates, completely non-parsimonious, arbitrary data-dependent witness `y(A, B)` of ANY size `≤ G`) that verifies `∃ π ∈ S_T, B = π(A)` on `A, B ∈ ({0,1}^w)^T` (`k = T · w` input bits and `k = T · w` output bits).

1. **Cut-Paste Splicing Lemma:** Fix ANY block permutation `π ∈ S_T`. For each `A ∈ ({0, 1}^w)^T`, pick an accepting edge-value assignment `z_π(A) ∈ {0, 1}^{|E(H)|}` on the underlying bounded-degree (`≤ 3`) circuit graph `H`. Across ANY graph cut `(U, V)` separating a subset `S` of matched pairs `(A_{i,b}, B_{π(i),b})`, the cut-edge bits `z_π(A)|_{E(U,V)}` must uniquely determine `A|_S` given all inputs/outputs remaining on one side — otherwise splicing `U`'s accepting witness for `A` with `V`'s accepting witness for `A'` (`A|_S ≠ A'|_S`) produces an accepting witness for a mismatched `(A_U, A'_V; B_U, B'_V)`, contradicting soundness! Thus `A ↦ z_π(A)` induces a valid **undirected `k`-pairs network code** on `H` for `k = T · w` pairs!
2. **Graph-Ball Distance Bound:** In ANY degree-`≤ 3` graph `H`, every vertex has at most `3 · 2^r` vertices within distance `r`. Setting `r = log_2(T · w / 12) = log_2(T · w) - 4`, at least `3/4` of all `T · w` output terminals lie at distance `≥ r` from any fixed input terminal. Hence for a uniformly random `π ∈ S_T`, the expected total multicommodity flow demand is **`≥ (3/4) · T · w · (log_2(T · w) - 4) = Ω(T log² T)`**!
3. **Li–Li Barrier (Afshani–Freksen–Kamma–Larsen, STOC 2019):** Under the Li–Li conjecture (that undirected network coding gives no asymptotic advantage over fractional multicommodity flow), EVERY nondeterministic (even non-parsimonious!) fan-in-2 circuit verifying `B = π(A)` — and hence EVERY RAM-to-3SAT compiler — requires **`G = Ω(T · w · log T) = Ω(T log² T)` gates**!

## 2. Sharp Contrast: `Σ_2` Schwartz–Zippel Breaks `O(T log² T)` at `O(T log T log log T)` Gates!

By contrast, adding ONE universal challenge `x ∈ 𝔽_q` (`q > T²`, `w = O(log T)` bits) verifies BEGKN offline memory checking `ReadSet = WriteSet` via:
$$\forall x \in \mathbb{F}_q,\quad \prod_{i=1}^T (x - r_i) = \prod_{i=1}^T (x - w_i).$$
This uses ONLY `2T` multiplications in `𝔽_q` = **`O(T · w log w) = O(T · log T · log log T)` Boolean gates**, shaving a full `log T / log log T` factor off Beneš — but cannot be derandomized into a single NP circuit because any hitting set for degree-`T` polynomials requires `≥ T + 1` points (`Ω(T²)` gates)!

## Experimental Verification ([`audits/domino_chain3_attack.py`](../audits/domino_chain3_attack.py))

- Random 3-regular `4N`-vertex graphs (`N = T · w`, `T = 16..128`): average pair distance under random `π ∈ S_T` grows as `5.78, 7.38, 8.44, 9.76` (always exceeding `log_2 N - 4`), forcing total flow `8,747 > 6,272 = N log_2 T` at `T = 128, w = 7`.
- Cut-paste splicing collision verified for `k = 3, 4, 5`; `Σ_2` Schwartz–Zippel over `𝔽_{1000003}` (`T = 64`) caught `499 / 500` single-bit corruptions using only `64` field multiplications.
