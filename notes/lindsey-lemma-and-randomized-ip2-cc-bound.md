# Batch 128 — Lindsey's Lemma & Unconditional `Ω(n)` Distributional + Randomized Communication Complexity Lower Bound for Inner Product `IP₂` (Chor–Goldreich 1988)

- **Track:** Wave 19 — Moonshot #3 (Spectral Communication Complexity, Discrepancy, & Yao Minimax)
- **Lean 4 Proof:** [`lean/LindseyLemmaAndRandomizedIp2CcBound.lean`](../lean/LindseyLemmaAndRandomizedIp2CcBound.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO reals, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/lindsey_lemma_randomized_ip2_audit.py`](../audits/lindsey_lemma_randomized_ip2_audit.py)

## Key Formalized Results

1. **Pure-`Int` Lagrange Cauchy–Schwarz & Walsh–Hadamard Orthogonality (`Section 1`):**
   - Proves Lagrange's double-sum-of-squares identity (`lagrange_identity_int`) and **Pure-`Int` Cauchy–Schwarz (`cauchy_schwarz_int`)** with zero reals or division.
   - Proves **Walsh–Hadamard Orthogonality (`walsh_hadamard_orthogonality`)**: for `χₙ(x, y) = (-1)^{⟨x, y⟩₂}` and all `x, x' < 2ⁿ`, `∑_{y < 2ⁿ} χₙ(x, y) χₙ(x', y) = if x = x' then 2ⁿ else 0`.

2. **Squared Lindsey's Lemma (`Section 2`):**
   - **`lindsey_lemma_int`:** For EVERY `n` and EVERY pair of subsets `A, B ⊆ {0, …, 2ⁿ - 1}`,
     `(rectBias n A B)² ≤ |A| · |B| · 2ⁿ`.

3. **Protocol Rectangle Discrepancy & Unconditional `Ω(n)` Lower Bounds (`Section 3`):**
   - Decomposes any 2-party deterministic communication protocol `P` into `P.numLeaves ≤ 2^{P.depth}` leaf rectangles (`leafRects`) preserving exact total area (`sumList_leafRects_area`) and signed correlation (`rectCorr_eq_sumList_leafBias`).
   - **`protocol_corr_sq_le`:** `(protoCorr n P)² ≤ P.numLeaves · 2^{3n} ≤ 2^{P.depth} · 2^{3n}`.
   - **`ip2_deterministic_cc_exact`:** Every zero-error deterministic protocol for `IP₂` requires `P.depth ≥ n`.
   - **`ip2_distributional_cc_lb`:** Every deterministic protocol with uniform error `≤ 1/3` (`3 · err ≤ 2^{2n}`) satisfies `2ⁿ ≤ 9 · 2^{P.depth}`, hence `P.depth ≥ n - 3`.
   - **`ip2_randomized_cc_lb` (Yao Minimax):** Every finite public-coin randomized protocol of max depth `≤ c` with worst-case error `≤ 1/3` on every `(x, y)` satisfies `2ⁿ ≤ 9 · 2^c`, hence **`c ≥ n - 3 = Ω(n)`** (`R_{1/3}^{pub}(IP₂) = Ω(n)`).

4. **Kernel-Verified & Audited Live Witnesses (`Section 4`):**
   - Lean kernel `decide` verifies `n=3` Walsh–Hadamard orthogonality (`64/64` pairs), an exact Lindsey equality witness on `n=2` (`A={0,2}, B={0,1} ⇒ 4² = 2 · 2 · 4 = 16`), and live `n=2` `IP₂` protocols (`exactIp2Proto2`: `err=0, corr=16`; `oneBitIp2Proto2`: `depth=2, err=4, corr=8, 64 ≤ 256`).
   - Python audit independently checks Walsh–Hadamard for `n=1..5`, all `256/256` `n=2` rectangles (`3` exact `2×2` equalities) + `2,000/2,000` random `n=3..6` rectangles, and `200/200` random protocols on `n=2..5`.

## Significance for the `3-SAT` Lower-Bound Campaign

Lindsey's Lemma and the `IP₂` discrepancy method are the foundational spectral engine behind randomized communication lower bounds, streaming/space lower bounds, `THR ◦ MAJ` / `MAJ ◦ SYM` circuit bounds, and lifting theorems (e.g., query-to-communication lifting with inner-product gadgets).
