# Adleman's Theorem (`BPP ⊆ P/poly`) & Shannon's Exponential Circuit Lower Bound (`Ω(2^n / n)`)

**Wave 18 Launch — Batch 121 (Moonshot #1, smashing past `80,000` pure Lean 4 lines: `80,854` cumulative lines!).**

## 1. Main Machine-Verified Results

Formalized 100% constructively in pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO reals, ZERO `sorry`, ZERO warnings) in [AdlemanBppPpolyAndShannonCircuitBound.lean](../lean/AdlemanBppPpolyAndShannonCircuitBound.lean) (`1,147` lines):

1. **Constructive Pigeonhole & Double-Counting Engine (`Section 1–2`):**
   - `exists_zero_of_sumFin_lt`: If $\sum_{i < N} f(i) < N$, constructs an explicit $i < N$ with $f(i) = 0$.
   - `exists_uncovered_of_length_lt` & `countFin_uncovered_ge`: Any list $L$ of length $< N$ leaves at least $N - |L|$ elements uncovered.
   - `evalTruthTable_packTruthTable`: Exact round-trip bijection between $n$-variable Boolean functions and truth-table integers `< 2^(2^n)`.

2. **Shannon's (1949) Exponential Circuit Lower Bound (`Section 3`):**
   - `allCircuitsUpTo` & `length_allCircuitsUpTo`: Complete enumeration of all well-formed fan-in-2 circuits over the 16-gate basis with size $\le S$, bounded by `(S + 1) * (16 * (n + S)^2)^S` (`totalCircuitsUpTo_le`).
   - **Main Theorem (`shannon_circuit_lower_bound`, `shannon_exponential_regime`, `shannon_hard_function_count`):** Whenever `n ≥ 4`, `n + S ≤ 2^(n - 2)`, and `2 * n * S + n < 2^n` (e.g. $S = \lfloor 2^n / (3n) \rfloor$ for all $n \ge 8$), there exists an explicit $n$-bit Boolean function (in fact at least $2^{2^n} - (S+1)(16(n+S)^2)^S$ of them!) computed by **no** fan-in-2 circuit of size $\le S$.

3. **Adleman's Theorem (`BPP ⊆ P/poly`, FOCS 1978, `Section 4`):**
   - **Pure-`Nat` Exponential Moment Identity (`sumFin_two_pow_tupleErrCount`):** Over $R^k$ independent coin vectors, $\sum_{\vec r < R^k} 2^{\mathrm{err}(\vec r)} = (R + e)^k$.
   - **Pure-`Nat` Chernoff Majority Amplification (`majErr_count_chernoff`):** Whenever $3e \le R$ (error $\le 1/3$), taking majority over $2m$ independent trials shrinks the bad-coin count to
     $$\mathrm{badMaj} \cdot 9^m \le 8^m \cdot R^{2m}.$$
   - **Main Theorem (`adleman_bpp_subset_ppoly`):** Choosing $m = 6n + 1$ ($k = 12n + 2$ independent trials, using $2^n \cdot 8^{6n+1} < 9^{6n+1}$ since $9^6 = 531{,}441 > 524{,}288 = 2 \cdot 8^6$) and swapping the double sum (`sumFin_swap`) produces a **single deterministic advice string** `advice < R^(12*n+2)` such that `majRun R M.run (6*n+1) x advice = f x` with **zero error on all $2^n$ inputs**.
   - **Live Witnesses (`sample_shannon_witnesses_verified`, `sample_adleman_live_advice_verified`):** Kernel-checked $n=5, S=2$ Shannon bound ($230{,}801 < 2^{32}$) and concrete $n=2, R=3$ `BPP` machine where every single coin fails somewhere yet advice `684 = (0,0,1,1,2,2)_3` succeeds on all $4/4$ inputs.

## 2. Verification

- Lean 4.19.0 proof: [AdlemanBppPpolyAndShannonCircuitBound.lean](../lean/AdlemanBppPpolyAndShannonCircuitBound.lean) (`1,147` lines, exit `0`, zero warnings).
- Pure-Python audit (all 3 checks passed): [adleman_bpp_shannon_circuit_audit.py](../audits/adleman_bpp_shannon_circuit_audit.py).
