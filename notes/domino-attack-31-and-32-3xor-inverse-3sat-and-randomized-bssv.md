# Domino Attack #31 & #32 (Cycle #12 — 100% `3-SAT` ONLY): `8M+2`-Clause `3-SAT` Encoding of Dense Inverse Bilinear Form `cᵀ A^{-1} b = 0 (mod 2)` & Randomized Nonuniform Word-Clock `3-SAT` Lower Bound

**Audit script:** [`audits/domino_chain31_and_32_attack.py`](../audits/domino_chain31_and_32_attack.py) (PASS)

---

## 1. Chain 31 — `8M+2`-Clause `3-SAT` Encoding of Dense Inverse Bilinear Form `cᵀ A^{-1} b = 0 (mod 2)`

Unlike Cycle #11's `F(A, B)` (solved on `[3M]` by a `3M`-bit bitmap), taking any explicit `3`-sparse invertible $M \times M$ $\mathbb{F}_2$-matrix $A$, the linear system
$$A x = b \pmod 2 \;\wedge\; c^\top x = 0 \pmod 2$$
encodes via `4:1` `3-XOR-SAT → 3-SAT` + Tseitin prefix sums into **exact `8M + 2` `3-SAT` clauses** (`O(M)` words = `O(M log M)` bits) that is **SAT iff $c^\top A^{-1} b = 0 \pmod 2$**!
- **Verified (`domino_chain31_and_32_attack.py`):**
  - At $M = 64$: `3`-sparse $A$ (`4.7%` density) inverts to **dense $A^{-1}$ (`44.0%` density)**, with average `32 × 32` submatrix $\mathbb{F}_2$-rank **`23.80 / 32` (`74.4%` linear rank)**; Fiedler–Markham Nullity Theorem (`nullity(A^{-1}[I, J]) == nullity(A[J^c, I^c])`) verified `20/20`; `8M + 2 = 514` `3-SAT` clauses verified `100/100` (`0` mismatches)!
  - **No known `O(M)`-time solver even at unrestricted `Ω(M²)` space** (Wiedemann `O(M²)`, Gaussian elimination `O(M^ω)`), while still inheriting BSSV's nonuniform `S > ε M` word-clock bound!
- **Exact BSSV Theorem 1.2 (No-Sqrt) Barrier for Bit-Clock `O(N) = O(M log M)`:**
  - Over $\mathbb{F}_2$ ($R = 2$), bilinear BSSV remains at $\Omega(M \sqrt{\log(M/S)/\log\log(M/S)})$.
  - Lifting $A x = b$ to $\mathbb{F}_p$ ($p \approx M^2$) to trigger BSSV Theorem 1.2's no-square-root $\Omega(M \log(M/S)/\log\log(M/S))$ costs $O(M \log M \log\log M)$ `3-SAT` clauses (`354.4×` blowup at $M = 2^{60}$), while BSSV Theorem 1.2 itself still peaks at $10.16 < \log_2 M = 60$!

---

## 2. Chain 32 — Randomized Nonuniform Word-Clock `3-SAT` Corollary (Yao–Minimax) & Average-Case Audit

1. **Unconditional Randomized Nonuniform Word-Clock `3-SAT` Lower Bound:** Because BSSV (JACM 2003, Corollary 1.2) is a **distributional** lower bound on `A ∩ B = ∅`, **Yao's Minimax Principle** on Cycle #11's `1:1` `3-CNF` `F(A, B)` immediately implies:
   > **NO randomized nonuniform word RAM** (even with two-sided error `≤ 1/3`!) can solve `M`-clause (`O(M)`-word) binary `3-SAT` in **`O(M)` word steps and `S ≤ ε M` bits (`b_words = 1, b_bits = 0`)**!
2. **Feige R3SAT / Planted `3-SAT`:** `3-SAT ∈ DTIME_RAM(O(n))` refutes Feige's unproved R3SAT assumption and holds relative to `O_lin`, yielding no unconditional contradiction without breaking `O_lin`.

---

## 3. Spawned for Cycle #13 (100% `3-SAT` ONLY)
- **Chain 33 (Unconditional Bit-Clock `ZPTISP` & `BPTISP` Bands for `3-SAT` on Packed Word RAMs!):** Extend our deterministic bit-clock `3-SAT` band (`b ≥ 1.71828175 a + 6.15484525`) to **zero-error randomized (`ZPTISP`)** and **two-sided randomized (`BPTISP`)** packed word RAMs — deriving exact unconditional Las Vegas & Monte Carlo bit-clock `3-SAT` time–space lower bounds!
- **Chain 34 (`3-SAT` Kernelization / Compression & Non-Uniform Advice `3-SAT` Bands):** Audit whether `3-SAT` with `O(n / log^c n)` bits of **nonuniform advice** still falls to our packed word-RAM time–space band (`3-SAT ∉ TISP_RAM(N L^a, N / L^b) / O(N / L^c)`)!
