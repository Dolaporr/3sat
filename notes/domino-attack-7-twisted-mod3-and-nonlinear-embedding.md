# Domino Attack #7 (Cycle #2): Full-Rank Twisted Mod-3 Forms (`rank_{𝔽_2} = 2^d - 1`), Rectangular Kronecker Non-Rigidity, & Nonlinear-Embedded Route A Candidate (Chain 10)

**Target Domino (Chain 7):** Escape Attack #4's `𝔽_{2^r}`-butterfly `O(N log N)` collapse of `M_I(x, y) = [⟨x, y⟩ ≡ 0 (mod 3)]` by testing non-Kronecker operators (`M_A(x, y) = [xᵀ A y ≡ 0 (mod 3)]` for `A ∈ GL_d(𝔽_3)` and `D_4 = [det(A) ≡ 0 (mod 3)]`).

**Verdict:** **Twisted `M_A` achieves `rank_{𝔽_2} = 2^d - 1` and dense `30.3%` Möbius spectrum (breaking `O(N log N)` `𝔽_4`-butterfly!), YET STILL falls to Alman–Williams via rectangular `K_ω^{⊗ d}` (`2^d × 3^d`) → Spawned Chain 10 (`Nonlinear-Embedded Mod-3 [⟨Q(x), Q(y)⟩ ≡ 0 (mod 3)]` with `r = 2d`!)**

---

## 1. Experimental Discovery ([`audits/domino_chain7_attack.py`](../audits/domino_chain7_attack.py))

| `d` | `N = 2^d` | Matrix | `rank_{𝔽_2}` | `rank_{𝔽_2} / N` | `rank_{𝔽_3}` | `𝔽_2 / 𝔽_3` |
| ---: | ---: | :--- | ---: | ---: | ---: | ---: |
| 4 | 16 | `M_I` (diagonal) | 12 | 0.750 | 11 | 1.09 |
| 4 | 16 | **`M_A` (random `GL_4(𝔽_3)`)** | **15** | **0.938** | 11 | **1.36** |
| 5 | 32 | `M_I` (diagonal) | 22 | 0.688 | 16 | 1.38 |
| 5 | 32 | **`M_A` (random `GL_5(𝔽_3)`)** | **31** | **0.969** | 16 | **1.94** |
| 6 | 64 | `M_I` (diagonal) | 43 | 0.672 | 22 | 1.95 |
| 6 | 64 | **`M_A` (random `GL_6(𝔽_3)`)** | **63** | **0.984** | 22 | **2.86** |
| 7 | 128 | `M_I` (diagonal) | 86 | 0.672 | 29 | 2.97 |
| 7 | 128 | **`M_A` (random `GL_7(𝔽_3)`)** | **127** | **0.992** | 29 | **4.38** |

- **2D `𝔽_2` Möbius spectrum at `d = 6` (`N = 64`):** `M_I` has `43 / 4096` (`1.0%`, diagonal) nonzeros, whereas **`M_A` has `1,242 / 4096` (`30.3%` dense — `29×` denser!)**, weight-3 layer rank jumps from `10/20` to `18/20`, and random `32 × 32` submatrices average `31.13 / 32` (indistinguishable from uniformly random `𝔽_2` matrices!).
- **Determinant mod 3 (`D_4`, `256 × 256`):** `rank_{𝔽_2} = 41` vs `rank_{𝔽_3} = 20` (`2.05×` separation), capped at `111` by the number of distinct `2 × 4` binary minor-vectors in `𝔽_3^6`.

## 2. Sharp Theoretical Discovery: Universal Rectangular-Kronecker Non-Rigidity of ALL Twisted Bilinear Forms `M_{A, m}`

Even though `M_A` breaks the `2^d × 2^d` `𝔽_4`-butterfly (requiring `3^d · d = N^{1.585} log N` for the radix-3 FFT!), setting `z = A y ∈ 𝔽_3^d` yields:
$$M_A(x, y) = 1 \oplus \mathrm{Tr}_{\mathbb{F}_4 / \mathbb{F}_2}\!\left(K_\omega^{\otimes d}(x,\ A y)\right), \qquad K_\omega = \begin{pmatrix} 1 & 1 & 1 \\ 1 & \omega & \omega^2 \end{pmatrix} \in \mathbb{F}_4^{2 \times 3}.$$
Because the row dimension of `K_ω^{⊗ d}` is STILL `2^d = N`, **Alman–Williams (FOCS 2017)** applied to `K_ω^{⊗ d}` over `𝔽_4` (and `Tr_{𝔽_4/𝔽_2}`) STILL decomposes **`M_{A, m} = L ⊕ R`** with `rank_{𝔽_2}(L) ≤ N^{1 - Ω_m(ε² / log(1/ε))}` and column-sparsity `≤ N^ε` for **EVERY** odd `m` and **EVERY** matrix `A ∈ (ℤ/mℤ)^{d × d}`!

## Bypass Spawned (**Chain 10**): Nonlinear-Embedded Mod-3 Bilinear Forms (`r = 2d` Features!)

Replace linear `x, A y` by **nonlinear `𝔽_3`-features** `u(x), v(y) ∈ 𝔽_3^r` with `r = 2d` (e.g., `2d` quadratic monomials in `x ∈ {0,1}^d` and `y ∈ {0,1}^d`):
$$M_{\mathrm{NL}}(x, y) = [\langle u(x), v(y) \rangle \equiv 0 \pmod 3].$$
1. **Still EASY over `𝔽_3`:** `1 - ⟨u(x), v(y)⟩²` has **`rank_{𝔽_3} ≤ 1 + r(r+1)/2 = O(d²) = O((log N)²)`**!
2. **ESCAPES Alman–Williams on `H_{𝔽_3, ω}^{⊗ r}`:** The ambient Kronecker matrix now has size **`3^r × 3^r = 9^d × 9^d = N^{3.17} × N^{3.17}`**, where Alman–Williams's rank bound `(9^d)^{1 - δ} = N^{3.17(1 - δ)} ≫ N` becomes **completely vacuous**!
3. **Target of Cycle #3:** Test `M_NL(x, y)` (and Vandermonde/Goppa/algebraic-geometry matrices) in Python for exact `𝔽_2`-rank, `𝔽_3`-rank, and empirical rigidity!
