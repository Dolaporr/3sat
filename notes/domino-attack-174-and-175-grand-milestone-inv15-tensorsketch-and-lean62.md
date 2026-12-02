# GRAND MILESTONE CYCLE #112 (`INV-15` / `Chain 174` + `Core-INV4` / `Chain 175` — `175` Chains Audited + `62/62` FRONTIER PURE LEAN 4.19.0 CORE THEOREMS = `5,013` PURE LINES `> 5,000`!)

**Audit script:** [`audits/domino_chain174_and_175_grand_milestone_inv15_tensorsketch_and_lean62.py`](../audits/domino_chain174_and_175_grand_milestone_inv15_tensorsketch_and_lean62.py) — **PASS (`exit code 0`)**  
**Lean 4.19.0 Kernel Proof:** [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) (Sections 49 & 50 — **`56/56` theorems**, `4,149` pure lines → **`62/62` frontier theorems = `5,013` pure lines `> 5,000`, `0` imports, `0` warnings, `0` banned tokens!**)

---

## 1. Non-Standard Invention `INV-15` (`Chain 174` — WALL A: Bilinear `TensorSketch` / Hadamard-Product Quadratic Folding on `M_nl = 100%` `tw = Θ(T)` Expanders!)

In `INV-3` and `INV-6`, linear adjoint folding compressed `tw(G_mut) = Θ(T)` expanders to `O(√T + M_nl)` proof words, isolating **dense quadratic nonlinearity `M_nl = Θ(T)`** (`z = a ⊙ b`, Hadamard product `z_i = a_i · b_i`) as Wall A's core algebraic obstacle. In **`INV-15`**, we test whether a **rank-`k < W` bilinear sketch** (`a^T (U V^T) b = ∑_{j=1}^k ⟨u_j, a⟩ ⟨v_j, b⟩`, costing `2 k ≪ W` words!) or randomized **`TensorSketch` (`Pagh 2013`)** can verify `⟨r, z⟩ == a^T diag(r) b` non-interactively!

### Audit 1 (`INV-15A/B`): Exact `𝔽_{65537}` Nullspace Stealth Forgeries Against EVERY Rank-`k < W` Bilinear Sketch!
Because `rank(diag(r)) = W` for every nonzero challenge `r ∈ (𝔽_p^*)^W`, ANY rank-`k < W` algebraic bilinear sketch `(U, V)` has `dim(ker(U)) ≥ W - k ≥ 1`. Computing a nonzero `δ_a ∈ ker(U)` via exact `𝔽_{65537}` Gauss–Jordan elimination and setting `a' = a + δ_a` yields a real state corruption (`z' = a' ⊙ b ≠ z`) whose sketches `U a' == U a` and bilinear check `a'^T (U V^T) b` are **100.000% IDENTICAL**!

| Expander Width `W` | Sub-Rank `k < W` (`1, 4, W/2, W - 1`) | Stealth Forgeries Evading Sketch (`z' ≠ z, U a' == U a`) | Full Rank `k = W` Forgeries Caught |
| :---: | :---: | :---: | :---: |
| `W = 16` | `k ∈ {1, 4, 8, 15}` | **`80 / 80 (100.0%!)`** | **`20 / 20 (100.0%!)`** |
| `W = 32` | `k ∈ {1, 4, 16, 31}` | **`80 / 80 (100.0%!)`** | **`20 / 20 (100.0%!)`** |
| `W = 64` | `k ∈ {1, 4, 32, 63}` | **`80 / 80 (100.0%!)`** | **`20 / 20 (100.0%!)`** |
| **TOTAL** | ALL `k < W` | **`240 / 240 (100.0%!)` EVADED** | **`60 / 60 (100.0%!)` CAUGHT** |

### Audit 2 (`INV-15C`): Randomized `TensorSketch` Honest Cross-Term Noise
Even when `(h, s)` is chosen randomly AFTER the prover commits (`Pagh 2013` / `CountSketch` into `k` buckets), hash collisions `i ≠ j` with `h(i) = h(j)` corrupt **`19/20` to `20/20` honest quadratic layers** at every `k < W` (`W = 32, 64`), vanishing (`0/20` errors) **ONLY at injective `k = W`**!

- **NEW WALL A OBSTRUCTION EXTRACTED — `The Hadamard-Rank-W Bilinear Bottleneck`:** Non-interactive bilinear/`TensorSketch` verification of a width-`W` dense quadratic layer `z = a ⊙ b` hits the full-rank barrier `rank(diag(r)) = W`: EVERY `k < W` suffers either `100%` `ker(U)` stealth forgeries or `~100%` honest cross-term noise — forcing `k ≥ W` words per nonlinear layer unless paying `O(log W)` interactive sumcheck rounds (`GKR`, already killed at `d = log n / (log log n)²` in `INV-8B`)!

---

## 2. `Core-INV4` (`Chain 175` — `62/62` FRONTIER PURE LEAN 4.19.0 CORE THEOREMS = `5,013` PURE LINES `> 5,000`!)

Appended **Sections 49 & 50** to [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) (`56/56` theorems, `4,149` pure lines; **`62/62` frontier theorems = `5,013` pure frontier lines `> 5,000`**, inside `213` tracked zero-import standalone files / `179,981` lines):
1. **`inv12a_antimonotone_violation_conservation` (Section 49):** Machine-checks BOTH `AND`/`OR` anti-monotone violation conservation (`Viol(f ∧ g), Viol(f ∨ g) ⊆ Viol(f) ∪ Viol(g)`) AND exact `Slice_k` monotonicity (`∀ i < N, ¬ isAntiMonoViol (sliceFn N k h) x i`) for EVERY arbitrary (even maximally non-monotone!) Boolean function `h`!
2. **`inv13a_bckls_8step_catalytic_commutator` + `inv13b_cook_mertz_3point_curve_identity` (Section 50):** Machine-checks the exact 8-step `BCKLS` reversible catalytic commutator over `Int` (`bcklsCommutator8 A B (τ0, τ1, τ2) = (τ0 + A * B, τ1, τ2)` — exact product accumulation + `100%` bit-exact restoration of arbitrary garbage `(τ1, τ2)`!), the exact `3 * bcklsCalls d + 1 = 4 ^ (d + 1)` uncomputation call law, AND the exact `Cook–Mertz` 3-point curve identity `(τ1 + A)(τ2 + B) + (τ1 - A)(τ2 - B) - 2 τ1 τ2 = 2 A B`!

**Verification:** Lean 4.19.0 core (`0` errors, `0` warnings, `0` banned tokens across all `3` frontier files).

---

## 3. Queued for Cycle #113 (`INV-16` / `Chain 176` — WALL B!)
- **`INV-16` (Wall B — White-Box `𝔽_2` Communication-Matrix Rank Growth `rk_{𝔽_2}(M_u)` Inside `B_2` DAGs):** Prove exact gate-by-gate sub-additivity (`XOR`: `rk(a⊕b) ≤ rk(a) + rk(b)`) & sub-multiplicativity (`AND`: `rk(a∧b) ≤ rk(a) · rk(b)`), then run exact `256 × 256` `𝔽_2` Gaussian-elimination rank tracking on every round of `C_pyr` (`29` `AND`s at `N = 16`) vs `IP_{16}` & `3-SAT`!
