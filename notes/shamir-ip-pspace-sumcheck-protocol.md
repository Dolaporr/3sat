# Batch 117 (Wave 17, Moonshot #2): LFKN (1992) / Shamir (JACM 1992) `IP = PSPACE` & `#3-SAT` Sumcheck Protocol

## 1. Overview & Verification

- **Lean 4 Proof:** `lean/ShamirIpPspaceSumcheckProtocol.lean` (`985` lines, 100% pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO reals, ZERO `sorry`, ZERO `admit`, ZERO warnings — pushing the campaign to **`77,304` cumulative pure Lean 4 lines**!).
- **Executable Audit:** `audits/shamir_ip_pspace_sumcheck_audit.py` (ALL 3 audits passed: `300` prime-field Horner division & root-count `≤ d` checks, live `#3-SAT` Sumcheck completeness & adversarial cheating-prover soundness across `50` random formulas + Lean's exact `125 / 125` & `25 / 125` witness, and `100` random Shamir `L_i` degree-reset checks with `0` violations).

This is the **canonical non-relativizing, algebrizing theorem** complementing Batch 116's Aaronson–Wigderson Algebrization Barrier and Batch 106's Toda `#P` Theorem: it proves why interactive proofs with arithmetic low-degree extensions solve `#3-SAT` and `QBF` (`PSPACE`) with soundness error `≤ n · d / p`.

## 2. Main Formalized Theorems

1. **Exact Prime-Field `F_p` Synthetic Horner Division & Root-Counting (`≤ d`):**
   - `uniDivLinear`: recursive Horner synthetic division by `(x - r_0)` reducing polynomial length by `1` (`uniDivLinear_length`).
   - `evalUni_divLinear`: exact Remainder Theorem `f(x) ≡ (x - r_0) · q(x) + f(r_0) (mod p)`.
   - `uni_roots_le_deg` & `uni_agree_le_deg`: over ANY prime modulus `PrimeMod p`, any nonzero degree-`≤ d` univariate polynomial has at most `d` roots in `[0, p)`, and any two distinct degree-`≤ d` polynomials agree on at most `d` points in `[0, p)`.
2. **Interactive Sumcheck Protocol — Perfect Completeness & Exact Pure-`Nat` Soundness:**
   - **Theorem 1 (`sumcheck_completeness`):** when `claim = booleanCubeSum p n inst.P`, the honest prover convinces the verifier on **ALL `p^n` random challenge vectors** (`sumcheckAcceptCount = p^n`).
   - **Theorem 2 (`sumcheck_soundness`):** when `claim % p ≠ booleanCubeSum p n inst.P`, EVERY computationally unbounded, adaptive cheating prover convinces the verifier on **AT MOST `n * d * p ^ (n - 1)`** challenge vectors out of `p^n` (exact pure-`Nat` soundness error `≤ n · d / p`!).
3. **Exact `#3-SAT` Arithmetization & Shamir's `QBF` Linearization Operator `L_i`:**
   - `arith3CNF_bool_eq` & `booleanCubeSum_arith3CNF_eq_satCount`: `arith3CNF p env φ` agrees identically with `{0, 1}` satisfiability on `{0, 1}^n`, and its hypercube sum equals `satCountAux φ [] n % p`.
   - `linOp_bool_eq` & `linOp_is_linear_in_xi`: Shamir's degree-reset operator `L_i(P)(x) = (1 - x_i) P|_{x_i=0} + x_i P|_{x_i=1} mod p` agrees identically with `P` on `{0, 1}^n` while resetting the degree in `x_i` to **exact degree `≤ 1`** (`evalUni p [p0, (p1 - p0) mod p] r`), preventing exponential degree blowup across `∀`-quantifiers!
4. **Kernel-Verified Witness (`sample_3sat_sumcheck_and_linOp_verified`):**
   - Live `#3-SAT` Sumcheck for `φ = (x_0 ∨ x_1 ∨ x_2)` (`#SAT = 7 ≡ 2 mod 5`) over `F_5`: honest prover accepted on `125 / 125` challenges; cheating prover claiming `3 ≠ 2` accepted on ONLY `25 / 125 ≤ 3 · 1 · 5^2 = 75 < 125`; plus `L_0` linearization verified on all `r ∈ [0, 5)`.
