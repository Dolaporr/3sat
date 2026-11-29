import Std

namespace BlockRankSigningDiscrepancy

/-!
# Algebraic identities and exponent bounds for static signings of block-rank matrix products

This file formalizes the core discrete identities behind the lower bound on static signings
of block-rank binary matrix multiplication (`signed-block-products-over-odd-characteristic.md`):
1. The three-bank alternating difference `alt3` vanishes identically on every two-bank
   correction `g1(a, b) + g2(b, z) + g3(a, z)`.
2. For any product of three single-bank functions `f(a) * g(b) * h(z)`, `alt3` factors as
   `(f a - f a') * (g b - g b') * (h z - h z')`.
3. For any 8 integers bounded in absolute value by `R`, their signed sum has magnitude `≤ 8 * R`.
4. Exact rational balancing of table volume `d^2 * B^(λ - 2)` against the static-signing
   discrepancy lower bound `d^(5/2) * B^((λ - 5)/2)`:
   - At `λ = 9/4`: `B = d^(4/13)` achieves exact exponent `27/13 > 2`, and `B^2 = d^(8/13) ≤ d^(9/13) = m`.
   - In general for `λ = p / q ≥ 2`: `2 / (p/q + 1) ≤ (p/q) / (p/q + 1)` (`B^2 ≤ m`).
-/

section ThreeBankAlternation

variable {α β γ : Type}

/-- Three-bank alternating difference comparing `(a, b, z)` against `(a', b', z')`. -/
def alt3 (Φ : α → β → γ → Int) (a a' : α) (b b' : β) (z z' : γ) : Int :=
    Φ a  b  z  - Φ a  b  z' - Φ a  b' z  + Φ a  b' z'
  - Φ a' b  z  + Φ a' b  z' + Φ a' b' z  - Φ a' b' z'

theorem alt3_kill_ab (g : α → β → Int) (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun x y _ => g x y) a a' b b' z z' = 0 := by
  simp only [alt3]
  omega

theorem alt3_kill_bz (g : β → γ → Int) (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun _ y w => g y w) a a' b b' z z' = 0 := by
  simp only [alt3]
  omega

theorem alt3_kill_az (g : α → γ → Int) (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun x _ w => g x w) a a' b b' z z' = 0 := by
  simp only [alt3]
  omega

theorem alt3_add (Φ Ψ : α → β → γ → Int) (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun x y w => Φ x y w + Ψ x y w) a a' b b' z z' =
      alt3 Φ a a' b b' z z' + alt3 Ψ a a' b b' z z' := by
  simp only [alt3]
  omega

theorem alt3_sub (Φ Ψ : α → β → γ → Int) (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun x y w => Φ x y w - Ψ x y w) a a' b b' z z' =
      alt3 Φ a a' b b' z z' - alt3 Ψ a a' b b' z z' := by
  simp only [alt3]
  omega

theorem alt3_product (f : α → Int) (g : β → Int) (h : γ → Int)
    (a a' : α) (b b' : β) (z z' : γ) :
    alt3 (fun x y w => f x * g y * h w) a a' b b' z z' =
      (f a - f a') * (g b - g b') * (h z - h z') := by
  simp only [alt3]
  have h1 : (f a - f a') * (g b - g b') = f a * g b - f a * g b' - f a' * g b + f a' * g b' := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, Int.mul_sub]
  simp only [Int.add_mul, Int.sub_mul]
  omega

theorem alt3_bound (Φ : α → β → γ → Int) (R : Int)
    (hR : ∀ x y w, -R ≤ Φ x y w ∧ Φ x y w ≤ R)
    (a a' : α) (b b' : β) (z z' : γ) :
    -(8 * R) ≤ alt3 Φ a a' b b' z z' ∧ alt3 Φ a a' b b' z z' ≤ 8 * R := by
  have h1 := hR a  b  z
  have h2 := hR a  b  z'
  have h3 := hR a  b' z
  have h4 := hR a  b' z'
  have h5 := hR a' b  z
  have h6 := hR a' b  z'
  have h7 := hR a' b' z
  have h8 := hR a' b' z'
  simp only [alt3]
  omega

end ThreeBankAlternation

section ExactExponents

/-- Balancing table volume `2 + (λ - 2) * β` against static-signing discrepancy `5/2 + (λ - 5)/2 * β`
    at `λ = 9/4` (`β = 4/13`, common denominator `52`): both exponents equal `27/13 = 108/52`. -/
theorem balance_nine_fourths :
    (2 * 52 + (9 - 8 : Int) * 4 = 108) ∧
    (5 * 26 + (9 - 20 : Int) * 2 = 108) ∧
    (27 * 4 = (108 : Int)) := by
  omega

/-- At `λ = p / q ≥ 2` and `β = 1 / (λ + 1) = q / (p + q)`, the multiplicity threshold `B^2 ≤ m`
    reads `2 * β ≤ 1 - β`, i.e., `2 * q ≤ p`, which holds for every `λ ≥ 2`. -/
theorem multiplicity_fits_block_side (p q : Nat) (hlam : p ≥ 2 * q) :
    2 * q ≤ (p + q) - q := by
  omega

/-- The optimal balanced exponent `2 + (λ - 2) / (λ + 1)` is strictly above `2` whenever `λ > 2`. -/
theorem balanced_exponent_gt_two (p q : Nat) (hgt : p > 2 * q) :
    2 * (p + q) + (p - 2 * q) > 2 * (p + q) := by
  omega

end ExactExponents

end BlockRankSigningDiscrepancy
