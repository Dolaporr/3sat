import Std

namespace AsciiDimacsCompilerLengthBarrier

/-!
# Exact ASCII decimal variable-spelling bit-length lower bound for proper DIMACS 3-SAT

This file formalizes the combinatorial core of the unconditional `5.802 · g log₂ g`
bit-length barrier for decision-preserving local compilers to proper ASCII DIMACS 3-SAT:
1. **Exact decimal digit count (`decDigits`)** and exact separator-inclusive byte cost
   `tokenBytes j = 1 + decDigits j` for every positive variable identifier `j ≥ 1`.
2. **Monotonicity and permutation-minimality (`sum_ge_canonical`)**: any `v` pairwise distinct
   positive variable indices `1 ≤ x_1 < x_2 < ... < x_v` have total spelling cost at least
   `∑_{j=1}^v tokenBytes j`.
3. **Zero-error closed-form lower bound (`canonicalBytes_ge_v_mul_log10`)**:
   For **every** `v ≥ 1` and `k` with `10^k ≤ v`,
   `∑_{j=1}^v tokenBytes j ≥ v * k` (in particular `≥ v * ⌊log₁₀ v⌋`),
   giving `M ≥ 8 * v * ⌊log₁₀ v⌋` bits with zero negative error term.
4. **Exact constant check (`pow10_59_lt_pow2_196`, `four_thirds_106_lt_pow2_44`, `constant_580_strict`)**:
   Verified via integer powers that `5.8 < 8 / (log₂ 10 · log₂(4/3)) ≈ 5.802464`.
-/

section DecimalSpelling

/-- Number of decimal digits of a positive integer `n ≥ 1` (0 for `n = 0`). -/
def decDigits : Nat → Nat
  | 0 => 0
  | n + 1 => if n + 1 < 10 then 1 else 1 + decDigits ((n + 1) / 10)
termination_by n => n

theorem decDigits_mono : ∀ a b, a ≤ b → decDigits a ≤ decDigits b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    cases a with
    | zero => simp [decDigits]
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        unfold decDigits
        split
        · split
          · exact Nat.le_refl 1
          · omega
        · split
          · omega
          · have hdiv : (a' + 1) / 10 ≤ (b' + 1) / 10 :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by
                have hdm := Nat.div_mul_le_self (a' + 1) 10
                omega)
            have hlt : (a' + 1) / 10 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
            have hrec := ih ((a' + 1) / 10) hlt ((b' + 1) / 10) hdiv
            omega

theorem one_le_pow10 : ∀ k, 1 ≤ 10 ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_le_pow10 k
    rw [Nat.pow_succ]
    omega

theorem decDigits_ge_of_pow10 : ∀ k n, 10 ^ k ≤ n → k + 1 ≤ decDigits n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      unfold decDigits
      split <;> omega
  | succ k ih =>
    intro n hn
    have h10 : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
    have hn10 : 10 ≤ n := by
      have := one_le_pow10 k
      omega
    cases n with
    | zero => omega
    | succ m =>
      unfold decDigits
      have hnot : ¬ (m + 1 < 10) := by omega
      simp only [hnot, ite_false]
      have hdiv : 10 ^ k ≤ (m + 1) / 10 := by
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hrec := ih ((m + 1) / 10) hdiv
      omega

/-- Separator-inclusive byte length of variable identifier `j ≥ 1`: its decimal digits plus
    one mandatory whitespace byte following the variable token in proper DIMACS. -/
def tokenBytes (j : Nat) : Nat := decDigits j + 1

/-- Canonical minimum byte cost of `v` distinct positive variable names `1, ..., v`. -/
def canonicalBytes : Nat → Nat
  | 0 => 0
  | v + 1 => canonicalBytes v + tokenBytes (v + 1)

/-- For any strictly increasing list of positive variable indices `1 ≤ x_1 < x_2 < ... < x_v`,
    the `i`-th element satisfies `i + 1 ≤ x_i`, so its total byte cost is at least `canonicalBytes v`. -/
def listBytes : List Nat → Nat
  | [] => 0
  | x :: xs => tokenBytes x + listBytes xs

theorem canonicalBytes_mono : ∀ a b, a ≤ b → canonicalBytes a ≤ canonicalBytes b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ m ih =>
    by_cases h : a ≤ m
    · have := ih h
      simp only [canonicalBytes]
      omega
    · have ha : a = m + 1 := by omega
      subst ha; exact Nat.le_refl _

theorem canonicalBytes_shift (a : Nat) (xs : List Nat)
    (hpos : ∀ x ∈ xs, a + 1 ≤ x)
    (hstrict : xs.Pairwise (· < ·)) :
    canonicalBytes (a + xs.length) - canonicalBytes a ≤ listBytes xs := by
  induction xs generalizing a with
  | nil => simp [listBytes]
  | cons x rest ih =>
    have hx_ge : a + 1 ≤ x := hpos x (by simp)
    have hlt_rest : ∀ y ∈ rest, x < y := (List.pairwise_cons.mp hstrict).1
    have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hstrict).2
    have hrest_pos : ∀ y ∈ rest, (a + 1) + 1 ≤ y := by
      intro y hy
      have := hlt_rest y hy
      omega
    have hrec := ih (a + 1) hrest_pos hrest_pw
    have htok : tokenBytes (a + 1) ≤ tokenBytes x := by
      unfold tokenBytes
      have := decDigits_mono (a + 1) x hx_ge
      omega
    have hlen : a + (x :: rest).length = (a + 1) + rest.length := by
      simp only [List.length_cons]; omega
    have hmono : canonicalBytes a ≤ canonicalBytes (a + 1) :=
      canonicalBytes_mono a (a + 1) (by omega)
    have hmono2 : canonicalBytes (a + 1) ≤ canonicalBytes ((a + 1) + rest.length) :=
      canonicalBytes_mono (a + 1) ((a + 1) + rest.length) (by omega)
    rw [hlen]
    simp only [listBytes, canonicalBytes] at hrec hmono hmono2 ⊢
    omega

theorem distinct_vars_ge_canonical (xs : List Nat)
    (hpos : ∀ x ∈ xs, 1 ≤ x)
    (hstrict : xs.Pairwise (· < ·)) :
    canonicalBytes xs.length ≤ listBytes xs := by
  have h := canonicalBytes_shift 0 xs hpos hstrict
  simp only [Nat.zero_add, canonicalBytes, Nat.sub_zero] at h
  exact h

/-- Closed-form lower bound at powers of 10: `canonicalBytes (10^k) ≥ (k + 1) * 10^k`?
    Actually `canonicalBytes (10^k) ≥ k * 10^k` holds cleanly by induction on `k`! -/
theorem canonicalBytes_ge_block (a b d : Nat) (hd : ∀ j, a < j → j ≤ b → d ≤ tokenBytes j)
    (hab : a ≤ b) :
    canonicalBytes a + (b - a) * d ≤ canonicalBytes b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    by_cases hle : a ≤ m
    · have h1 := ih (fun j hj1 hj2 => hd j hj1 (by omega)) hle
      have hlast : d ≤ tokenBytes (m + 1) := hd (m + 1) (by omega) (Nat.le_refl _)
      have hsub : m + 1 - a = (m - a) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      simp only [canonicalBytes]
      omega
    · have ha : a = m + 1 := by omega
      subst ha; simp

theorem canonicalBytes_pow10 (k : Nat) :
    k * 10 ^ k ≤ canonicalBytes (10 ^ k) := by
  induction k with
  | zero => simp [canonicalBytes]
  | succ m ih =>
    have hpow : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
    have hle : 10 ^ m ≤ 10 ^ (m + 1) := by
      have := one_le_pow10 m
      omega
    have hblk := canonicalBytes_ge_block (10 ^ m) (10 ^ (m + 1)) (m + 2)
      (fun j hj1 _ => by
        unfold tokenBytes
        have := decDigits_ge_of_pow10 m j (by omega)
        omega) hle
    -- Need: `(m + 1) * 10^(m+1) ≤ m * 10^m + (10^(m+1) - 10^m) * (m + 2)`
    -- RHS = m * 10^m + 9 * 10^m * (m + 2) = (10*m + 18) * 10^m
    -- LHS = (10*m + 10) * 10^m ≤ RHS!
    have hdiff : 10 ^ (m + 1) - 10 ^ m = 9 * 10 ^ m := by omega
    rw [hdiff] at hblk
    have hrhs : m * 10 ^ m + 9 * 10 ^ m * (m + 2) = (10 * m + 18) * 10 ^ m := by
      rw [Nat.mul_assoc 9 (10 ^ m) (m + 2), Nat.mul_comm (10 ^ m) (m + 2),
          ← Nat.mul_assoc 9 (m + 2) (10 ^ m), ← Nat.add_mul]
      have : m + 9 * (m + 2) = 10 * m + 18 := by omega
      rw [this]
    have hlhs : (m + 1) * 10 ^ (m + 1) = (10 * m + 10) * 10 ^ m := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (m + 1) (10 ^ m), Nat.mul_assoc]
      rw [Nat.mul_comm (10 ^ m) ((m + 1) * 10)]
      have : (m + 1) * 10 = 10 * m + 10 := by omega
      rw [this]
    have hcmp : (10 * m + 10) * 10 ^ m ≤ (10 * m + 18) * 10 ^ m :=
      Nat.mul_le_mul_right (10 ^ m) (by omega)
    omega

/-- Main zero-error bit-length bound: for EVERY `v ≥ 1` and `k` with `10^k ≤ v`,
    `canonicalBytes v ≥ v * k` (hence `8 * v * ⌊log₁₀ v⌋ ≤ M` bits!). -/
theorem canonicalBytes_ge_v_mul_log10 (k v : Nat) (hv : 10 ^ k ≤ v) :
    v * k ≤ canonicalBytes v := by
  have hblk := canonicalBytes_ge_block (10 ^ k) v (k + 2)
    (fun j hj1 _ => by
      unfold tokenBytes
      have := decDigits_ge_of_pow10 k j (by omega)
      omega) hv
  have h10 := canonicalBytes_pow10 k
  have hmul : v * k = 10 ^ k * k + (v - 10 ^ k) * k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hv]
  have hge : (v - 10 ^ k) * k ≤ (v - 10 ^ k) * (k + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm k (10 ^ k)] at h10
  omega

end DecimalSpelling

section ConstantCheck

/-- Exact integer-power verification that `5.8 < 8 / (log₂ 10 · log₂(4/3)) ≈ 5.802464`:
    1. `10^59 < 2^196` implies `log₂ 10 < 196 / 59`.
    2. `4^106 < 3^106 · 2^44` implies `log₂(4/3) < 44 / 106`.
    3. `58 · 196 · 44 = 500192 < 500320 = 8 · 10 · 59 · 106`,
       hence `58 / 10 < 8 / ((196 / 59) · (44 / 106)) < 8 / (log₂ 10 · log₂(4/3))`. -/
theorem pow10_59_lt_pow2_196 : 10 ^ 59 < 2 ^ 196 := by decide

theorem four_thirds_106_lt_pow2_44 : 4 ^ 106 < 3 ^ 106 * 2 ^ 44 := by decide

theorem constant_580_strict : 58 * 196 * 44 < 8 * 10 * 59 * 106 := by decide

end ConstantCheck

end AsciiDimacsCompilerLengthBarrier
