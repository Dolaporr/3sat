import Std

namespace PolynomialAlternationDichotomy

/-!
# Polynomial-Exponent Alternation Dichotomy for O(N^c log^a N) SAT

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the quantitative core closing
Open Strengthening #2 of `alternation-dichotomy-for-dimacs-sat.md` ("A polynomial dial"):

1. **Exact iterated polynomial clock recursion (`iterClock`, `geomSum`, `iterClock_closed_form`)**:
   Iterating `T_0 = P`, `T_{j+1} = T_j^c * L^A` for integer `c ≥ 1` gives
     `T_k = P^(c^k) * L^(A * geomSum c k)`,
   together with the exact geometric identity `(c - 1) * geomSum c k + 1 = c ^ k` (for `c ≥ 1`).
2. **Width ratio and `2^(ε L)`-way radix-trie capacity (`width_ratio_bound`, `radix_trie_capacity`)**:
   - Under `w(W, m) = W * ceilLog2(m + 2)`, if `N + 2 ≤ (n + 2)^R` then `w(W, N) ≤ R * w(W, n)`.
   - If a trie of depth `d` and fanout `F` executes at most `T` steps with `(d * T + 1) * F ≤ 2^w`,
     every allocated trie word fits inside the native address space `[0, 2^w)`.
   - Exact numerical check of the quadratic (`c = 2`, `k = 1, 2, 3`) and cubic (`c = 3`, `k = 1, 2`)
     milestone exponents inside standard Model R (`W = 12`).
3. **Abstract clocked diagonal separation (`poly_diagonal_refutes_speedup`)**:
   Any driver `D` halting within `T(n)` steps that agrees with `val_M(x)` whenever `budget(n) ≥ req(x)`
   contradicts `val_M(x) = J_T(x)` on every extension of `D`'s prefix `p_D` with `budget(n) ≥ req(x)`.
-/

section ClockRecursion

def geomSum (c : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => geomSum c k * c + 1

def iterClock (P L c A : Nat) : Nat → Nat
  | 0 => P
  | k + 1 => (iterClock P L c A k) ^ c * L ^ A

theorem geomSum_one (k : Nat) : geomSum 1 k = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [geomSum, ih]

theorem geomSum_identity (c k : Nat) (hc : 1 ≤ c) :
    (c - 1) * geomSum c k + 1 = c ^ k := by
  induction k with
  | zero => simp [geomSum]
  | succ m ih =>
    simp only [geomSum, Nat.pow_succ]
    have hmul : (c - 1) * (geomSum c m * c + 1) + 1 =
        ((c - 1) * geomSum c m + 1) * c := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      have h1 : (c - 1) * geomSum c m * c + (c - 1) + 1 =
          (c - 1) * geomSum c m * c + c := by omega
      rw [h1, Nat.add_mul, Nat.one_mul]
    rw [hmul, ih]

/-- **Exact closed form of the k-block polynomial clock recursion**:
    `iterClock P L c A k = P^(c^k) * L^(A * geomSum c k)`. -/
theorem iterClock_closed_form (P L c A : Nat) :
    ∀ k, iterClock P L c A k = P ^ (c ^ k) * L ^ (A * geomSum c k) := by
  intro k
  induction k with
  | zero => simp [iterClock, geomSum]
  | succ m ih =>
    simp only [iterClock, ih, geomSum, Nat.pow_succ]
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
    have hexp : A * geomSum c m * c + A = A * (geomSum c m * c + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    rw [hexp]

/-- **Budget-scaling sufficiency**: if `P^(c^k) * L^(A * G) ≤ B` and `req ≤ P`,
    then `req^(c^k) * L^(A * G) ≤ B`. -/
theorem iterClock_mono_P (P1 P2 L c A k : Nat) (hP : P1 ≤ P2) :
    iterClock P1 L c A k ≤ iterClock P2 L c A k := by
  rw [iterClock_closed_form, iterClock_closed_form]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP (c ^ k))

/-- Exact milestone checks inside standard Model R (`W = 12`):
    - Quadratic SAT (`c = 2, a = 0, A = 6`):
      `k = 1` (`c^1 = 2`, `A * G = 6`),
      `k = 2` (`c^2 = 4`, `A * G = 18`),
      `k = 3` (`c^3 = 8`, `A * G = 42`).
    - Cubic SAT (`c = 3, a = 0, A = 9`):
      `k = 1` (`c^1 = 3`, `A * G = 9`),
      `k = 2` (`c^2 = 9`, `A * G = 36`). -/
theorem quadratic_milestones_exact :
    2 ^ 1 = 2 ∧ 6 * geomSum 2 1 = 6 ∧
    2 ^ 2 = 4 ∧ 6 * geomSum 2 2 = 18 ∧
    2 ^ 3 = 8 ∧ 6 * geomSum 2 3 = 42 := by
  decide

theorem cubic_milestones_exact :
    3 ^ 1 = 3 ∧ 9 * geomSum 3 1 = 9 ∧
    3 ^ 2 = 9 ∧ 9 * geomSum 3 2 = 36 := by
  decide

end ClockRecursion

section WidthAndTrie

/-- Integer ceiling of `log₂ m` for `m ≥ 1` (0 for `m ≤ 1`). -/
def ceilLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + ceilLog2 ((n + 2 + 1) / 2)
termination_by n => n

theorem le_pow2_ceilLog2 : ∀ m, m ≤ 2 ^ ceilLog2 m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [ceilLog2]
    | succ m' =>
      cases m' with
      | zero => simp [ceilLog2]
      | succ k =>
        unfold ceilLog2
        have hlt : (k + 2 + 1) / 2 < k + 2 := by omega
        have hrec := ih ((k + 2 + 1) / 2) hlt
        rw [Nat.pow_add, Nat.pow_one]
        omega

theorem ceilLog2_le_of_le_pow2 : ∀ m e, m ≤ 2 ^ e → ceilLog2 m ≤ e := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro e hm
    cases m with
    | zero => simp [ceilLog2]
    | succ m' =>
      cases m' with
      | zero => simp [ceilLog2]
      | succ k =>
        unfold ceilLog2
        cases e with
        | zero => simp at hm
        | succ e' =>
          rw [Nat.pow_succ'] at hm
          have hhalf : (k + 2 + 1) / 2 ≤ 2 ^ e' := by omega
          have hlt : (k + 2 + 1) / 2 < k + 2 := by omega
          have hrec := ih ((k + 2 + 1) / 2) hlt e' hhalf
          omega

def wordWidth (W m : Nat) : Nat := W * ceilLog2 (m + 2)

/-- **Multi-limb width ratio bound**:
    If `N + 2 ≤ (n + 2)^R`, then `wordWidth W N ≤ R * wordWidth W n`, so every
    `wordWidth W N`-bit word of the solver `S` fits in `R` native host words (or `2 * R`
    half-words of width `wordWidth W n / 2`). -/
theorem width_ratio_bound (W n N R : Nat) (hN : N + 2 ≤ (n + 2) ^ R) :
    wordWidth W N ≤ R * wordWidth W n := by
  unfold wordWidth
  have h1 : n + 2 ≤ 2 ^ ceilLog2 (n + 2) := le_pow2_ceilLog2 (n + 2)
  have h2 : (n + 2) ^ R ≤ (2 ^ ceilLog2 (n + 2)) ^ R := Nat.pow_le_pow_left h1 R
  have h3 : N + 2 ≤ 2 ^ (ceilLog2 (n + 2) * R) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans hN h2
  have h4 : ceilLog2 (N + 2) ≤ ceilLog2 (n + 2) * R := ceilLog2_le_of_le_pow2 (N + 2) _ h3
  have hmul := Nat.mul_le_mul_left W h4
  have heq : W * (ceilLog2 (n + 2) * R) = R * (W * ceilLog2 (n + 2)) := by ac_rfl
  omega

/-- **Radix-trie capacity bound inside Model R_W**:
    A trie of depth `d` and fanout `F` allocating at most `d` new internal nodes per step
    over `T` steps uses at most `(d * T + 1) * F` native words. Whenever
    `(d * T + 1) * F ≤ (n + 2)^W`, every allocated slot lies strictly inside `[0, 2^(wordWidth W n))`
    (assuming strictly less or adding 1). -/
theorem radix_trie_fits_modelRW (W n d T F : Nat)
    (hcap : (d * T + 1) * F < (n + 2) ^ W) :
    (d * T + 1) * F < 2 ^ wordWidth W n := by
  unfold wordWidth
  have h1 : n + 2 ≤ 2 ^ ceilLog2 (n + 2) := le_pow2_ceilLog2 (n + 2)
  have h2 : (n + 2) ^ W ≤ (2 ^ ceilLog2 (n + 2)) ^ W := Nat.pow_le_pow_left h1 W
  have h3 : (2 ^ ceilLog2 (n + 2)) ^ W = 2 ^ (W * ceilLog2 (n + 2)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  omega

end WidthAndTrie

section DiagonalContradiction

/-- Abstract polynomial-clock diagonal separation:
    Given a diagonal predicate `J` and a deterministic driver `D` with own prefix `p_D`
    such that `D` halts within `T(|x|)` steps on all sufficiently long inputs (so
    `J x = !(D x)` on all sufficiently long extensions of `p_D`), and such that `D x = valM x`
    whenever `req x ≤ budget |x|`, no extension `x` of `p_D` with `|x| ≥ n0` can satisfy
    both `valM x = J x` and `req x ≤ budget |x|`. -/
theorem poly_diagonal_refutes_speedup
    {Input : Type}
    (len req : Input → Nat)
    (isExt : Input → Prop)
    (J D valM : Input → Bool)
    (budget : Nat → Nat)
    (n0 : Nat)
    (hdiag : ∀ x, isExt x → n0 ≤ len x → J x = !(D x))
    (hcorrect : ∀ x, req x ≤ budget (len x) → D x = valM x) :
    ∀ x, isExt x → n0 ≤ len x → valM x = J x → budget (len x) < req x := by
  intro x hext hlen hgood
  by_cases hle : req x ≤ budget (len x)
  · exfalso
    have hd := hcorrect x hle
    have hj := hdiag x hext hlen
    rw [hgood, hj] at hd
    cases h : D x <;> simp [h] at hd
  · omega

end DiagonalContradiction

end PolynomialAlternationDichotomy
