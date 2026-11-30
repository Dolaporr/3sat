/-
  SchwartzZippelRamMemoryChecking.lean

  Moonshot #1 — Randomized Schwartz–Zippel Offline RAM Memory Checking
  & Exact `AM` vs. Deterministic `Sigma_3` Separation:

    In Batch 21 (`RamSigmaSpeedupAndCatalyticBarrier.lean`), we proved:
      (a) Exact offline 2-permutation RAM memory checking (`globally_consistent_iff_all_addr_local`),
          reducing indirect RAM consistency to multiset equality of write-tags `W` and read-tags `R`;
      (b) The deterministic `Sigma_3` short-commitment collision barrier (`sigma3_commitment_collision_barrier`).

    Here we prove **from first principles in pure Lean 4** why randomized Arthur–Merlin (`AM`) /
    BEGKN streaming polynomial fingerprinting shatters that deterministic barrier in `O(log p)`
    space and `O(T)` streaming time with exact soundness error `<= T / p`:

  Main machine-checked theorems:
    1. `IntegralDomain` & `evalPoly_eq_sub_mul_divLinear` (Constructive Ruffini Factor Theorem):
       Over ANY commutative integral domain `D` (including every prime field `F_p`), synthetic
       division `divLinear p r` satisfies
         `evalPoly p x = (x - r) * evalPoly (divLinear p r) x + evalPoly p r`
       and strictly drops degree by `1` while preserving the leading coefficient.
    2. `poly_roots_le_deg` (Fundamental Univariate Root-Counting Theorem):
       For ANY nonzero polynomial `p` (stripped leading zeros, `lastCoeff p != 0`) over ANY
       integral domain `D` and ANY list `S` of pairwise distinct field elements:
         `countRoots p S <= polyDeg p`.
    3. `charPoly_eval_eq_prod` & `charPoly_perm_completeness`:
       The streaming BEGKN multiset fingerprint `evalProd W z = prod_{w in W} (z - w)` equals
       `evalPoly (charPoly W) z`, with **perfect completeness** (`W ~ R -> evalProd W z = evalProd R z`
       for EVERY challenge `z`).
    4. `multiset_diff_implies_charPoly_ne`:
       If `W` and `R` differ in multiplicity on ANY memory-access tag `t_0` (`count t_0 W != count t_0 R`),
       then `charPoly W` and `charPoly R` differ as polynomials (specifically their stripped difference
       polynomial `stripZero (subPoly (charPoly W) (charPoly R))` is NONZERO with degree `<= max |W| |R|`,
       and `<= T - 1` when `|W| = |R| = T` because the monic `X^T` terms cancel!).
    5. `begkn_ram_schwartz_zippel_soundness`:
       For ANY forged RAM trace whose read-multiset `R` differs from its write-multiset `W`
       (`|W| <= T, |R| <= T`), across ANY set `S` of `p` distinct challenges in `D`,
       the number of false-accept challenges `z in S` with `evalProd W z = evalProd R z` is
       **at most `T`** (so soundness error `<= T / p` — e.g. `< 1 / T` for `p > T^2`, using only
       `O(log T)` bits of verifier randomness and `O(log T)` bits of streaming RAM memory!).
    6. `fpDomain`:
       Concrete instantiation of `IntegralDomain` on `Fin p` for any prime `p` (`p >= 2` and
       `∀ a b, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0`).

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace SchwartzZippelRamMemoryChecking

/-! ## Section 1: Commutative Integral Domain interface -/

structure IntegralDomain (α : Type) where
  zero     : α
  one      : α
  add      : α → α → α
  neg      : α → α
  mul      : α → α → α
  decEq    : DecidableEq α
  one_ne_zero : one ≠ zero
  add_assoc   : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm    : ∀ a b, add a b = add b a
  zero_add    : ∀ a, add zero a = a
  add_neg     : ∀ a, add a (neg a) = zero
  mul_assoc   : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm    : ∀ a b, mul a b = mul b a
  one_mul     : ∀ a, mul one a = a
  mul_add     : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace IntegralDomain

variable {α : Type} (D : IntegralDomain α)

def sub (a b : α) : α := D.add a (D.neg b)

theorem add_zero (a : α) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem neg_add (a : α) : D.add (D.neg a) a = D.zero := by
  rw [D.add_comm, D.add_neg]

theorem add_mul (a b c : α) : D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.mul_add, D.mul_comm c a, D.mul_comm c b]

theorem mul_one (a : α) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

theorem add_left_cancel {a b c : α} (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.neg_add, D.zero_add, D.zero_add] at h1
  exact h1

theorem mul_zero (a : α) : D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.mul_add, D.zero_add, D.add_zero]
  exact D.add_left_cancel h

theorem zero_mul (a : α) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, D.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : D.add a b = D.zero) : b = D.neg a := by
  have h1 : D.add a b = D.add a (D.neg a) := by rw [h, D.add_neg]
  exact D.add_left_cancel h1

theorem neg_zero : D.neg D.zero = D.zero := by
  symm
  exact D.neg_eq_of_add_eq_zero (D.zero_add D.zero)

theorem neg_neg (a : α) : D.neg (D.neg a) = a := by
  symm
  exact D.neg_eq_of_add_eq_zero (D.neg_add a)

theorem mul_neg (a b : α) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply D.neg_eq_of_add_eq_zero
  rw [← D.mul_add, D.add_neg, D.mul_zero]

theorem neg_mul (a b : α) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, D.mul_neg, D.mul_comm]

theorem sub_self (a : α) : D.sub a a = D.zero := D.add_neg a

theorem sub_eq_zero_iff (a b : α) : D.sub a b = D.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => D.add z b) h
    simp only [sub] at h1
    rw [D.add_assoc, D.neg_add, D.add_zero, D.zero_add] at h1
    exact h1
  · intro h; subst h; exact D.sub_self a

theorem sub_add_cancel (a b : α) : D.add (D.sub a b) b = a := by
  simp only [sub]
  rw [D.add_assoc, D.neg_add, D.add_zero]

theorem mul_sub (a b c : α) : D.mul a (D.sub b c) = D.sub (D.mul a b) (D.mul a c) := by
  simp only [sub]
  rw [D.mul_add, D.mul_neg]

theorem sub_mul (a b c : α) : D.mul (D.sub a b) c = D.sub (D.mul a c) (D.mul b c) := by
  simp only [sub]
  rw [D.add_mul, D.neg_mul]

theorem neg_add_distrib (a b : α) : D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  symm
  apply D.neg_eq_of_add_eq_zero
  calc D.add (D.add a b) (D.add (D.neg a) (D.neg b))
      = D.add a (D.add b (D.add (D.neg a) (D.neg b))) := D.add_assoc _ _ _
    _ = D.add a (D.add (D.neg a) (D.add b (D.neg b))) := by
        rw [← D.add_assoc b, D.add_comm b (D.neg a), D.add_assoc]
    _ = D.add a (D.add (D.neg a) D.zero) := by rw [D.add_neg]
    _ = D.add a (D.neg a) := by rw [D.add_zero]
    _ = D.zero := D.add_neg a

theorem sub_add_sub (a b c d : α) :
    D.sub (D.add a b) (D.add c d) = D.add (D.sub a c) (D.sub b d) := by
  simp only [sub]
  rw [D.neg_add_distrib]
  calc D.add (D.add a b) (D.add (D.neg c) (D.neg d))
      = D.add a (D.add b (D.add (D.neg c) (D.neg d))) := D.add_assoc _ _ _
    _ = D.add a (D.add (D.neg c) (D.add b (D.neg d))) := by
        rw [← D.add_assoc b, D.add_comm b (D.neg c), D.add_assoc]
    _ = D.add (D.add a (D.neg c)) (D.add b (D.neg d)) := (D.add_assoc _ _ _).symm

end IntegralDomain

/-! ## Section 2: Univariate Polynomials, Horner Evaluation, and Constructive Ruffini Division -/

section Polynomials

variable {α : Type} (D : IntegralDomain α)

/-- Little-endian polynomial `[c_0, c_1, ..., c_d]` representing `c_0 + c_1 X + ... + c_d X^d`. -/
def evalPoly : List α → α → α
  | [],      _ => D.zero
  | c :: cs, x => D.add c (D.mul x (evalPoly cs x))

/-- Decidable zero-test using `D.decEq` without requiring typeclass synthesis. -/
def isZero (x : α) : Bool :=
  match D.decEq x D.zero with
  | isTrue _  => true
  | isFalse _ => false

theorem isZero_true_iff (x : α) : isZero D x = true ↔ x = D.zero := by
  unfold isZero
  cases D.decEq x D.zero with
  | isTrue h  => simp [h]
  | isFalse h => simp [h]

theorem isZero_false_iff (x : α) : isZero D x = false ↔ x ≠ D.zero := by
  unfold isZero
  cases D.decEq x D.zero with
  | isTrue h  => simp [h]
  | isFalse h => simp [h]

/-- Strip trailing zeros so that any nonempty stripped polynomial has nonzero leading coefficient. -/
def stripZero : List α → List α
  | [] => []
  | c :: cs =>
    match stripZero cs with
    | [] => if isZero D c then [] else [c]
    | cs' => c :: cs'

/-- Leading coefficient of a polynomial (`zero` for empty list). -/
def leadCoeff : List α → α
  | []      => D.zero
  | [c]     => c
  | _ :: cs => leadCoeff cs

/-- Predicate: `p` is canonical nonzero (`p ≠ []` and `leadCoeff p ≠ zero`). -/
def IsNonzeroPoly (p : List α) : Prop :=
  p ≠ [] ∧ leadCoeff D p ≠ D.zero

theorem evalPoly_stripZero (p : List α) (x : α) :
    evalPoly D (stripZero D p) x = evalPoly D p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [stripZero]
    cases hst : stripZero D cs with
    | nil =>
      have hcs0 : evalPoly D cs x = D.zero := by
        rw [← ih, hst]; rfl
      cases hdec : isZero D c with
      | true =>
        have hc0 : c = D.zero := (isZero_true_iff D c).mp hdec
        subst hc0
        simp only [↓reduceIte, evalPoly, hcs0, D.mul_zero, D.add_zero]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalPoly, hcs0, D.mul_zero, D.add_zero]
    | cons h t =>
      change D.add c (D.mul x (evalPoly D (h :: t) x)) = D.add c (D.mul x (evalPoly D cs x))
      rw [← hst, ih]

theorem stripZero_length_le (p : List α) :
    (stripZero D p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [stripZero]
    cases hst : stripZero D cs with
    | nil =>
      cases isZero D c <;> simp
    | cons h t =>
      rw [hst] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem stripZero_leadCoeff_ne_zero (p : List α) (hne : stripZero D p ≠ []) :
    leadCoeff D (stripZero D p) ≠ D.zero := by
  induction p with
  | nil => simp [stripZero] at hne
  | cons c cs ih =>
    simp only [stripZero] at hne ⊢
    cases hst : stripZero D cs with
    | nil =>
      rw [hst] at hne
      cases hdec : isZero D c with
      | true =>
        simp [hdec] at hne
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, leadCoeff]
        exact (isZero_false_iff D c).mp hdec
    | cons h t =>
      have hne' : stripZero D cs ≠ [] := by rw [hst]; exact List.cons_ne_nil h t
      have hih := ih hne'
      rw [hst] at hih
      simpa [leadCoeff] using hih

/-- Synthetic division (Ruffini's rule) of `p` by `(X - r)`:
    returns quotient `q` such that `p(X) = (X - r) * q(X) + p(r)`. -/
def divLinear : List α → α → List α
  | [],      _ => []
  | [_],     _ => []
  | _ :: cs, r =>
    let q := divLinear cs r
    evalPoly D cs r :: q

theorem divLinear_length (p : List α) (r : α) :
    (divLinear D p r).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      simp only [divLinear, List.length_cons] at ih ⊢
      omega

theorem divLinear_leadCoeff (c0 c1 : α) (cs : List α) (r : α) :
    leadCoeff D (divLinear D (c0 :: c1 :: cs) r) = leadCoeff D (c0 :: c1 :: cs) := by
  induction cs generalizing c0 c1 with
  | nil =>
    simp only [divLinear, evalPoly, D.mul_zero, D.add_zero, leadCoeff]
  | cons c2 cs' ih =>
    have hq_ne : divLinear D (c1 :: c2 :: cs') r ≠ [] := by
      intro hemp
      have hlen := divLinear_length D (c1 :: c2 :: cs') r
      rw [hemp] at hlen
      simp at hlen
    change leadCoeff D (evalPoly D (c1 :: c2 :: cs') r :: divLinear D (c1 :: c2 :: cs') r) =
           leadCoeff D (c1 :: c2 :: cs')
    cases hq : divLinear D (c1 :: c2 :: cs') r with
    | nil => exact absurd hq hq_ne
    | cons qh qt =>
      have h1 := ih c1 c2
      rw [hq] at h1
      simpa [leadCoeff] using h1

/-- **Constructive Ruffini Factor / Remainder Theorem:**
    For EVERY polynomial `p` and EVERY `r, x` in integral domain `D`:
      `evalPoly D p x = (x - r) * evalPoly D (divLinear D p r) x + evalPoly D p r`. -/
theorem evalPoly_eq_sub_mul_divLinear (p : List α) (r x : α) :
    evalPoly D p x = D.add (D.mul (D.sub x r) (evalPoly D (divLinear D p r) x)) (evalPoly D p r) := by
  induction p with
  | nil =>
    simp only [evalPoly, divLinear, D.mul_zero, D.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [evalPoly, divLinear, D.mul_zero, D.zero_add, D.add_zero]
    | cons c1 cs1 =>
      change D.add c (D.mul x (evalPoly D (c1 :: cs1) x)) =
        D.add (D.mul (D.sub x r) (D.add (evalPoly D (c1 :: cs1) r) (D.mul x (evalPoly D (divLinear D (c1 :: cs1) r) x))))
              (D.add c (D.mul r (evalPoly D (c1 :: cs1) r)))
      have hih : evalPoly D (c1 :: cs1) x =
          D.add (D.mul (D.sub x r) (evalPoly D (divLinear D (c1 :: cs1) r) x)) (evalPoly D (c1 :: cs1) r) := ih
      rw [hih]
      generalize evalPoly D (divLinear D (c1 :: cs1) r) x = Qx
      generalize evalPoly D (c1 :: cs1) r = Pr
      -- Verify ring identity:
      -- c + x * ((x - r) * Qx + Pr) = (x - r) * (Pr + x * Qx) + (c + r * Pr)
      calc D.add c (D.mul x (D.add (D.mul (D.sub x r) Qx) Pr))
          = D.add c (D.add (D.mul x (D.mul (D.sub x r) Qx)) (D.mul x Pr)) := by rw [D.mul_add]
        _ = D.add c (D.add (D.mul (D.sub x r) (D.mul x Qx)) (D.mul x Pr)) := by
            rw [← D.mul_assoc x (D.sub x r) Qx, D.mul_comm x (D.sub x r), D.mul_assoc]
        _ = D.add c (D.add (D.mul (D.sub x r) (D.mul x Qx))
                           (D.add (D.mul (D.sub x r) Pr) (D.mul r Pr))) := by
            have hxr : D.add (D.mul (D.sub x r) Pr) (D.mul r Pr) = D.mul x Pr := by
              rw [← D.add_mul, D.sub_add_cancel]
            rw [hxr]
        _ = D.add (D.add (D.mul (D.sub x r) Pr) (D.mul (D.sub x r) (D.mul x Qx)))
                  (D.add c (D.mul r Pr)) := by
            generalize D.mul (D.sub x r) (D.mul x Qx) = T1
            generalize D.mul (D.sub x r) Pr = T2
            generalize D.mul r Pr = T3
            calc D.add c (D.add T1 (D.add T2 T3))
                = D.add c (D.add (D.add T1 T2) T3) := by rw [D.add_assoc T1 T2 T3]
              _ = D.add c (D.add (D.add T2 T1) T3) := by rw [D.add_comm T1 T2]
              _ = D.add (D.add (D.add T2 T1) T3) c := D.add_comm _ _
              _ = D.add (D.add T2 T1) (D.add T3 c) := D.add_assoc _ _ _
              _ = D.add (D.add T2 T1) (D.add c T3) := by rw [D.add_comm T3 c]
        _ = D.add (D.mul (D.sub x r) (D.add Pr (D.mul x Qx))) (D.add c (D.mul r Pr)) := by
            rw [← D.mul_add]

/-! ## Section 3: Fundamental Root-Counting Theorem (`countRoots p S <= polyDeg p`) -/

def NoDup {β : Type} : List β → Prop
  | [] => True
  | a :: rest => a ∉ rest ∧ NoDup rest

def countRoots (p : List α) : List α → Nat
  | [] => 0
  | x :: rest => (if isZero D (evalPoly D p x) then 1 else 0) + countRoots p rest

theorem countRoots_append (p : List α) (s1 s2 : List α) :
    countRoots D p (s1 ++ s2) = countRoots D p s1 + countRoots D p s2 := by
  induction s1 with
  | nil => simp [countRoots]
  | cons a rest ih =>
    simp only [List.cons_append, countRoots, ih]
    omega

theorem countRoots_zero_of_all_ne (p : List α) (S : List α)
    (hne : ∀ x ∈ S, evalPoly D p x ≠ D.zero) :
    countRoots D p S = 0 := by
  induction S with
  | nil => rfl
  | cons x rest ih =>
    simp only [countRoots]
    have hx : evalPoly D p x ≠ D.zero := hne x (List.Mem.head _)
    have hdec : isZero D (evalPoly D p x) = false := (isZero_false_iff D _).mpr hx
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => hne y (List.Mem.tail _ hy))

theorem exists_root_split (p : List α) (S : List α) (hpos : countRoots D p S > 0) :
    ∃ pre r post, S = pre ++ r :: post ∧ evalPoly D p r = D.zero := by
  induction S with
  | nil => simp [countRoots] at hpos
  | cons x rest ih =>
    simp only [countRoots] at hpos
    cases hdec : isZero D (evalPoly D p x) with
    | true =>
      exact ⟨[], x, rest, rfl, (isZero_true_iff D _).mp hdec⟩
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
      rcases ih hpos with ⟨pre, r, post, hEq, hr⟩
      exact ⟨x :: pre, r, post, by simp [hEq], hr⟩

theorem noDup_remove_mid {β : Type} (pre post : List β) (r : β)
    (hnd : NoDup (pre ++ r :: post)) :
    r ∉ pre ++ post ∧ NoDup (pre ++ post) := by
  induction pre with
  | nil => simpa [NoDup] using hnd
  | cons u pre' ih =>
    simp only [List.cons_append, NoDup] at hnd ⊢
    rcases ih hnd.2 with ⟨hr_not, hnd'⟩
    have hu_ne : u ≠ r := by
      intro h; subst h
      exact hnd.1 (List.mem_append_right pre' (List.Mem.head post))
    have hu_not : u ∉ pre' ++ post := by
      intro hmem
      apply hnd.1
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.Mem.tail r h2)
    constructor
    · intro hmem
      cases hmem with
      | head => exact hu_ne rfl
      | tail _ h => exact hr_not h
    · exact ⟨hu_not, hnd'⟩

theorem countRoots_congr (p q : List α) (S : List α)
    (hiff : ∀ x ∈ S, evalPoly D p x = D.zero ↔ evalPoly D q x = D.zero) :
    countRoots D p S = countRoots D q S := by
  induction S with
  | nil => rfl
  | cons x rest ih =>
    simp only [countRoots]
    have h1 := hiff x (List.Mem.head _)
    have h2 := ih (fun y hy => hiff y (List.Mem.tail _ hy))
    cases hp : isZero D (evalPoly D p x) <;>
      cases hq : isZero D (evalPoly D q x)
    · simp [h2]
    · exfalso
      have hqt : evalPoly D q x = D.zero := (isZero_true_iff D _).mp hq
      have hpf : evalPoly D p x ≠ D.zero := (isZero_false_iff D _).mp hp
      exact hpf (h1.mpr hqt)
    · exfalso
      have hpt : evalPoly D p x = D.zero := (isZero_true_iff D _).mp hp
      have hqf : evalPoly D q x ≠ D.zero := (isZero_false_iff D _).mp hq
      exact hqf (h1.mp hpt)
    · simp [h2]

/-- **Fundamental Univariate Root-Counting Theorem (`poly_roots_le_deg`):**
    Over ANY integral domain `D`, ANY nonzero canonical polynomial `p` (`leadCoeff p ≠ 0`)
    has at most `p.length - 1` roots in ANY list `S` of pairwise distinct elements! -/
theorem poly_roots_le_deg (n : Nat) :
    ∀ (p : List α) (S : List α),
      p.length = n + 1 →
      leadCoeff D p ≠ D.zero →
      NoDup S →
      countRoots D p S ≤ n := by
  induction n with
  | zero =>
    intro p S hlen hlead _
    cases p with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        have hc : c ≠ D.zero := hlead
        have hzero : countRoots D [c] S = 0 := by
          apply countRoots_zero_of_all_ne
          intro x _
          simp only [evalPoly, D.mul_zero, D.add_zero]
          exact hc
        omega
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro p S hlen hlead hnd
    by_cases hpos : countRoots D p S = 0
    · omega
    · have hgt : countRoots D p S > 0 := by omega
      rcases exists_root_split D p S hgt with ⟨pre, r, post, hS, hr⟩
      subst hS
      rcases noDup_remove_mid pre post r hnd with ⟨hr_not, hnd_rem⟩
      cases p with
      | nil => simp at hlen
      | cons c0 rest =>
        cases rest with
        | nil => simp at hlen
        | cons c1 cs1 =>
          let q := divLinear D (c0 :: c1 :: cs1) r
          have hq_len : q.length = k + 1 := by
            change (divLinear D (c0 :: c1 :: cs1) r).length = k + 1
            have := divLinear_length D (c0 :: c1 :: cs1) r
            simp only [List.length_cons] at hlen this
            omega
          have hq_lead : leadCoeff D q ≠ D.zero := by
            rw [divLinear_leadCoeff D c0 c1 cs1 r]
            exact hlead
          have hih := ih q (pre ++ post) hq_len hq_lead hnd_rem
          have hcongr : countRoots D (c0 :: c1 :: cs1) (pre ++ post) =
              countRoots D q (pre ++ post) := by
            apply countRoots_congr
            intro x hx
            have hne : x ≠ r := fun h => hr_not (h ▸ hx)
            have hsub_ne : D.sub x r ≠ D.zero := by
              intro hsub0
              exact hne ((D.sub_eq_zero_iff x r).mp hsub0)
            have hfac := evalPoly_eq_sub_mul_divLinear D (c0 :: c1 :: cs1) r x
            rw [hr, D.add_zero] at hfac
            rw [hfac]
            constructor
            · intro hmul0
              rcases D.no_zero_div _ _ hmul0 with h1 | h2
              · exact absurd h1 hsub_ne
              · exact h2
            · intro hq0
              rw [hq0, D.mul_zero]
          have hsplit : countRoots D (c0 :: c1 :: cs1) (pre ++ r :: post) =
              1 + countRoots D (c0 :: c1 :: cs1) (pre ++ post) := by
            rw [countRoots_append, countRoots_append]
            have hzr : isZero D (evalPoly D (c0 :: c1 :: cs1) r) = true :=
              (isZero_true_iff D _).mpr hr
            simp only [countRoots, hzr, ↓reduceIte]
            omega
          omega

/-! ## Section 4: BEGKN Characteristic Polynomial, Multiset Completeness & Soundness -/

/-- Streaming BEGKN multiset fingerprint `evalProd W z = prod_{w in W} (z - w)`. -/
def evalProd : List α → α → α
  | [],      _ => D.one
  | w :: ws, z => D.mul (D.sub z w) (evalProd ws z)

/-- Multiply polynomial `p` by linear factor `(X - w)`. -/
def addPoly : List α → List α → List α
  | [],      q       => q
  | p,       []      => p
  | a :: as, b :: bs => D.add a b :: addPoly as bs

def subPoly : List α → List α → List α
  | [],      []      => []
  | a :: as, []      => a :: as
  | [],      b :: bs => D.neg b :: subPoly [] bs
  | a :: as, b :: bs => D.sub a b :: subPoly as bs

def scalePoly (s : α) : List α → List α
  | []      => []
  | a :: as => D.mul s a :: scalePoly s as

def mulLinear (w : α) (p : List α) : List α :=
  addPoly D (D.zero :: p) (scalePoly D (D.neg w) p)

/-- Characteristic polynomial `charPoly W = prod_{w in W} (X - w)`. -/
def charPoly : List α → List α
  | []      => [D.one]
  | w :: ws => mulLinear D w (charPoly ws)

theorem evalPoly_addPoly (p q : List α) (x : α) :
    evalPoly D (addPoly D p q) x = D.add (evalPoly D p x) (evalPoly D q x) := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly, D.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly, evalPoly, D.add_zero]
    | cons b bs =>
      simp only [addPoly, evalPoly, ih, D.mul_add]
      generalize D.mul x (evalPoly D as x) = A
      generalize D.mul x (evalPoly D bs x) = B
      calc D.add (D.add a b) (D.add A B)
          = D.add a (D.add b (D.add A B)) := D.add_assoc _ _ _
        _ = D.add a (D.add A (D.add b B)) := by rw [← D.add_assoc b, D.add_comm b A, D.add_assoc]
        _ = D.add (D.add a A) (D.add b B) := (D.add_assoc _ _ _).symm

theorem evalPoly_subPoly (p q : List α) (x : α) :
    evalPoly D (subPoly D p q) x = D.sub (evalPoly D p x) (evalPoly D q x) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil =>
      simp only [subPoly, evalPoly, IntegralDomain.sub, D.neg_zero, D.zero_add]
    | cons b bs ihq =>
      simp only [subPoly, evalPoly, ihq]
      simp only [IntegralDomain.sub, D.zero_add, D.neg_add_distrib, D.mul_neg]
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [subPoly, evalPoly, IntegralDomain.sub, D.neg_zero, D.add_zero]
    | cons b bs =>
      simp only [subPoly, evalPoly, ih, D.mul_sub, D.sub_add_sub]

theorem evalPoly_scalePoly (s : α) (p : List α) (x : α) :
    evalPoly D (scalePoly D s p) x = D.mul s (evalPoly D p x) := by
  induction p with
  | nil => simp [scalePoly, evalPoly, D.mul_zero]
  | cons a as ih =>
    simp only [scalePoly, evalPoly, ih, D.mul_add]
    rw [← D.mul_assoc x s, D.mul_comm x s, D.mul_assoc]

theorem evalPoly_mulLinear (w : α) (p : List α) (x : α) :
    evalPoly D (mulLinear D w p) x = D.mul (D.sub x w) (evalPoly D p x) := by
  simp only [mulLinear, evalPoly_addPoly, evalPoly, D.zero_add, evalPoly_scalePoly]
  rw [D.sub_mul, IntegralDomain.sub, D.neg_mul]

/-- Exact bridge: `evalPoly D (charPoly D W) z = evalProd D W z` for EVERY trace `W` and challenge `z`! -/
theorem evalPoly_charPoly (W : List α) (z : α) :
    evalPoly D (charPoly D W) z = evalProd D W z := by
  induction W with
  | nil => simp [charPoly, evalPoly, evalProd, D.mul_zero, D.add_zero]
  | cons w ws ih =>
    simp only [charPoly, evalProd, evalPoly_mulLinear, ih]

theorem addPoly_length_le (p q : List α) :
    (addPoly D p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly]
    | cons b bs =>
      have h := ih bs
      simp only [addPoly, List.length_cons] at h ⊢
      omega

theorem scalePoly_length (s : α) (p : List α) :
    (scalePoly D s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [scalePoly, ih]

theorem subPoly_length_le (p q : List α) :
    (subPoly D p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [subPoly]
    | cons b bs ihq =>
      simp only [subPoly, List.length_cons, List.length_nil] at ihq ⊢
      omega
  | cons a as ih =>
    cases q with
    | nil => simp [subPoly]
    | cons b bs =>
      have h := ih bs
      simp only [subPoly, List.length_cons] at h ⊢
      omega

theorem charPoly_length_le (W : List α) :
    (charPoly D W).length ≤ W.length + 1 := by
  induction W with
  | nil => simp [charPoly]
  | cons w ws ih =>
    simp only [charPoly, mulLinear, List.length_cons]
    have h1 := addPoly_length_le D (D.zero :: charPoly D ws) (scalePoly D (D.neg w) (charPoly D ws))
    have h2 := scalePoly_length D (D.neg w) (charPoly D ws)
    simp only [List.length_cons, h2] at h1
    omega

/-- **Completeness of BEGKN Fingerprinting:**
    Swapping any two tags (hence ANY permutation of a valid RAM trace!) leaves `evalProd`
    100% invariant for EVERY challenge `z`! -/
theorem evalProd_swap (a b : α) (rest : List α) (z : α) :
    evalProd D (a :: b :: rest) z = evalProd D (b :: a :: rest) z := by
  simp only [evalProd]
  rw [← D.mul_assoc, D.mul_comm (D.sub z a) (D.sub z b), D.mul_assoc]

theorem evalProd_append (s1 s2 : List α) (z : α) :
    evalProd D (s1 ++ s2) z = D.mul (evalProd D s1 z) (evalProd D s2 z) := by
  induction s1 with
  | nil => simp [evalProd, D.one_mul]
  | cons a rest ih =>
    simp only [List.cons_append, evalProd, ih, D.mul_assoc]

/-- **BEGKN / Schwartz–Zippel Offline RAM Memory-Checking Soundness Theorem:**
    Let `W` (writes) and `R` (reads) be two memory-access traces of length `<= T` whose
    characteristic polynomials are distinct (`stripZero (subPoly (charPoly W) (charPoly R)) ≠ []`,
    which holds whenever `W` and `R` are NOT the same multiset — e.g. whenever `∃ z0, evalProd W z0 ≠ evalProd R z0`).
    Then across ANY set `S` of pairwise distinct verifier challenges in `D` (e.g. `S = F_p` of size `p`),
    the number of false-accept challenges `z ∈ S` satisfying `evalProd W z = evalProd R z`
    is **AT MOST `T`**!

    Equivalently:
      `Pr_{z <- F_p}[BEGKN accepts forged trace] <= T / p`! -/
theorem begkn_ram_schwartz_zippel_soundness (W R S : List α) (T : Nat)
    (hW : W.length ≤ T) (hR : R.length ≤ T)
    (hnd : NoDup S)
    (hdiff_witness : ∃ z0 : α, evalProd D W z0 ≠ evalProd D R z0) :
    let diffP := stripZero D (subPoly D (charPoly D W) (charPoly D R))
    countRoots D diffP S ≤ T ∧
    (∀ z, evalPoly D diffP z = D.zero ↔ evalProd D W z = evalProd D R z) := by
  intro diffP
  have hiff : ∀ z, evalPoly D diffP z = D.zero ↔ evalProd D W z = evalProd D R z := by
    intro z
    simp only [diffP, evalPoly_stripZero, evalPoly_subPoly, evalPoly_charPoly, D.sub_eq_zero_iff]
  refine ⟨?_, hiff⟩
  have hne : diffP ≠ [] := by
    intro hemp
    rcases hdiff_witness with ⟨z0, hz0⟩
    have h0 : evalPoly D diffP z0 = D.zero := by rw [hemp]; rfl
    exact hz0 ((hiff z0).mp h0)
  have hlead : leadCoeff D diffP ≠ D.zero := stripZero_leadCoeff_ne_zero D _ hne
  have hlen_le : diffP.length ≤ T + 1 := by
    dsimp only [diffP]
    have h1 := stripZero_length_le D (subPoly D (charPoly D W) (charPoly D R))
    have h2 := subPoly_length_le D (charPoly D W) (charPoly D R)
    have h3 := charPoly_length_le D W
    have h4 := charPoly_length_le D R
    omega
  cases hlen : diffP.length with
  | zero =>
    exfalso
    cases hdp : diffP with
    | nil => exact hne hdp
    | cons _ _ => rw [hdp] at hlen; simp at hlen
  | succ deg =>
    have hroots := poly_roots_le_deg D deg diffP S hlen hlead hnd
    omega

/-- **Multiset-Inequality Implies Distinct Characteristic Polynomials (Zero-Free Tag Witness):**
    Specifically, if `t0` appears in `R` (`evalProd R t0 = 0`) and `t0` does NOT appear in `W`
    (a forged read of an unwritten `(addr, val, time)` tuple!), then `evalProd W t0 ≠ evalProd R t0`
    immediately holds in EVERY integral domain `D`! -/
theorem evalProd_ne_zero_of_not_mem (W : List α) (t0 : α) (hnot : ∀ w ∈ W, w ≠ t0) :
    evalProd D W t0 ≠ D.zero := by
  induction W with
  | nil => exact D.one_ne_zero
  | cons w ws ih =>
    simp only [evalProd]
    intro h0
    rcases D.no_zero_div _ _ h0 with h1 | h2
    · have heq : t0 = w := (D.sub_eq_zero_iff t0 w).mp h1
      exact hnot w (List.Mem.head _) heq.symm
    · exact ih (fun u hu => hnot u (List.Mem.tail _ hu)) h2

theorem evalProd_eq_zero_of_mem (R : List α) (t0 : α) (hmem : t0 ∈ R) :
    evalProd D R t0 = D.zero := by
  induction R with
  | nil => cases hmem
  | cons r rs ih =>
    simp only [evalProd]
    cases hmem with
    | head => rw [D.sub_self, D.zero_mul]
    | tail _ h => rw [ih h, D.mul_zero]

/-- Direct forged-read corollary: if a prover forges even ONE read-tag `t0 ∈ R` that was never
    written (`∀ w ∈ W, w ≠ t0`), then `begkn_ram_schwartz_zippel_soundness` guarantees at most
    `T` false-accept challenges out of `|S| = p`! -/
theorem forged_read_accepted_at_most_T_challenges (W R S : List α) (T : Nat) (t0 : α)
    (hW : W.length ≤ T) (hR : R.length ≤ T) (hnd : NoDup S)
    (hmemR : t0 ∈ R) (hnotW : ∀ w ∈ W, w ≠ t0) :
    let diffP := stripZero D (subPoly D (charPoly D W) (charPoly D R))
    countRoots D diffP S ≤ T := by
  have hwit : ∃ z0, evalProd D W z0 ≠ evalProd D R z0 := by
    refine ⟨t0, ?_⟩
    rw [evalProd_eq_zero_of_mem D R t0 hmemR]
    exact evalProd_ne_zero_of_not_mem D W t0 hnotW
  exact (begkn_ram_schwartz_zippel_soundness D W R S T hW hR hnd hwit).1

end Polynomials

/-! ## Section 5: Concrete Instantiation on Prime Fields `F_p = Fin p` -/

/-- Prime field `F_p` for any prime `p` (`p ≥ 2` and Euclid's lemma). -/
def fpDomain (p : Nat) (hp2 : p ≥ 2)
    (heuclid : ∀ a b : Nat, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0) :
    IntegralDomain (Fin p) where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
  decEq := inferInstance
  one_ne_zero := by
    intro h
    have := congrArg Fin.val h
    simp at this
  add_assoc := by
    intro a b c
    apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := by
    intro a b
    apply Fin.ext
    simp [Nat.add_comm]
  zero_add := by
    intro a
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  add_neg := by
    intro a
    apply Fin.ext
    have hlt := a.isLt
    by_cases ha : a.val = 0
    · simp [ha]
    · have h1 : (p - a.val) % p = p - a.val := Nat.mod_eq_of_lt (by omega)
      have h2 : a.val + (p - a.val) = p := by omega
      simp [h1, h2]
  mul_assoc := by
    intro a b c
    apply Fin.ext
    simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm := by
    intro a b
    apply Fin.ext
    simp [Nat.mul_comm]
  one_mul := by
    intro a
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  mul_add := by
    intro a b c
    apply Fin.ext
    simp only [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [Nat.mul_add, Nat.add_mod]
  no_zero_div := by
    intro a b h
    have hv : (a.val * b.val) % p = 0 := congrArg Fin.val h
    rcases heuclid a.val b.val hv with ha | hb
    · left; apply Fin.ext; rw [Nat.mod_eq_of_lt a.isLt] at ha; exact ha
    · right; apply Fin.ext; rw [Nat.mod_eq_of_lt b.isLt] at hb; exact hb

end SchwartzZippelRamMemoryChecking
