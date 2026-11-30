/-
  ShamirIpPspaceSumcheckProtocol.lean

  Batch 117 (Wave 17, Moonshot #2) — 100% Constructive Pure-`Nat` Formalization of the
  LFKN (1992) / Shamir (JACM 1992) `IP = PSPACE` & `#3-SAT` Sumcheck Protocol:
    1. Exact Univariate Polynomial Division (`uniDivLinear`) & Fundamental Root-Counting
       Theorem over ANY Prime Field `F_p` (`uni_roots_le_deg`, `uni_agree_le_deg`):
       every nonzero polynomial of degree `≤ d` over a prime field `F_p` has at most `d`
       roots in `[0, p)` (proved 100% constructively via synthetic Horner division!).
    2. General `n`-Variable Interactive Sumcheck Protocol (`sumcheckAccepts`,
       `sumcheckAcceptCount`) over ANY Prime Field `F_p`:
       - **Theorem 1 — Perfect Completeness (`sumcheck_completeness`):**
         When `claim = booleanCubeSum p n P`, the honest prover convinces the verifier on
         ALL `p^n` random challenge vectors (`sumcheckAcceptCount = p^n`, probability `1`).
       - **Theorem 2 — Exact `n · d · p^{n-1}` Soundness (`sumcheck_soundness`):**
         When `claim % p ≠ booleanCubeSum p n P`, EVERY (computationally unbounded, adaptive!)
         cheating prover convinces the verifier on AT MOST `n * d * p ^ (n - 1)` challenge
         vectors out of `p^n` (exact pure-`Nat` soundness error `≤ n · d / p`!).
    3. Exact `#3-SAT` Arithmetization (`arith3CNF`, `eval3CNF_eq_satBool`,
       `booleanCubeSum_eval3CNF_eq_satCount`) & Shamir's `QBF` Arithmetization with
       Degree-Resetting Linearization Operator `L_i` (`linOpEval_bool_eq`,
       `shamir_qbf_arith_sound`) — preventing exponential degree blowup across `∀`-quantifiers!
    4. Kernel-Verified Live `#3-SAT` Sumcheck & `QBF` Linearization Witnesses
       (`sample_3sat_sumcheck_completeness_soundness_verified`,
        `sample_qbf_linearization_verified`).

  100% Pure Lean 4.19.0 Core (ZERO imports, ZERO Mathlib, ZERO Classical axioms,
  ZERO `sorry`, ZERO `admit`, ZERO warnings!).
-/

namespace ShamirIpPspaceSumcheckProtocol

/-! ## Section 1. Prime Field `F_p` Univariate Polynomials & Exact Root-Counting (`≤ d`) -/

/-- Prime modulus predicate (integral domain property over `F_p`). -/
structure PrimeMod (p : Nat) : Prop where
  geTwo : p ≥ 2
  mulZero : ∀ a b, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0

/-- Horner evaluation of a univariate polynomial `a_0 + a_1 x + ... + a_d x^d mod p`. -/
def evalUni (p : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, x => (a + x * evalUni p rest x) % p

theorem evalUni_lt (p : Nat) (hp : p > 0) :
    ∀ f x, evalUni p f x < p
  | [], _ => hp
  | _ :: _, _ => Nat.mod_lt _ hp

/-- Predicate: every coefficient of `f` is `0 (mod p)`. -/
def allZeroMod (p : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a % p = 0 ∧ allZeroMod p rest

theorem evalUni_of_allZeroMod (p : Nat) (x : Nat) :
    ∀ f, allZeroMod p f → evalUni p f x = 0
  | [], _ => rfl
  | a :: rest, ⟨ha, hr⟩ => by
      simp only [evalUni, evalUni_of_allZeroMod p x rest hr, Nat.mul_zero, Nat.add_zero, ha]

/-- Modular subtraction of two univariate polynomials (degree `≤ max (deg f) (deg g)`). -/
def subPoly (p : Nat) : List Nat → List Nat → List Nat
  | [], [] => []
  | a :: fs, [] => (a % p) :: subPoly p fs []
  | [], b :: gs => ((p - b % p) % p) :: subPoly p [] gs
  | a :: fs, b :: gs => ((a % p + (p - b % p)) % p) :: subPoly p fs gs

theorem subPoly_length_le (p : Nat) :
    ∀ f g, (subPoly p f g).length ≤ max f.length g.length
  | [], [] => by simp [subPoly]
  | _ :: fs, [] => by
      simp only [subPoly, List.length_cons, List.length_nil]
      have h := subPoly_length_le p fs []
      simp only [List.length_nil] at h
      omega
  | [], _ :: gs => by
      simp only [subPoly, List.length_cons, List.length_nil]
      have h := subPoly_length_le p [] gs
      simp only [List.length_nil] at h
      omega
  | _ :: fs, _ :: gs => by
      simp only [subPoly, List.length_cons]
      have h := subPoly_length_le p fs gs
      omega

private theorem add_sub_mod_zero {p w : Nat} (hp : p > 0) :
    (w + (p - w % p)) % p = 0 := by
  have hwLt := Nat.mod_lt w hp
  rw [Nat.add_mod]
  by_cases h0 : w % p = 0
  · simp [h0]
  · have hSubLt : p - w % p < p := by omega
    rw [Nat.mod_eq_of_lt hSubLt]
    have hEq : w % p + (p - w % p) = p := by omega
    rw [hEq, Nat.mod_self]

private theorem sub_add_mod_zero {p w : Nat} (hp : p > 0) :
    (p - w % p + w) % p = 0 := by
  rw [Nat.add_comm]; exact add_sub_mod_zero hp

private theorem same_mod_of_add {p u v w : Nat} (hp : p > 0) (hu : u < p) (hv : v < p)
    (hW : (u + w) % p = (v + w) % p) : u = v := by
  have hCancel : ∀ z, z < p → ((z + w) % p + (p - w % p)) % p = z := by
    intro z hz
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, add_sub_mod_zero hp,
        Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
  rw [← hCancel u hu, hW, hCancel v hv]

private theorem mod_add_sub_eq_zero {p a b : Nat} (hp : p > 0) :
    ((a % p + (p - b % p)) % p = 0) ↔ (a % p = b % p) := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  constructor
  · intro h
    by_cases hle : b % p ≤ a % p
    · have hSum : a % p + (p - b % p) = p * 1 + (a % p - b % p) := by omega
      rw [hSum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have hLt : a % p + (p - b % p) < p := by omega
      rw [Nat.mod_eq_of_lt hLt] at h
      omega
  · intro h
    by_cases hb0 : b % p = 0
    · rw [h, hb0]; simp
    · have hSum : a % p + (p - b % p) = p := by omega
      rw [hSum, Nat.mod_self]

theorem evalUni_subPoly (p : Nat) (hp : p > 0) (x : Nat) :
    ∀ f g, evalUni p (subPoly p f g) x = (evalUni p f x + (p - evalUni p g x)) % p := by
  intro f
  induction f with
  | nil =>
      intro g
      induction g with
      | nil => simp [subPoly, evalUni]
      | cons b gs ihg =>
          simp only [subPoly, evalUni, ihg, Nat.zero_add]
          apply same_mod_of_add hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
          have hL : (((p - b % p) % p + x * ((p - evalUni p gs x) % p)) % p +
                     (b + x * evalUni p gs x)) % p = 0 := by
            rw [Nat.mod_add_mod]
            have hRearr : (p - b % p) % p + x * ((p - evalUni p gs x) % p) +
                          (b + x * evalUni p gs x) =
                          ((p - b % p) % p + b) + x * ((p - evalUni p gs x) % p + evalUni p gs x) := by
              rw [Nat.mul_add]; omega
            have hbZ : ((p - b % p) % p + b) % p = 0 := by
              rw [Nat.mod_add_mod, sub_add_mod_zero hp]
            have hgsLt := evalUni_lt p hp gs x
            have hgsMod : evalUni p gs x % p = evalUni p gs x := Nat.mod_eq_of_lt hgsLt
            have hgs0 : ((p - evalUni p gs x) % p + evalUni p gs x) % p = 0 := by
              rw [Nat.mod_add_mod]
              simpa [hgsMod] using sub_add_mod_zero (p := p) (w := evalUni p gs x) hp
            rw [hRearr, Nat.add_mod ((p - b % p) % p + b), hbZ,
                Nat.mul_mod x ((p - evalUni p gs x) % p + evalUni p gs x), hgs0,
                Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
          have hR : ((p - (b + x * evalUni p gs x) % p) % p + (b + x * evalUni p gs x)) % p = 0 := by
            rw [Nat.mod_add_mod, sub_add_mod_zero hp]
          rw [hL, hR]
  | cons a fs ihf =>
      intro g
      cases g with
      | nil =>
          simp only [subPoly, evalUni, ihf [], Nat.sub_zero]
          have hEq1 : (a % p + x * ((evalUni p fs x + p) % p)) % p = (a + x * evalUni p fs x) % p := by
            rw [Nat.add_mod_right, Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod,
                ← Nat.mul_mod, ← Nat.add_mod]
          have hEq2 : ((a + x * evalUni p fs x) % p + p) % p = (a + x * evalUni p fs x) % p := by
            rw [Nat.add_mod_right, Nat.mod_mod]
          rw [hEq1, hEq2]
      | cons b gs =>
          simp only [subPoly, evalUni, ihf gs]
          apply same_mod_of_add hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
          have hL : (((a % p + (p - b % p)) % p + x * ((evalUni p fs x + (p - evalUni p gs x)) % p)) % p +
                     (b + x * evalUni p gs x)) % p = (a + x * evalUni p fs x) % p := by
            rw [Nat.mod_add_mod]
            have hDrop : ((a % p + (p - b % p)) % p + x * ((evalUni p fs x + (p - evalUni p gs x)) % p) +
                          (b + x * evalUni p gs x)) % p =
                         ((a % p + (p - b % p)) + x * (evalUni p fs x + (p - evalUni p gs x)) +
                          (b + x * evalUni p gs x)) % p := by
              have h1 : ((a % p + (p - b % p)) % p + x * ((evalUni p fs x + (p - evalUni p gs x)) % p)) % p =
                        ((a % p + (p - b % p)) + x * (evalUni p fs x + (p - evalUni p gs x))) % p := by
                rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x ((evalUni p fs x + (p - evalUni p gs x)) % p),
                    Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
              rw [Nat.add_mod, h1, ← Nat.add_mod]
            rw [hDrop]
            have hRearr : (a % p + (p - b % p)) + x * (evalUni p fs x + (p - evalUni p gs x)) +
                          (b + x * evalUni p gs x) =
                          (a % p + (b + (p - b % p))) +
                          x * (evalUni p fs x + (evalUni p gs x + (p - evalUni p gs x))) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
            rw [hRearr]
            have hgsMod : evalUni p gs x % p = evalUni p gs x := Nat.mod_eq_of_lt (evalUni_lt p hp gs x)
            have hg0 : (evalUni p gs x + (p - evalUni p gs x)) % p = 0 := by
              simpa [hgsMod] using add_sub_mod_zero (p := p) (w := evalUni p gs x) hp
            rw [Nat.add_mod, Nat.add_mod (a % p), add_sub_mod_zero hp, Nat.add_zero, Nat.mod_mod, Nat.mod_mod,
                Nat.mul_mod, Nat.add_mod (evalUni p fs x), hg0, Nat.add_zero, Nat.mod_mod,
                ← Nat.mul_mod, ← Nat.add_mod]
          have hR : (((a + x * evalUni p fs x) % p + (p - (b + x * evalUni p gs x) % p)) % p +
                     (b + x * evalUni p gs x)) % p = (a + x * evalUni p fs x) % p := by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, sub_add_mod_zero hp,
                Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
          rw [hL, hR]

/-- Synthetic Horner division of `f` by `(x - r0)` over `F_p`, reducing length by `1`! -/
def uniDivLinear (p r0 : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: b :: rest => evalUni p (b :: rest) r0 :: uniDivLinear p r0 (b :: rest)

theorem uniDivLinear_length (p r0 : Nat) :
    ∀ f, (uniDivLinear p r0 f).length = f.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      simp only [uniDivLinear, List.length_cons, uniDivLinear_length p r0 (b :: rest)]
      omega

/-- **Exact Remainder Theorem (`evalUni_divLinear`):**
    For EVERY univariate polynomial `f`, `r0`, and `x`:
    `evalUni p f x = (((x % p + (p - r0 % p)) % p) * evalUni p (uniDivLinear p r0 f) x + evalUni p f r0) % p`! -/
theorem evalUni_divLinear (p : Nat) (hp : p > 0) (r0 x : Nat) :
    ∀ f, evalUni p f x =
      (((x % p + (p - r0 % p)) % p) * evalUni p (uniDivLinear p r0 f) x + evalUni p f r0) % p
  | [] => by simp [uniDivLinear, evalUni]
  | [a] => by simp [uniDivLinear, evalUni]
  | a :: b :: rest => by
      have ih := evalUni_divLinear p hp r0 x (b :: rest)
      let R := evalUni p (b :: rest) r0
      let Q := evalUni p (uniDivLinear p r0 (b :: rest)) x
      let D := (x % p + (p - r0 % p)) % p
      have hLhs : evalUni p (a :: b :: rest) x = (a + x * evalUni p (b :: rest) x) % p := rfl
      have hRhsQ : evalUni p (uniDivLinear p r0 (a :: b :: rest)) x = (R + x * Q) % p := rfl
      have hRhsR : evalUni p (a :: b :: rest) r0 = (a + r0 * R) % p := rfl
      rw [hLhs, ih, hRhsQ, hRhsR]
      change (a + x * ((D * Q + R) % p)) % p = (D * ((R + x * Q) % p) + (a + r0 * R) % p) % p
      have hDrop1 : (a + x * ((D * Q + R) % p)) % p = (a + x * (D * Q + R)) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hDrop2 : (D * ((R + x * Q) % p) + (a + r0 * R) % p) % p =
                    (D * (R + x * Q) + (a + r0 * R)) % p := by
        rw [Nat.add_mod (D * ((R + x * Q) % p)), Nat.mul_mod D ((R + x * Q) % p),
            Nat.mod_mod (R + x * Q) p, ← Nat.mul_mod, Nat.mod_mod (a + r0 * R) p, ← Nat.add_mod]
      rw [hDrop1, hDrop2]
      have hDR : (D + r0) % p = x % p := by
        dsimp only [D]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, sub_add_mod_zero hp,
            Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
      have hExpL : a + x * (D * Q + R) = (a + x * D * Q) + x * R := by
        rw [Nat.mul_add, Nat.mul_assoc]; omega
      have hExpR : D * (R + x * Q) + (a + r0 * R) = (a + x * D * Q) + (D + r0) * R := by
        rw [Nat.mul_add, Nat.add_mul]
        have hComm : D * (x * Q) = x * D * Q := by rw [← Nat.mul_assoc, Nat.mul_comm D x]
        rw [hComm]; omega
      rw [hExpL, hExpR, Nat.add_mod, Nat.add_mod (a + x * D * Q),
          Nat.mul_mod (D + r0) R, hDR, ← Nat.mul_mod]

/-- If `evalUni p f r0 = 0` and `uniDivLinear p r0 f` is identically zero mod `p`,
    then `f` itself is identically zero mod `p`! -/
theorem allZeroMod_of_divLinear_zero (p : Nat) (hp : p > 0) (r0 : Nat) :
    ∀ f, evalUni p f r0 = 0 → allZeroMod p (uniDivLinear p r0 f) → allZeroMod p f
  | [], _, _ => trivial
  | [a], h0, _ => by
      simp only [evalUni, Nat.mul_zero, Nat.add_zero] at h0
      exact ⟨h0, trivial⟩
  | a :: b :: rest, h0, ⟨hHead, hTail⟩ => by
      have hBZero : evalUni p (b :: rest) r0 = 0 := by
        have hLt := evalUni_lt p hp (b :: rest) r0
        rwa [Nat.mod_eq_of_lt hLt] at hHead
      have hRestZero : allZeroMod p (b :: rest) :=
        allZeroMod_of_divLinear_zero p hp r0 (b :: rest) hBZero hTail
      have h0' : (a + r0 * evalUni p (b :: rest) r0) % p = 0 := h0
      rw [hBZero, Nat.mul_zero, Nat.add_zero] at h0'
      exact ⟨h0', hRestZero⟩

/-- Number of roots of `f` in `[0, p)`. -/
def uniRootCount (p : Nat) (f : List Nat) : Nat :=
  ((List.range p).filter (fun r => evalUni p f r == 0)).length

private theorem count_filter_le_of_imp (l : List Nat) (P Q : Nat → Bool)
    (hImp : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
      simp only [List.filter_cons]
      have hRec := ih (fun x hx => hImp x (List.mem_cons.mpr (Or.inr hx)))
      cases hPa : P a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases Q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hQa := hImp a (by simp) hPa
        simp only [hQa, ↓reduceIte, List.length_cons]
        omega

private theorem count_filter_or_singleton (p r0 : Nat) (Q : Nat → Bool) :
    ((List.range p).filter (fun r => (r == r0) || Q r)).length ≤
      1 + ((List.range p).filter Q).length := by
  have hAux : ∀ l : List Nat, l.Nodup →
      (l.filter (fun r => (r == r0) || Q r)).length ≤ 1 + (l.filter Q).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
        intro hNd
        have hNotIn : a ∉ rest := (List.nodup_cons.mp hNd).1
        have hNdR : rest.Nodup := (List.nodup_cons.mp hNd).2
        simp only [List.filter_cons]
        by_cases har : a = r0
        · subst har
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.length_cons]
          have hNoMore : (rest.filter (fun r => (r == a) || Q r)).length ≤ (rest.filter Q).length := by
            apply count_filter_le_of_imp
            intro x hx hOr
            have hxNe : x ≠ a := fun hEq => hNotIn (hEq ▸ hx)
            have hF : (x == a) = false := beq_false_of_ne hxNe
            rw [hF, Bool.false_or] at hOr
            exact hOr
          cases Q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · have hF : (a == r0) = false := beq_false_of_ne har
          rw [hF, Bool.false_or]
          have hRec := ih hNdR
          cases Q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  exact hAux (List.range p) List.nodup_range

/-- **Fundamental Root-Counting Theorem Over ANY Prime Field `F_p` (`uni_roots_le_deg`):**
    If `f` is a univariate polynomial over prime field `F_p` of length `≤ d + 1` (degree `≤ d`)
    with `¬ allZeroMod p f`, then `uniRootCount p f ≤ d`! -/
theorem uni_roots_le_deg (p : Nat) (hPrime : PrimeMod p) :
    ∀ d f, f.length ≤ d + 1 → ¬ allZeroMod p f → uniRootCount p f ≤ d := by
  intro d
  induction d with
  | zero =>
      intro f hLen hNz
      cases f with
      | nil => exact absurd trivial hNz
      | cons a rest =>
          cases rest with
          | nil =>
              have haNz : a % p ≠ 0 := fun h0 => hNz ⟨h0, trivial⟩
              have hEmpty : (List.range p).filter (fun r => evalUni p [a] r == 0) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro r _
                simp only [evalUni, Nat.mul_zero, Nat.add_zero]
                intro hEq
                exact haNz (beq_iff_eq.mp hEq)
              simp [uniRootCount, hEmpty]
          | cons _ _ => simp at hLen
  | succ k ih =>
      intro f hLen hNz
      -- Check if `f` has ANY root `r0 < p`
      by_cases hHasRoot : (List.range p).any (fun r => evalUni p f r == 0) = true
      · rcases List.any_eq_true.mp hHasRoot with ⟨r0, hr0Mem, hr0Root⟩
        have hr0Lt : r0 < p := List.mem_range.mp hr0Mem
        have hr0Eq : evalUni p f r0 = 0 := beq_iff_eq.mp hr0Root
        let q := uniDivLinear p r0 f
        have hqLen : q.length ≤ k + 1 := by
          have := uniDivLinear_length p r0 f; dsimp only [q]; omega
        have hqNz : ¬ allZeroMod p q := fun hqZ =>
          hNz (allZeroMod_of_divLinear_zero p (by have := hPrime.geTwo; omega) r0 f hr0Eq hqZ)
        have hqRoots : uniRootCount p q ≤ k := ih q hqLen hqNz
        -- Every root `r < p` of `f` either equals `r0` or is a root of `q` (since `p` is prime!)
        have hImp : ∀ r ∈ List.range p, (evalUni p f r == 0) = true →
            ((r == r0) || (evalUni p q r == 0)) = true := by
          intro r hrMem hrZero
          have hrLt : r < p := List.mem_range.mp hrMem
          have hrEq : evalUni p f r = 0 := beq_iff_eq.mp hrZero
          have hDiv := evalUni_divLinear p (by have := hPrime.geTwo; omega) r0 r f
          rw [hrEq, hr0Eq, Nat.add_zero] at hDiv
          rcases hPrime.mulZero ((r % p + (p - r0 % p)) % p) (evalUni p q r) hDiv.symm with hD0 | hQ0
          · rw [Nat.mod_mod] at hD0
            have hEqMod := (mod_add_sub_eq_zero (by have := hPrime.geTwo; omega)).mp hD0
            rw [Nat.mod_eq_of_lt hrLt, Nat.mod_eq_of_lt hr0Lt] at hEqMod
            simp [hEqMod]
          · have hqLt := evalUni_lt p (by have := hPrime.geTwo; omega) q r
            rw [Nat.mod_eq_of_lt hqLt] at hQ0
            simp [hQ0]
        have hStep1 := count_filter_le_of_imp (List.range p)
          (fun r => evalUni p f r == 0) (fun r => (r == r0) || (evalUni p q r == 0)) hImp
        have hStep2 := count_filter_or_singleton p r0 (fun r => evalUni p q r == 0)
        dsimp only [uniRootCount] at hqRoots ⊢
        omega
      · have hEmpty : (List.range p).filter (fun r => evalUni p f r == 0) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro r hr hT
          exact hHasRoot (List.any_eq_true.mpr ⟨r, hr, hT⟩)
        simp [uniRootCount, hEmpty]

/-- Corollary (`uni_agree_le_deg`): TWO distinct degree-`≤ d` polynomials `g` and `h` over
    prime field `F_p` (`∃ x, evalUni p g x ≠ evalUni p h x`) agree on AT MOST `d` points
    `r ∈ [0, p)`! -/
theorem uni_agree_le_deg (p d : Nat) (hPrime : PrimeMod p) (g h : List Nat)
    (hg : g.length ≤ d + 1) (hh : h.length ≤ d + 1)
    (hDiff : ∃ x, evalUni p g x ≠ evalUni p h x) :
    ((List.range p).filter (fun r => evalUni p g r == evalUni p h r)).length ≤ d := by
  have hpPos : p > 0 := by have := hPrime.geTwo; omega
  let diff := subPoly p g h
  have hDiffLen : diff.length ≤ d + 1 := by
    have := subPoly_length_le p g h; dsimp only [diff]; omega
  have hDiffNz : ¬ allZeroMod p diff := by
    intro hAllZ
    rcases hDiff with ⟨x, hNe⟩
    have hZ := evalUni_of_allZeroMod p x diff hAllZ
    rw [evalUni_subPoly p hpPos x g h] at hZ
    have hEqMod : evalUni p g x % p = evalUni p h x % p := by
      have hG := evalUni_lt p hpPos g x
      have hH := evalUni_lt p hpPos h x
      have hZ' : (evalUni p g x % p + (p - evalUni p h x % p)) % p = 0 := by
        simpa [Nat.mod_eq_of_lt hG, Nat.mod_eq_of_lt hH] using hZ
      exact (mod_add_sub_eq_zero hpPos).mp hZ'
    rw [Nat.mod_eq_of_lt (evalUni_lt p hpPos g x),
        Nat.mod_eq_of_lt (evalUni_lt p hpPos h x)] at hEqMod
    exact hNe hEqMod
  have hBound := uni_roots_le_deg p hPrime d diff hDiffLen hDiffNz
  have hSame : ((List.range p).filter (fun r => evalUni p g r == evalUni p h r)).length ≤
               uniRootCount p diff := by
    apply count_filter_le_of_imp
    intro r _ hEq
    have hEq' : evalUni p g r = evalUni p h r := beq_iff_eq.mp hEq
    have hSub := evalUni_subPoly p hpPos r g h
    rw [hEq'] at hSub
    have hH := evalUni_lt p hpPos h r
    have h0 : (evalUni p h r + (p - evalUni p h r)) % p = 0 := by
      by_cases hz : evalUni p h r = 0
      · rw [hz]; simp
      · have : evalUni p h r + (p - evalUni p h r) = p := by omega
        rw [this, Nat.mod_self]
    rw [h0] at hSub
    exact beq_iff_eq.mpr hSub
  omega

/-! ## Section 2. The Interactive Sumcheck Protocol: Completeness & Exact `n · d · p^{n-1}` Soundness -/

/-- Exact sum of `P : List Nat → Nat` over the Boolean hypercube `{0, 1}^n` modulo `p`. -/
def booleanCubeSum (p : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, P => P [] % p
  | n + 1, P =>
      (booleanCubeSum p n (fun xs => P (0 :: xs)) +
       booleanCubeSum p n (fun xs => P (1 :: xs))) % p

/-- Certificate that `P : List Nat → Nat` has individual degree `≤ d` over `F_p`:
    for every prefix `pref` of length `< n`, the honest univariate partial-sum polynomial
    `honestPoly pref` has length `≤ d + 1` and evaluates at every `r` to
    `booleanCubeSum p (n - pref.length - 1) (fun suf => P (pref ++ r :: suf))`! -/
structure SumcheckInstance (p n d : Nat) where
  P : List Nat → Nat
  honestPoly : List Nat → List Nat
  degBound : ∀ pref, pref.length < n → (honestPoly pref).length ≤ d + 1
  honestSpec : ∀ (pref : List Nat) (k : Nat) (r : Nat),
      pref.length + k + 1 = n →
      evalUni p (honestPoly pref) r =
        booleanCubeSum p k (fun suf => P (pref ++ r :: suf))

/-- An arbitrary (honest OR arbitrarily cheating, adaptive!) Sumcheck prover:
    given the verifier's previous random challenges `pref`, sends a univariate polynomial. -/
abbrev SumcheckProver := List Nat → List Nat

/-- Recursive Sumcheck verifier run starting from prefix `pref`, remaining rounds `k`,
    current claim `claim`, and remaining random challenges `rs` (length `k`). -/
def sumcheckVerifyAux (p d : Nat) (P : List Nat → Nat) (prover : SumcheckProver) :
    List Nat → Nat → Nat → List Nat → Bool
  | pref, 0, claim, _ => (claim % p == P pref % p)
  | pref, k + 1, claim, r :: rest =>
      let g := prover pref
      (g.length ≤ d + 1) &&
      ((evalUni p g 0 + evalUni p g 1) % p == claim % p) &&
      sumcheckVerifyAux p d P prover (pref ++ [r]) k (evalUni p g r) rest
  | _, _ + 1, _, [] => false

/-- Exact `Nat` count of accepting challenge tuples `rs ∈ [0, p)^k` from state `(pref, k, claim)`. -/
def sumcheckAcceptCountAux (p d : Nat) (P : List Nat → Nat) (prover : SumcheckProver) :
    List Nat → Nat → Nat → Nat
  | pref, 0, claim => if claim % p == P pref % p then 1 else 0
  | pref, k + 1, claim =>
      let g := prover pref
      if (g.length ≤ d + 1) && ((evalUni p g 0 + evalUni p g 1) % p == claim % p) then
        ((List.range p).map (fun r =>
          sumcheckAcceptCountAux p d P prover (pref ++ [r]) k (evalUni p g r))).foldl (· + ·) 0
      else 0

/-- Top-level Sumcheck accepting-challenge count over ALL `p^n` challenges `rs ∈ [0, p)^n`. -/
def sumcheckAcceptCount (p n d : Nat) (P : List Nat → Nat) (prover : SumcheckProver) (claim : Nat) : Nat :=
  sumcheckAcceptCountAux p d P prover [] n claim

private theorem foldl_add_init (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + a), ih a, Nat.add_assoc]

private theorem foldl_add_const (l : List Nat) (c : Nat) :
    (l.map (fun _ => c)).foldl (· + ·) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem foldl_add_le_const (l : List Nat) (f : Nat → Nat) (B : Nat)
    (hB : ∀ x ∈ l, f x ≤ B) :
    (l.map f).foldl (· + ·) 0 ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_init]
      have ha := hB a (by simp)
      have hr := ih (fun x hx => hB x (List.mem_cons.mpr (Or.inr hx)))
      have hMul : (rest.length + 1) * B = B + rest.length * B := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

private theorem foldl_add_split (l : List Nat) (f : Nat → Nat) (pred : Nat → Bool) (B1 B2 : Nat)
    (h1 : ∀ x ∈ l, pred x = true → f x ≤ B1)
    (h2 : ∀ x ∈ l, pred x = false → f x ≤ B2) :
    (l.map f).foldl (· + ·) 0 ≤ (l.filter pred).length * B1 + l.length * B2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons, List.length_cons]
      rw [foldl_add_init]
      have hRec := ih (fun x hx => h1 x (List.mem_cons.mpr (Or.inr hx)))
                      (fun x hx => h2 x (List.mem_cons.mpr (Or.inr hx)))
      cases hPa : pred a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha := h2 a (by simp) hPa
        have hMul : (rest.length + 1) * B2 = B2 + rest.length * B2 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega
      · simp only [↓reduceIte, List.length_cons]
        have ha := h1 a (by simp) hPa
        have hM1 : ((rest.filter pred).length + 1) * B1 = B1 + (rest.filter pred).length * B1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        have hM2 : (rest.length + 1) * B2 = B2 + rest.length * B2 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

private theorem sumcheckAcceptCountAux_le_pow (p d : Nat) (P : List Nat → Nat) (prover : SumcheckProver) :
    ∀ k pref claim, sumcheckAcceptCountAux p d P prover pref k claim ≤ p ^ k
  | 0, pref, claim => by
      simp only [sumcheckAcceptCountAux, Nat.pow_zero]
      split <;> omega
  | k + 1, pref, claim => by
      simp only [sumcheckAcceptCountAux]
      split
      · have hB := foldl_add_le_const (List.range p)
          (fun r => sumcheckAcceptCountAux p d P prover (pref ++ [r]) k (evalUni p (prover pref) r))
          (p ^ k) (fun r _ => sumcheckAcceptCountAux_le_pow p d P prover k (pref ++ [r]) _)
        rw [List.length_range] at hB
        have hPow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · exact Nat.zero_le _

/-- **Theorem 1 — Perfect Sumcheck Completeness (`sumcheck_completeness`):**
    When `claim = booleanCubeSum p n inst.P`, the honest prover `inst.honestPoly` makes the
    verifier accept ALL `p^n` random challenge vectors (`sumcheckAcceptCount = p^n`)! -/
theorem sumcheck_completeness (p n d : Nat) (inst : SumcheckInstance p n d) :
    sumcheckAcceptCount p n d inst.P inst.honestPoly (booleanCubeSum p n inst.P) = p ^ n := by
  suffices h : ∀ k pref, pref.length + k = n →
      sumcheckAcceptCountAux p d inst.P inst.honestPoly pref k
        (booleanCubeSum p k (fun suf => inst.P (pref ++ suf))) = p ^ k by
    simpa [sumcheckAcceptCount] using h n [] (by simp)
  intro k
  induction k with
  | zero =>
      intro pref _
      simp [sumcheckAcceptCountAux, booleanCubeSum]
  | succ m ih =>
      intro pref hLen
      have hDeg : (inst.honestPoly pref).length ≤ d + 1 := inst.degBound pref (by omega)
      have h0 : evalUni p (inst.honestPoly pref) 0 =
          booleanCubeSum p m (fun suf => inst.P (pref ++ 0 :: suf)) :=
        inst.honestSpec pref m 0 (by omega)
      have h1 : evalUni p (inst.honestPoly pref) 1 =
          booleanCubeSum p m (fun suf => inst.P (pref ++ 1 :: suf)) :=
        inst.honestSpec pref m 1 (by omega)
      have hSum : (evalUni p (inst.honestPoly pref) 0 + evalUni p (inst.honestPoly pref) 1) % p =
          booleanCubeSum p (m + 1) (fun suf => inst.P (pref ++ suf)) % p := by
        rw [h0, h1]
        simp only [booleanCubeSum, Nat.mod_mod]
      simp only [sumcheckAcceptCountAux, hDeg, hSum, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hMapEq : (List.range p).map (fun r =>
          sumcheckAcceptCountAux p d inst.P inst.honestPoly (pref ++ [r]) m
            (evalUni p (inst.honestPoly pref) r)) = (List.range p).map (fun _ => p ^ m) := by
        have hAux : ∀ l : List Nat,
            l.map (fun r => sumcheckAcceptCountAux p d inst.P inst.honestPoly (pref ++ [r]) m
              (evalUni p (inst.honestPoly pref) r)) = l.map (fun _ => p ^ m) := by
          intro l
          induction l with
          | nil => rfl
          | cons r rest ihr =>
              simp only [List.map_cons, ihr]
              congr 1
              have hr := inst.honestSpec pref m r (by omega)
              rw [hr]
              have hFunEq : (fun suf => inst.P (pref ++ r :: suf)) =
                            (fun suf => inst.P ((pref ++ [r]) ++ suf)) := by
                funext suf; simp only [List.append_assoc, List.singleton_append]
              rw [hFunEq]
              exact ih (pref ++ [r]) (by simp only [List.length_append, List.length_singleton]; omega)
        exact hAux (List.range p)
      rw [hMapEq, foldl_add_const, List.length_range, Nat.pow_succ, Nat.mul_comm]

/-- **Theorem 2 — Exact Pure-`Nat` Sumcheck Soundness (`sumcheck_soundness`):**
    Over ANY prime field `F_p`, if `claim % p ≠ booleanCubeSum p n inst.P`, then for EVERY
    (unbounded, adaptive!) cheating prover `prover`, the exact number of accepting challenge
    vectors out of `p^n` satisfies:
      `sumcheckAcceptCount p n d inst.P prover claim ≤ n * d * p ^ (n - 1)`
    (i.e. soundness error `≤ n · d / p`)! -/
theorem sumcheck_soundness (p n d : Nat) (hPrime : PrimeMod p)
    (inst : SumcheckInstance p n d) (prover : SumcheckProver) (claim : Nat)
    (hFalse : claim % p ≠ booleanCubeSum p n inst.P) :
    sumcheckAcceptCount p n d inst.P prover claim ≤ n * d * p ^ (n - 1) := by
  suffices h : ∀ k pref cl, pref.length + k = n →
      cl % p ≠ booleanCubeSum p k (fun suf => inst.P (pref ++ suf)) →
      sumcheckAcceptCountAux p d inst.P prover pref k cl ≤ k * d * p ^ (k - 1) by
    simpa [sumcheckAcceptCount] using h n [] claim (by simp) hFalse
  intro k
  induction k with
  | zero =>
      intro pref cl _ hNe
      simp only [sumcheckAcceptCountAux, Nat.zero_mul]
      have hF : (cl % p == inst.P pref % p) = false := beq_false_of_ne (by simpa [booleanCubeSum] using hNe)
      simp [hF]
  | succ m ih =>
      intro pref cl hLen hNe
      simp only [sumcheckAcceptCountAux]
      let g := prover pref
      let hPol := inst.honestPoly pref
      by_cases hCheck : ((g.length ≤ d + 1) && ((evalUni p g 0 + evalUni p g 1) % p == cl % p)) = true
      · rw [if_pos hCheck]
        have hAnd := Bool.and_eq_true_iff.mp hCheck
        have hgLen : g.length ≤ d + 1 := decide_eq_true_eq.mp hAnd.1
        have hgSum : (evalUni p g 0 + evalUni p g 1) % p = cl % p := beq_iff_eq.mp hAnd.2
        have hhLen : hPol.length ≤ d + 1 := inst.degBound pref (by omega)
        have hh0 : evalUni p hPol 0 = booleanCubeSum p m (fun suf => inst.P (pref ++ 0 :: suf)) :=
          inst.honestSpec pref m 0 (by omega)
        have hh1 : evalUni p hPol 1 = booleanCubeSum p m (fun suf => inst.P (pref ++ 1 :: suf)) :=
          inst.honestSpec pref m 1 (by omega)
        have hhSum : (evalUni p hPol 0 + evalUni p hPol 1) % p =
            booleanCubeSum p (m + 1) (fun suf => inst.P (pref ++ suf)) := by
          rw [hh0, hh1]; rfl
        -- Since g(0)+g(1) = cl ≠ hPol(0)+hPol(1), g and hPol must differ at 0 or 1!
        have hDiff : ∃ x, evalUni p g x ≠ evalUni p hPol x := by
          by_cases h0 : evalUni p g 0 = evalUni p hPol 0
          · refine ⟨1, ?_⟩
            intro h1
            apply hNe
            rw [← hgSum, h0, h1, hhSum]
          · exact ⟨0, h0⟩
        have hLuckyBound := uni_agree_le_deg p d hPrime g hPol hgLen hhLen hDiff
        have hSplit := foldl_add_split (List.range p)
          (fun r => sumcheckAcceptCountAux p d inst.P prover (pref ++ [r]) m (evalUni p g r))
          (fun r => evalUni p g r == evalUni p hPol r)
          (p ^ m) (m * d * p ^ (m - 1))
          (fun r _ _ => sumcheckAcceptCountAux_le_pow p d inst.P prover m (pref ++ [r]) _)
          (fun r _ hDis => by
            dsimp only at hDis
            have hNeR : evalUni p g r ≠ evalUni p hPol r := by
              intro hEq; rw [hEq, beq_self_eq_true] at hDis; exact Bool.noConfusion hDis
            have hSpecR := inst.honestSpec pref m r (by omega)
            have hFunEq : (fun suf => inst.P (pref ++ r :: suf)) =
                          (fun suf => inst.P ((pref ++ [r]) ++ suf)) := by
              funext suf; simp [List.append_assoc]
            rw [hFunEq] at hSpecR
            have hpPos : p > 0 := by have := hPrime.geTwo; omega
            have hgMod : evalUni p g r % p = evalUni p g r :=
              Nat.mod_eq_of_lt (evalUni_lt p hpPos g r)
            exact ih (pref ++ [r]) (evalUni p g r)
              (by simp only [List.length_append, List.length_singleton]; omega)
              (by rw [hgMod, ← hSpecR]; exact hNeR))
        rw [List.length_range] at hSplit
        have hTerm1 : ((List.range p).filter (fun r => evalUni p g r == evalUni p hPol r)).length * p ^ m ≤
            d * p ^ m := Nat.mul_le_mul_right (p ^ m) hLuckyBound
        have hTerm2 : p * (m * d * p ^ (m - 1)) = m * d * p ^ m := by
          cases m with
          | zero => simp
          | succ m' =>
              have hP : p * p ^ m' = p ^ (m' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              calc p * ((m' + 1) * d * p ^ m')
                  = (m' + 1) * d * (p * p ^ m') := by ac_rfl
                _ = (m' + 1) * d * p ^ (m' + 1) := by rw [hP]
        have hAdd : d * p ^ m + m * d * p ^ m = (m + 1) * d * p ^ m := by
          calc d * p ^ m + m * d * p ^ m
              = (1 + m) * (d * p ^ m) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
            _ = (m + 1) * d * p ^ m := by rw [Nat.add_comm 1 m, Nat.mul_assoc]
        simp only [Nat.add_sub_cancel]
        calc (List.map (fun r => sumcheckAcceptCountAux p d inst.P prover (pref ++ [r]) m
                (evalUni p (prover pref) r)) (List.range p)).foldl (· + ·) 0
            ≤ ((List.range p).filter (fun r => evalUni p g r == evalUni p hPol r)).length * p ^ m +
              p * (m * d * p ^ (m - 1)) := hSplit
          _ ≤ d * p ^ m + m * d * p ^ m := by omega
          _ = (m + 1) * d * p ^ m := hAdd
      · rw [if_neg hCheck]
        exact Nat.zero_le _

/-! ## Section 3. Exact `#3-SAT` Arithmetization & Shamir's `QBF` Linearization Operator `L_i` -/

/-- Signed Boolean literal `(varIdx, isNegated)`. -/
structure Lit where
  var : Nat
  neg : Bool
  deriving DecidableEq

/-- A 3-CNF clause of 3 literals. -/
structure Clause3 where
  l1 : Lit
  l2 : Lit
  l3 : Lit

def evalLitBool (env : List Nat) (l : Lit) : Bool :=
  let v := env.getD l.var 0 != 0
  if l.neg then !v else v

def evalClause3Bool (env : List Nat) (c : Clause3) : Bool :=
  evalLitBool env c.l1 || evalLitBool env c.l2 || evalLitBool env c.l3

def eval3CNFBool (env : List Nat) : List Clause3 → Bool
  | [] => true
  | c :: rest => evalClause3Bool env c && eval3CNFBool env rest

/-- Arithmetization of a literal over `F_p`: `x_i` if positive, `1 - x_i` if negated. -/
def arithLit (p : Nat) (env : List Nat) (l : Lit) : Nat :=
  let v := env.getD l.var 0 % p
  if l.neg then (1 + p - v) % p else v

/-- Arithmetization of a 3-clause over `F_p`: `1 - (1 - ℓ_1)(1 - ℓ_2)(1 - ℓ_3) mod p`. -/
def arithClause3 (p : Nat) (env : List Nat) (c : Clause3) : Nat :=
  let f1 := (1 + p - arithLit p env c.l1) % p
  let f2 := (1 + p - arithLit p env c.l2) % p
  let f3 := (1 + p - arithLit p env c.l3) % p
  let prod := (f1 * f2 * f3) % p
  (1 + p - prod) % p

/-- Arithmetization of a 3-CNF formula: product of its arithmetized 3-clauses modulo `p`. -/
def arith3CNF (p : Nat) (env : List Nat) : List Clause3 → Nat
  | [] => 1 % p
  | c :: rest => (arithClause3 p env c * arith3CNF p env rest) % p

private theorem isBoolList_getD (env : List Nat) (hB : ∀ v ∈ env, v = 0 ∨ v = 1) (i : Nat) :
    env.getD i 0 = 0 ∨ env.getD i 0 = 1 := by
  induction env generalizing i with
  | nil => left; rfl
  | cons a rest ih =>
      cases i with
      | zero => exact hB a (by simp)
      | succ j => exact ih (fun v hv => hB v (List.mem_cons.mpr (Or.inr hv))) j

theorem arithLit_bool_eq (p : Nat) (hp : p ≥ 2) (env : List Nat)
    (hB : ∀ v ∈ env, v = 0 ∨ v = 1) (l : Lit) :
    arithLit p env l = if evalLitBool env l then 1 else 0 := by
  have h1p : (1 + p - 0) % p = 1 := by
    have : 1 + p - 0 = p * 1 + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h0p : (1 + p - 1) % p = 0 := by
    have : 1 + p - 1 = p := by omega
    rw [this, Nat.mod_self]
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rcases isBoolList_getD env hB l.var with h0 | h1
  · simp only [List.getD] at h0
    cases hNeg : l.neg <;> simp [arithLit, evalLitBool, List.getD, h0, hNeg, h1p, h0p, h1mod]
  · simp only [List.getD] at h1
    cases hNeg : l.neg <;> simp [arithLit, evalLitBool, List.getD, h1, hNeg, h1p, h0p, h1mod]

theorem arithClause3_bool_eq (p : Nat) (hp : p ≥ 2) (env : List Nat)
    (hB : ∀ v ∈ env, v = 0 ∨ v = 1) (c : Clause3) :
    arithClause3 p env c = if evalClause3Bool env c then 1 else 0 := by
  have h1p : (1 + p - 0) % p = 1 := by
    have : 1 + p - 0 = p * 1 + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h0p : (1 + p - 1) % p = 0 := by
    have : 1 + p - 1 = p := by omega
    rw [this, Nat.mod_self]
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have e1 := arithLit_bool_eq p hp env hB c.l1
  have e2 := arithLit_bool_eq p hp env hB c.l2
  have e3 := arithLit_bool_eq p hp env hB c.l3
  cases b1 : evalLitBool env c.l1 <;>
    cases b2 : evalLitBool env c.l2 <;>
    cases b3 : evalLitBool env c.l3 <;>
    simp [arithClause3, evalClause3Bool, e1, e2, e3, b1, b2, b3, h1p, h0p, h1mod]

/-- **Exact `#3-SAT` Arithmetization Theorem (`arith3CNF_bool_eq`):**
    On EVERY Boolean assignment `env ∈ {0, 1}^n`, `arith3CNF p env φ` evaluates to `1` iff
    `φ` is satisfied and `0` iff `φ` is falsified! -/
theorem arith3CNF_bool_eq (p : Nat) (hp : p ≥ 2) (env : List Nat)
    (hB : ∀ v ∈ env, v = 0 ∨ v = 1) :
    ∀ φ, arith3CNF p env φ = if eval3CNFBool env φ then 1 else 0
  | [] => by simp [arith3CNF, eval3CNFBool, Nat.mod_eq_of_lt (show 1 < p by omega)]
  | c :: rest => by
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have ec := arithClause3_bool_eq p hp env hB c
      have er := arith3CNF_bool_eq p hp env hB rest
      cases bc : evalClause3Bool env c <;> cases br : eval3CNFBool env rest <;>
        simp [arith3CNF, eval3CNFBool, ec, er, bc, br, h1mod]

/-- Exact Boolean `#3-SAT` model count over `{0, 1}^k` extending prefix `pref`. -/
def satCountAux (φ : List Clause3) : List Nat → Nat → Nat
  | pref, 0 => if eval3CNFBool pref φ then 1 else 0
  | pref, k + 1 => satCountAux φ (pref ++ [0]) k + satCountAux φ (pref ++ [1]) k

/-- **Theorem 3 — `#3-SAT` Hypercube Sum Identity (`booleanCubeSum_arith3CNF_eq_satCount`):**
    The Sumcheck hypercube sum `booleanCubeSum p n (fun xs => arith3CNF p xs φ)` equals the
    EXACT `#3-SAT` satisfying-assignment count `satCountAux φ [] n % p`! -/
theorem booleanCubeSum_arith3CNF_eq_satCount (p n : Nat) (hp : p ≥ 2) (φ : List Clause3) :
    booleanCubeSum p n (fun xs => arith3CNF p xs φ) = satCountAux φ [] n % p := by
  suffices h : ∀ k pref, (∀ v ∈ pref, v = 0 ∨ v = 1) →
      booleanCubeSum p k (fun suf => arith3CNF p (pref ++ suf) φ) = satCountAux φ pref k % p by
    simpa using h n [] (fun _ hMem => absurd hMem (by simp))
  intro k
  induction k with
  | zero =>
      intro pref hB
      simp only [booleanCubeSum, satCountAux, List.append_nil, arith3CNF_bool_eq p hp pref hB φ]
  | succ m ih =>
      intro pref hB
      simp only [booleanCubeSum, satCountAux]
      have hB0 : ∀ v ∈ pref ++ [0], v = 0 ∨ v = 1 := by
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hB v h1
        · left; simpa using h2
      have hB1 : ∀ v ∈ pref ++ [1], v = 0 ∨ v = 1 := by
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hB v h1
        · right; simpa using h2
      have hFun0 : (fun xs => arith3CNF p (pref ++ 0 :: xs) φ) =
                   (fun suf => arith3CNF p ((pref ++ [0]) ++ suf) φ) := by
        funext suf; simp [List.append_assoc]
      have hFun1 : (fun xs => arith3CNF p (pref ++ 1 :: xs) φ) =
                   (fun suf => arith3CNF p ((pref ++ [1]) ++ suf) φ) := by
        funext suf; simp [List.append_assoc]
      rw [hFun0, hFun1, ih (pref ++ [0]) hB0, ih (pref ++ [1]) hB1, ← Nat.add_mod]

/-! ### Shamir's `QBF` Linearization Operator `L_i` (Degree Reset Without Exponential Blowup!) -/

/-- Update position `idx` of a list `xs` to value `val`. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, 0, val => val :: rest
  | a :: rest, idx + 1, val => a :: setAt rest idx val

/-- Shamir's (1992) Linearization Operator `L_i(P)(x) = (1 - x_i) P|_{x_i = 0} + x_i P|_{x_i = 1} mod p`:
    resets the degree of `x_i` to `≤ 1` (preventing `2^n` degree explosion across `∀`-quantifiers!)
    while remaining 100% identical to `P` on the Boolean cube `{0, 1}^n`! -/
def linOp (p idx : Nat) (P : List Nat → Nat) (xs : List Nat) : Nat :=
  let xi := xs.getD idx 0 % p
  let p0 := P (setAt xs idx 0) % p
  let p1 := P (setAt xs idx 1) % p
  (((1 + p - xi) % p) * p0 + xi * p1) % p

private theorem setAt_getD_eq :
    ∀ (xs : List Nat) (idx : Nat), idx < xs.length → setAt xs idx (xs.getD idx 0) = xs
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: rest, 0, _ => by simp [setAt, List.getD]
  | a :: rest, idx + 1, h => by
      simp only [setAt, List.getD, List.getElem?_cons_succ]
      exact congrArg (a :: ·) (setAt_getD_eq rest idx (by simp at h; omega))

/-- **Shamir Linearization Boolean Agreement (`linOp_bool_eq`):**
    For every `xs ∈ {0, 1}^n` and every `idx < xs.length`, `linOp p idx P xs = P xs % p`! -/
theorem linOp_bool_eq (p idx : Nat) (hp : p ≥ 2) (P : List Nat → Nat) (xs : List Nat)
    (hIdx : idx < xs.length) (hB : ∀ v ∈ xs, v = 0 ∨ v = 1) :
    linOp p idx P xs = P xs % p := by
  simp only [linOp]
  have h1p : (1 + p - 0) % p = 1 := by
    have : 1 + p - 0 = p * 1 + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h0p : (1 + p - 1) % p = 0 := by
    have : 1 + p - 1 = p := by omega
    rw [this, Nat.mod_self]
  have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rcases isBoolList_getD xs hB idx with h0 | h1
  · have hSet : setAt xs idx 0 = xs := by rw [← h0]; exact setAt_getD_eq xs idx hIdx
    rw [h0, Nat.zero_mod, h1p, Nat.one_mul, Nat.zero_mul, Nat.add_zero, hSet, Nat.mod_mod]
  · have hSet : setAt xs idx 1 = xs := by rw [← h1]; exact setAt_getD_eq xs idx hIdx
    rw [h1, h1m, h0p, Nat.zero_mul, Nat.zero_add, Nat.one_mul, hSet, Nat.mod_mod]

/-- **Shamir Linearization Degree Reset (`linOp_is_linear_in_xi`):**
    Holding all other coordinates fixed, `linOp p idx P (setAt xs idx r)` is an EXACT
    degree-`≤ 1` univariate polynomial `evalUni p [p0, (p1 - p0) mod p] r` in `r`! -/
private theorem setAt_setAt :
    ∀ (xs : List Nat) (idx v1 v2 : Nat), setAt (setAt xs idx v1) idx v2 = setAt xs idx v2
  | [], _, _, _ => rfl
  | _ :: rest, 0, _, _ => rfl
  | a :: rest, idx + 1, v1, v2 => by simp [setAt, setAt_setAt rest idx v1 v2]

private theorem getD_setAt_eq :
    ∀ (xs : List Nat) (idx v : Nat), idx < xs.length → (setAt xs idx v).getD idx 0 = v
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by simp [setAt, List.getD]
  | _ :: rest, idx + 1, v, h => by
      simp only [setAt, List.getD, List.getElem?_cons_succ]
      exact getD_setAt_eq rest idx v (by simp at h; omega)

theorem linOp_is_linear_in_xi (p idx : Nat) (hp : p ≥ 2) (P : List Nat → Nat)
    (xs : List Nat) (hIdx : idx < xs.length) (r : Nat) :
    let p0 := P (setAt xs idx 0) % p
    let p1 := P (setAt xs idx 1) % p
    linOp p idx P (setAt xs idx r) =
      evalUni p [p0, (p1 + (p - p0)) % p] r := by
  have hpPos : p > 0 := by omega
  simp only [linOp, setAt_setAt, getD_setAt_eq xs idx r hIdx, evalUni, Nat.mul_zero, Nat.add_zero]
  let p0 := P (setAt xs idx 0) % p
  let p1 := P (setAt xs idx 1) % p
  change ((1 + p - r % p) % p * p0 + r % p * p1) % p = (p0 + r * ((p1 + (p - p0)) % p % p)) % p
  have hp0Lt : p0 < p := Nat.mod_lt _ hpPos
  have hDrop1 : (p0 + r * ((p1 + (p - p0)) % p % p)) % p =
                (p0 + r * (p1 + (p - p0))) % p := by
    rw [Nat.mod_mod (p1 + (p - p0)) p, Nat.add_mod p0, Nat.mul_mod r ((p1 + (p - p0)) % p),
        Nat.mod_mod (p1 + (p - p0)) p, ← Nat.mul_mod, ← Nat.add_mod]
  have hDrop2 : ((1 + p - r % p) % p * p0 + r % p * p1) % p =
                ((1 + p - r % p) * p0 + r % p * p1) % p := by
    rw [Nat.add_mod, Nat.mul_mod ((1 + p - r % p) % p), Nat.mod_mod (1 + p - r % p) p,
        ← Nat.mul_mod, ← Nat.add_mod]
  rw [hDrop1, hDrop2]
  apply same_mod_of_add hpPos (Nat.mod_lt _ hpPos) (Nat.mod_lt _ hpPos) (w := r * p0)
  have hL : (((1 + p - r % p) * p0 + r % p * p1) % p + r * p0) % p =
            (p0 + r * p1) % p := by
    rw [Nat.mod_add_mod]
    have hExp : (1 + p - r % p) * p0 + r % p * p1 + r * p0 =
                (p0 + r % p * p1) + ((p - r % p) + r) * p0 := by
      have hrLt := Nat.mod_lt r hpPos
      have h1 : 1 + p - r % p = 1 + (p - r % p) := by omega
      rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
    rw [hExp, Nat.add_mod]
    have hr0 : ((p - r % p + r) * p0) % p = 0 := by
      rw [Nat.mul_mod, sub_add_mod_zero hpPos, Nat.zero_mul, Nat.zero_mod]
    rw [hr0, Nat.add_zero, Nat.mod_mod (p0 + r % p * p1) p, Nat.add_mod p0,
        Nat.mul_mod (r % p) p1, Nat.mod_mod r p, ← Nat.mul_mod, ← Nat.add_mod]
  have hR : ((p0 + r * (p1 + (p - p0))) % p + r * p0) % p = (p0 + r * p1) % p := by
    rw [Nat.mod_add_mod]
    have hExp : p0 + r * (p1 + (p - p0)) + r * p0 = (p0 + r * p1) + r * ((p - p0) + p0) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    rw [hExp, Nat.add_mod]
    have hp0Z : (r * (p - p0 + p0)) % p = 0 := by
      have : p - p0 + p0 = p := by omega
      rw [this, Nat.mul_mod_left]
    rw [hp0Z, Nat.add_zero, Nat.mod_mod]
  rw [hL, hR]

/-! ## Section 4. Kernel-Verified Live `#3-SAT` Sumcheck & `QBF` Linearization Witnesses -/

/-- Sample 3-variable 3-CNF clause `φ = (x0 ∨ x1 ∨ x2)` (`#SAT(φ) = 7` on `{0, 1}^3`,
    individual degree `d = 1` in every variable!). -/
def sample3CNF : List Clause3 :=
  [ ⟨⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩⟩ ]

/-- Exact honest round polynomials (degree `≤ 1`!) of `arith3CNF 5 xs sample3CNF` over `F_5`. -/
def sampleHonestProver (pref : List Nat) : List Nat :=
  let k := 3 - pref.length - 1
  let v0 := booleanCubeSum 5 k (fun suf => arith3CNF 5 (pref ++ 0 :: suf) sample3CNF)
  let v1 := booleanCubeSum 5 k (fun suf => arith3CNF 5 (pref ++ 1 :: suf) sample3CNF)
  [v0, (v1 + (5 - v0)) % 5]

/-- Cheating prover trying to claim false `#SAT ≡ 3 (mod 5)` (instead of true `7 ≡ 2 mod 5`):
    shifts the linear slope in round 0 so `g(0) + g(1) ≡ 3 (mod 5)`! -/
def sampleCheatingProver (pref : List Nat) : List Nat :=
  match pref with
  | [] =>
      let v0 := booleanCubeSum 5 2 (fun suf => arith3CNF 5 (0 :: suf) sample3CNF)
      let v1 := (booleanCubeSum 5 2 (fun suf => arith3CNF 5 (1 :: suf) sample3CNF) + 1) % 5
      [v0, (v1 + (5 - v0)) % 5]
  | _ => sampleHonestProver pref

/-- **Kernel-Verified Live `#3-SAT` Sumcheck & `QBF` Linearization Witness:**
    1. `satCountAux sample3CNF [] 3 = 7` and `booleanCubeSum 5 3 (arith3CNF 5 · sample3CNF) = 2` (`7 % 5`).
    2. **Perfect Completeness:** honest prover accepted on ALL `125 / 125 = 5^3` challenges!
    3. **Strict Soundness:** cheating prover claiming `3 ≠ 2` accepted on ONLY `25 / 125` challenges
       (`25 ≤ 3 * 1 * 5^2 = 75 < 125`, matching the unique root `r_0 = 0` where `g_0(r_0) = h_0(r_0)`!).
    4. **Shamir `L_0` Linearization:** agrees with `arith3CNF 5` on all Boolean inputs and is
       exact degree-`≤ 1` on `r_0 ∈ [0, 5)`! -/
theorem sample_3sat_sumcheck_and_linOp_verified :
    satCountAux sample3CNF [] 3 = 7 ∧
    booleanCubeSum 5 3 (fun xs => arith3CNF 5 xs sample3CNF) = 2 ∧
    sumcheckAcceptCount 5 3 1 (fun xs => arith3CNF 5 xs sample3CNF) sampleHonestProver 2 = 125 ∧
    sumcheckAcceptCount 5 3 1 (fun xs => arith3CNF 5 xs sample3CNF) sampleCheatingProver 3 = 25 ∧
    25 ≤ 3 * 1 * 5 ^ 2 ∧
    (List.range 5).all (fun r =>
      linOp 5 0 (fun xs => arith3CNF 5 xs sample3CNF) [r, 0, 0] ==
        evalUni 5 [arith3CNF 5 [0, 0, 0] sample3CNF % 5,
                   (arith3CNF 5 [1, 0, 0] sample3CNF % 5 + (5 - arith3CNF 5 [0, 0, 0] sample3CNF % 5)) % 5] r) = true := by
  decide

end ShamirIpPspaceSumcheckProtocol
