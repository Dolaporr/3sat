import Std

namespace RefinedTwoCapAlternationDriver

/-!
# Refined Two-Cap Alternating Driver (Closing Open Strengthening #1)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the two-cap (`P_s`, `P_b = L^2 * P_s`)
alternating driver and two-default cutoff theorem closing Open Strengthening #1 of
`alternation-dichotomy-for-dimacs-sat.md`:

1. **Resource-annotated finite game trees (`AnnotGame`)** carrying `(steps, pubBits, blocks)` at
   every internal decision node, with the explicit two-cap stop predicate
   `twoCapStop Ps Pb k := steps > Ps || pubBits > Pb || blocks > k`.
2. **Exact two-default monotonicity and soundness (`two_cap_cutoff_bounds`,
   `two_cap_agreement_decides`, `within_caps_exact`)**:
   - Trial `d = false` is a sound lower bound on `exactVerdict`; trial `d = true` is a sound
     upper bound; whenever both trials agree, they return `exactVerdict`.
   - Whenever every internal node satisfies `steps ≤ Ps ∧ pubBits ≤ Pb ∧ blocks ≤ k`,
     `twoCapStop` never fires, so both trials equal `exactVerdict`.
3. **Refined materialized-input cost balance and elimination of the `k ≥ 2` log-exponent loss
   (`level1_materialized_balance`, `word_choice_bits_absorbed`)**:
   - With `Pb = L^2 * Ps`, the (C2) materialized-input size `Ps * L^3 + Pb * L = 2 * Ps * L^3`.
   - When `b ≤ s * (W * L)` and `W ≤ L`, `s ≤ Ps` implies `b ≤ L^2 * Ps = Pb`, removing the
     artifactual `+1` log-exponent penalty for `k ≥ 2` in Corollary 3 across both linear and
     polynomial dials.
-/

section TwoCapGameTree

inductive Player where
  | existential
  | universal

/-- A finite alternating game tree where every internal node records the exact prefix
    resources `(steps, pubBits, blocks)` accumulated upon reaching that node. -/
inductive AnnotGame where
  | terminal (answer : Bool)
  | move (player : Player) (steps pubBits blocks : Nat) (arity : Nat) (child : Fin arity → AnnotGame)

def combine {n : Nat} (q : Player) (f : Fin n → Bool) : Bool :=
  match q with
  | .existential => (List.finRange n).any f
  | .universal => (List.finRange n).all f

private theorem combine_mono {n : Nat} (q : Player) {f g : Fin n → Bool}
    (h : ∀ i, f i = true → g i = true) :
    combine q f = true → combine q g = true := by
  cases q with
  | existential =>
    simp only [combine, List.any_eq_true]
    rintro ⟨i, hi, hf⟩
    exact ⟨i, hi, h i hf⟩
  | universal =>
    simp only [combine, List.all_eq_true]
    intro hf i hi
    exact h i (hf i hi)

private theorem combine_congr {n : Nat} (q : Player) {f g : Fin n → Bool}
    (h : ∀ i, f i = g i) :
    combine q f = combine q g := by
  have hfun : f = g := funext h
  rw [hfun]

def exactVerdict : AnnotGame → Bool
  | .terminal b => b
  | .move q _ _ _ _ child => combine q fun i => exactVerdict (child i)

def twoCapStop (Ps Pb k steps pubBits blocks : Nat) : Bool :=
  decide (Ps < steps) || decide (Pb < pubBits) || decide (k < blocks)

def truncEval (Ps Pb k : Nat) (d : Bool) : AnnotGame → Bool
  | .terminal b => b
  | .move q steps pubBits blocks _ child =>
    if twoCapStop Ps Pb k steps pubBits blocks then d
    else combine q fun i => truncEval Ps Pb k d (child i)

/-- Every internal node of `g` respects the two caps `(Ps, Pb)` and block cap `k`. -/
def withinCaps (Ps Pb k : Nat) : AnnotGame → Prop
  | .terminal _ => True
  | .move _ steps pubBits blocks _ child =>
    steps ≤ Ps ∧ pubBits ≤ Pb ∧ blocks ≤ k ∧ ∀ i, withinCaps Ps Pb k (child i)

/-- **Two-default monotonicity bounds** for the explicit two-cap driver:
    `truncEval false` is a lower bound and `truncEval true` is an upper bound on `exactVerdict`. -/
theorem two_cap_cutoff_bounds (Ps Pb k : Nat) (g : AnnotGame) :
    (truncEval Ps Pb k false g = true → exactVerdict g = true) ∧
    (exactVerdict g = true → truncEval Ps Pb k true g = true) := by
  induction g with
  | terminal b => simp [truncEval, exactVerdict]
  | move q steps pubBits blocks n child ih =>
    by_cases hstop : twoCapStop Ps Pb k steps pubBits blocks = true
    · simp [truncEval, hstop]
    · simp only [truncEval, exactVerdict, hstop, Bool.false_eq_true, ↓reduceIte]
      exact ⟨combine_mono q (fun i => (ih i).1), combine_mono q (fun i => (ih i).2)⟩

/-- **Two-default agreement soundness**: whenever the `d = false` and `d = true` trials agree,
    their common answer equals the untruncated game verdict. -/
theorem two_cap_agreement_decides (Ps Pb k : Nat) (g : AnnotGame)
    (hagree : truncEval Ps Pb k false g = truncEval Ps Pb k true g) :
    truncEval Ps Pb k false g = exactVerdict g := by
  obtain ⟨hlo, hhi⟩ := two_cap_cutoff_bounds Ps Pb k g
  rw [← hagree] at hhi
  cases h1 : truncEval Ps Pb k false g <;> cases h2 : exactVerdict g <;> simp_all

/-- **No-truncation exactness**: if every internal node respects `(Ps, Pb, k)`, then
    `twoCapStop` never fires and BOTH trials equal `exactVerdict g`. -/
theorem within_caps_exact (Ps Pb k : Nat) (d : Bool) (g : AnnotGame)
    (hwin : withinCaps Ps Pb k g) :
    truncEval Ps Pb k d g = exactVerdict g := by
  induction g with
  | terminal b => rfl
  | move q steps pubBits blocks n child ih =>
    rcases hwin with ⟨hs, hb, hk, hch⟩
    have hns : twoCapStop Ps Pb k steps pubBits blocks = false := by
      unfold twoCapStop
      have h1 : ¬ (Ps < steps) := by omega
      have h2 : ¬ (Pb < pubBits) := by omega
      have h3 : ¬ (k < blocks) := by omega
      simp [h1, h2, h3]
    simp only [truncEval, exactVerdict, hns, Bool.false_eq_true, ↓reduceIte]
    exact combine_congr q (fun i => ih i (hch i))

/-- Combined driver verdict: returns the common answer when both defaults agree, else `false`. -/
def driverVerdict (Ps Pb k : Nat) (g : AnnotGame) : Bool :=
  let lo := truncEval Ps Pb k false g
  let hi := truncEval Ps Pb k true g
  if lo == hi then lo else false

theorem driver_exact_within_caps (Ps Pb k : Nat) (g : AnnotGame)
    (hwin : withinCaps Ps Pb k g) :
    driverVerdict Ps Pb k g = exactVerdict g := by
  unfold driverVerdict
  rw [within_caps_exact Ps Pb k false g hwin, within_caps_exact Ps Pb k true g hwin]
  simp

end TwoCapGameTree

section RefinedCostAccounting

/-- **Level-1 (C2) materialized-input balance**:
    With `Pb = L^2 * Ps`, the public-input term `Pb * L` equals the step term `Ps * L^3`,
    so `Ps * L^3 + Pb * L = 2 * (Ps * L^3)` with zero extra factor of `L`. -/
theorem level1_materialized_balance (Ps L : Nat) :
    Ps * L ^ 3 + (L ^ 2 * Ps) * L = 2 * (Ps * L ^ 3) := by
  have h1 : (L ^ 2 * Ps) * L = Ps * L ^ 3 := by
    have hpow : L ^ 3 = L ^ 2 * L := Nat.pow_succ L 2
    rw [hpow]
    ac_rfl
  omega

/-- **Absorption of `b ≤ s * (W * L)` into `Pb = L^2 * Ps`**:
    Whenever `W ≤ L` (true for all large `n`) and `s ≤ Ps`, the maximum possible choice-bit
    count `s * (W * L)` fits inside `Pb = L^2 * Ps`, eliminating the `+1` log-exponent penalty
    for `k ≥ 2` in Corollary 3 across both linear and polynomial dials. -/
theorem word_choice_bits_absorbed (s Ps W L : Nat)
    (hWL : W ≤ L) (hs : s ≤ Ps) :
    s * (W * L) ≤ L ^ 2 * Ps := by
  have h1 : W * L ≤ L ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul_right L hWL
  have h2 : s * (W * L) ≤ Ps * L ^ 2 := Nat.mul_le_mul hs h1
  rw [Nat.mul_comm Ps (L ^ 2)] at h2
  exact h2

/-- **Combined refined budget condition** (integer form for `c ≥ 1`):
    If `s ≤ Ps` and `n + b ≤ L^2 * Ps`, then for any `C_s, C_b` with
    `Ps^(c^k) * L^(A*G) ≤ B`, we have both `s^(c^k) * L^(A*G) ≤ B` and
    `(n + b)^(c^k) * L^(A*G - 2*c^k) ≤ B` (when `2 * c^k ≤ A * G`). -/
theorem refined_budget_implies_caps (s nb Ps L ck AG B : Nat)
    (h2ck : 2 * ck ≤ AG)
    (hB : Ps ^ ck * L ^ AG ≤ B)
    (hs : s ≤ Ps)
    (hnb : nb ≤ L ^ 2 * Ps) :
    s ^ ck * L ^ AG ≤ B ∧ nb ^ ck * L ^ (AG - 2 * ck) ≤ B := by
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs ck)) hB
  · have hpow : nb ^ ck ≤ (L ^ 2 * Ps) ^ ck := Nat.pow_le_pow_left hnb ck
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hmul := Nat.mul_le_mul_right (L ^ (AG - 2 * ck)) hpow
    have hcombine : L ^ (2 * ck) * Ps ^ ck * L ^ (AG - 2 * ck) = Ps ^ ck * L ^ AG := by
      calc L ^ (2 * ck) * Ps ^ ck * L ^ (AG - 2 * ck)
          = Ps ^ ck * (L ^ (2 * ck) * L ^ (AG - 2 * ck)) := by ac_rfl
        _ = Ps ^ ck * L ^ (2 * ck + (AG - 2 * ck)) := by rw [← Nat.pow_add]
        _ = Ps ^ ck * L ^ AG := by rw [Nat.add_sub_of_le h2ck]
    omega

end RefinedCostAccounting

end RefinedTwoCapAlternationDriver
