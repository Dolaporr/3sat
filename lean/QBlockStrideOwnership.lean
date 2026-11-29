import Std

namespace QBlockStrideOwnership

/-!
# Exact q-Block Ownership Bound for Read-Only Length-Dependent Strides

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the number-theoretic core that
closes both `q = 1` and `q = 2^s` length-dependent strides `y ← y + z (mod Q)` in read-only
one-site loops at near-top lengths `n = Q - m` (`w = 16j`, `j` a power of two):

1. **Minimal-power-of-two reduction (`reduce_q_stride`)**:
   If `2^s * z = k * Q + δ` with `2 ∣ Q`, there exist `s' ≤ s`, `k'`, `δ'` such that
   `2^s' * z = k' * Q + δ'`, `|δ'| ≤ |δ|`, and `s' = 0 ∨ k' % 2 ≠ 0`.
2. **No-intermediate-input-hit theorem (`no_intermediate_hit`)**:
   When `2^s' * z = k' * Q + δ'` (`s' = 0 ∨ k' % 2 ≠ 0`) and `2^s' * L + 2^s' * |δ'| < Q`
   (actually `2^s' * (L + |δ'|) < Q`), for EVERY input address `0 ≤ x < L` and EVERY
   intermediate step `1 ≤ r < 2^s'`, `(x + r * z) % Q ≥ L` (lands strictly in public
   zero memory `[L, Q)`).
3. **Interior return theorem (`alice_interior_returns`, `bob_interior_returns`)**:
   For every interior Alice address `x ∈ [0, L_A)` with `0 ≤ x + δ' < L_A`, the next
   `2^s' - 1` steps stay in public zero memory `[L, Q)` and step `2^s'` lands at
   `x + δ' ∈ [0, L_A)` (still Alice). Symmetrically for Bob on `[L_A, L)`.
   Hence at most `|δ'|` points of `I_A` and at most `|δ'|` points of `I_B` can trigger an
   owner handoff in any duplicate-free lap of `y ↦ y + z (mod Q)` (`≤ 2 |δ'|` handoffs/lap).
-/

section Reduction

/-- If `2^s * z = k * Q + δ` with `2 ∣ Q`, repeatedly divide out common factors of 2 from
    `2^s`, `k`, and `δ` until either `s' = 0` or `k'` is odd. -/
theorem reduce_q_stride :
    ∀ (s : Nat) (Q z k δ : Int),
      2 ∣ Q →
      (2 ^ s : Int) * z = k * Q + δ →
      ∃ (s' : Nat) (k' δ' : Int),
        s' ≤ s ∧
        (2 ^ s' : Int) * z = k' * Q + δ' ∧
        δ'.natAbs ≤ δ.natAbs ∧
        (s' = 0 ∨ k' % 2 ≠ 0) := by
  intro s
  induction s with
  | zero =>
    intro Q z k δ _ heq
    exact ⟨0, k, δ, Nat.le_refl 0, heq, Nat.le_refl _, Or.inl rfl⟩
  | succ m ih =>
    intro Q z k δ hQ2 heq
    by_cases hkodd : k % 2 ≠ 0
    · exact ⟨m + 1, k, δ, Nat.le_refl _, heq, Nat.le_refl _, Or.inr hkodd⟩
    · have hkeven : k % 2 = 0 := by omega
      have hpow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
        rw [Int.pow_succ, Int.mul_comm]
      -- Since 2 ∣ 2^(m+1)*z and 2 ∣ k*Q, we have 2 ∣ δ, so divide the identity by 2!
      have hd_even : δ % 2 = 0 := by
        obtain ⟨q2, hq2⟩ := hQ2
        rw [hpow, hq2] at heq
        have hl : 2 * (2 ^ m : Int) * z = 2 * ((2 ^ m : Int) * z) := Int.mul_assoc 2 _ z
        have hr : k * (2 * q2) = 2 * (k * q2) := by
          calc k * (2 * q2) = (k * 2) * q2 := (Int.mul_assoc k 2 q2).symm
            _ = (2 * k) * q2 := by rw [Int.mul_comm k 2]
            _ = 2 * (k * q2) := Int.mul_assoc 2 k q2
        omega
      let k1 : Int := k / 2
      let δ1 : Int := δ / 2
      have hk_eq : k = 2 * k1 := by omega
      have hδ_eq : δ = 2 * δ1 := by omega
      have heq1 : (2 ^ m : Int) * z = k1 * Q + δ1 := by
        rw [hpow, hk_eq, hδ_eq] at heq
        have h1 : 2 * ((2 ^ m : Int) * z) = 2 * (k1 * Q + δ1) := by
          have hl : 2 * (2 ^ m : Int) * z = 2 * ((2 ^ m : Int) * z) := Int.mul_assoc 2 _ z
          have hr : 2 * k1 * Q + 2 * δ1 = 2 * (k1 * Q + δ1) := by
            rw [Int.mul_add, Int.mul_assoc]
          omega
        omega
      obtain ⟨s', k', δ', hs', heq', habs', hcond⟩ := ih Q z k1 δ1 hQ2 heq1
      have hδ1_le : δ1.natAbs ≤ δ.natAbs := by omega
      exact ⟨s', k', δ', Nat.le_trans hs' (Nat.le_succ m), heq', Nat.le_trans habs' hδ1_le, hcond⟩

end Reduction

section IntermediateAndReturn

/-- If `2^s` divides `r * k` with `k` odd, then `2^s` divides `r`. -/
theorem pow2_dvd_of_mul_odd :
    ∀ (s : Nat) (r k : Int),
      k % 2 ≠ 0 →
      (2 ^ s : Int) ∣ r * k →
      (2 ^ s : Int) ∣ r := by
  intro s
  induction s with
  | zero =>
    intro r k _ _
    simp
  | succ m ih =>
    intro r k hkodd hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hpow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow] at ht
    have h2rk : (r * k) % 2 = 0 := by
      have : r * k = 2 * ((2 ^ m : Int) * t) := by
        rw [ht, Int.mul_assoc]
      omega
    have hr_even : r % 2 = 0 := by
      have hm : (r * k) % 2 = ((r % 2) * (k % 2)) % 2 := Int.mul_emod r k 2
      have hk1 : k % 2 = 1 := by omega
      rw [hk1] at hm
      omega
    let r1 : Int := r / 2
    have hr_eq : r = 2 * r1 := by omega
    have hdvd1 : (2 ^ m : Int) ∣ r1 * k := by
      refine ⟨t, ?_⟩
      rw [hr_eq] at ht
      have h1 : 2 * (r1 * k) = 2 * ((2 ^ m : Int) * t) := by
        have hl : 2 * r1 * k = 2 * (r1 * k) := Int.mul_assoc 2 r1 k
        have hr : 2 * (2 ^ m : Int) * t = 2 * ((2 ^ m : Int) * t) := Int.mul_assoc 2 _ t
        omega
      omega
    obtain ⟨u, hu⟩ := ih r1 k hkodd hdvd1
    refine ⟨u, ?_⟩
    rw [hr_eq, hu, hpow, Int.mul_assoc]

/-- **No-intermediate-input-hit theorem**:
    Suppose `Q > 0`, `2^s * z = k * Q + δ` with `s = 0 ∨ k % 2 ≠ 0`, and
    `2^s * (L + |δ|) < Q`. Then for EVERY `0 ≤ x < L` and EVERY `1 ≤ r < 2^s`,
    `(x + r * z) % Q ≥ L` (lies strictly outside the input interval `[0, L)`). -/
theorem no_intermediate_hit (s : Nat) (Q L z k δ x r : Int)
    (hQ : 0 < Q)
    (hstride : (2 ^ s : Int) * z = k * Q + δ)
    (hmin : s = 0 ∨ k % 2 ≠ 0)
    (hsmall : (2 ^ s : Int) * (L + (δ.natAbs : Int)) < Q)
    (hx0 : 0 ≤ x) (hxL : x < L)
    (hr1 : 1 ≤ r) (hrq : r < (2 ^ s : Int)) :
    L ≤ (x + r * z) % Q := by
  by_cases hres : L ≤ (x + r * z) % Q
  · exact hres
  · exfalso
    have hs_pos : s ≠ 0 := by
      intro hs0; subst hs0; simp at hrq; omega
    have hkodd : k % 2 ≠ 0 := by
      rcases hmin with h0 | hk
      · exact absurd h0 hs_pos
      · exact hk
    let y : Int := (x + r * z) % Q
    let m : Int := (x + r * z) / Q
    have hy0 : 0 ≤ y := Int.emod_nonneg (x + r * z) (by omega)
    have hyL : y < L := by omega
    have hdiv : x + r * z = m * Q + y := by
      have h := Int.ediv_add_emod (x + r * z) Q
      have hm : Q * m = m * Q := Int.mul_comm Q m
      change Q * m + y = x + r * z at h
      omega
    let q : Int := (2 ^ s : Int)
    have hq_pos : 0 < q := by omega
    have hmul : (r * k - q * m) * Q = q * (y - x) - r * δ := by
      have h1 : q * (r * z) = q * (m * Q + y - x) := by
        have : r * z = m * Q + y - x := by omega
        rw [this]
      have h2 : q * (r * z) = r * (q * z) := by
        calc q * (r * z) = (q * r) * z := (Int.mul_assoc q r z).symm
          _ = (r * q) * z := by rw [Int.mul_comm q r]
          _ = r * (q * z) := Int.mul_assoc r q z
      rw [h2, hstride] at h1
      have hl : r * (k * Q + δ) = r * k * Q + r * δ := by
        rw [Int.mul_add, Int.mul_assoc]
      have hr : q * (m * Q + y - x) = q * m * Q + q * (y - x) := by
        have : m * Q + y - x = m * Q + (y - x) := by omega
        rw [this, Int.mul_add, Int.mul_assoc]
      have hsub : (r * k - q * m) * Q = r * k * Q - q * m * Q := Int.sub_mul (r * k) (q * m) Q
      omega
    -- Bound `|q * (y - x) - r * δ| < q * L + q * |δ| < Q`!
    have hdiff_bound : -(q * L) < q * (y - x) ∧ q * (y - x) < q * L := by
      have hyx1 : -L < y - x := by omega
      have hyx2 : y - x < L := by omega
      constructor
      · have := Int.mul_lt_mul_of_pos_left hyx1 hq_pos
        rw [Int.mul_neg] at this; exact this
      · exact Int.mul_lt_mul_of_pos_left hyx2 hq_pos
    have hrδ_bound : -(q * (δ.natAbs : Int)) ≤ r * δ ∧ r * δ ≤ q * (δ.natAbs : Int) := by
      have hda : -(δ.natAbs : Int) ≤ δ ∧ δ ≤ (δ.natAbs : Int) := by omega
      have hr0 : 0 ≤ r := by omega
      have h1 : r * (-(δ.natAbs : Int)) ≤ r * δ := Int.mul_le_mul_of_nonneg_left hda.1 hr0
      have h2 : r * δ ≤ r * (δ.natAbs : Int) := Int.mul_le_mul_of_nonneg_left hda.2 hr0
      have h3 : r * (δ.natAbs : Int) ≤ q * (δ.natAbs : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_neg] at h1
      omega
    have hq_exp : q * (L + (δ.natAbs : Int)) = q * L + q * (δ.natAbs : Int) := Int.mul_add q L _
    have hsmall' : q * (L + (δ.natAbs : Int)) < Q := hsmall
    have hstrict : -Q < (r * k - q * m) * Q ∧ (r * k - q * m) * Q < Q := by
      rw [hmul]
      omega
    -- Therefore `r * k - q * m = 0`, so `q ∣ r * k`, hence `q ∣ r`, contradicting `1 ≤ r < q`!
    have hzero : r * k - q * m = 0 := by
      by_cases hpos : 1 ≤ r * k - q * m
      · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : 0 ≤ Q)
        rw [Int.one_mul] at this; omega
      · by_cases hneg : r * k - q * m ≤ -1
        · have := Int.mul_le_mul_of_nonneg_right hneg (by omega : 0 ≤ Q)
          rw [Int.neg_mul, Int.one_mul] at this; omega
        · omega
    have hdvd_rk : q ∣ r * k := ⟨m, by omega⟩
    have hdvd_r : q ∣ r := pow2_dvd_of_mul_odd s r k hkodd hdvd_rk
    obtain ⟨c, hc⟩ := hdvd_r
    by_cases hc0 : c ≤ 0
    · have : q * c ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_left hc0 (by omega : 0 ≤ q)
        simpa using this
      omega
    · have hc1 : 1 ≤ c := by omega
      have := Int.mul_le_mul_of_nonneg_left hc1 (by omega : 0 ≤ q)
      rw [Int.mul_one] at this; omega

/-- At step `2^s`, `(x + 2^s * z) % Q = x + δ` whenever `0 ≤ x + δ < Q`. -/
theorem step_q_exact (s : Nat) (Q z k δ x : Int)
    (hstride : (2 ^ s : Int) * z = k * Q + δ)
    (hlo : 0 ≤ x + δ) (hhi : x + δ < Q) :
    (x + (2 ^ s : Int) * z) % Q = x + δ := by
  rw [hstride]
  have heq : x + (k * Q + δ) = (x + δ) + k * Q := by omega
  rw [heq, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod,
      Int.emod_eq_of_lt hlo hhi]

/-- **Alice interior return theorem**:
    For every interior Alice address `x ∈ [0, L_A)` with `0 ≤ x + δ < L_A` (`L_A ≤ L < Q`),
    every intermediate step `1 ≤ r < 2^s` lands in public zero memory `[L, Q)`, and step `2^s`
    lands directly back in Alice's interval `[0, L_A)`. -/
theorem alice_interior_returns (s : Nat) (Q L_A L z k δ x : Int)
    (hQ : 0 < Q) (hLAL : L_A ≤ L) (hLQ : L < Q)
    (hstride : (2 ^ s : Int) * z = k * Q + δ)
    (hmin : s = 0 ∨ k % 2 ≠ 0)
    (hsmall : (2 ^ s : Int) * (L + (δ.natAbs : Int)) < Q)
    (hx0 : 0 ≤ x) (hxA : x < L_A)
    (hret0 : 0 ≤ x + δ) (hretA : x + δ < L_A) :
    (∀ r : Int, 1 ≤ r → r < (2 ^ s : Int) → L ≤ (x + r * z) % Q) ∧
    (0 ≤ (x + (2 ^ s : Int) * z) % Q ∧ (x + (2 ^ s : Int) * z) % Q < L_A) := by
  constructor
  · intro r hr1 hrq
    exact no_intermediate_hit s Q L z k δ x r hQ hstride hmin hsmall hx0 (by omega) hr1 hrq
  · rw [step_q_exact s Q z k δ x hstride hret0 (by omega)]
    exact ⟨hret0, hretA⟩

/-- **Bob interior return theorem**:
    Symmetrically, for every interior Bob address `x ∈ [L_A, L)` with `L_A ≤ x + δ < L`,
    every intermediate step `1 ≤ r < 2^s` lands in public zero memory `[L, Q)`, and step `2^s`
    lands directly back in Bob's interval `[L_A, L)`. -/
theorem bob_interior_returns (s : Nat) (Q L_A L z k δ x : Int)
    (hQ : 0 < Q) (hLA : 0 ≤ L_A) (hLQ : L < Q)
    (hstride : (2 ^ s : Int) * z = k * Q + δ)
    (hmin : s = 0 ∨ k % 2 ≠ 0)
    (hsmall : (2 ^ s : Int) * (L + (δ.natAbs : Int)) < Q)
    (hxA : L_A ≤ x) (hxL : x < L)
    (hretA : L_A ≤ x + δ) (hretL : x + δ < L) :
    (∀ r : Int, 1 ≤ r → r < (2 ^ s : Int) → L ≤ (x + r * z) % Q) ∧
    (L_A ≤ (x + (2 ^ s : Int) * z) % Q ∧ (x + (2 ^ s : Int) * z) % Q < L) := by
  constructor
  · intro r hr1 hrq
    exact no_intermediate_hit s Q L z k δ x r hQ hstride hmin hsmall (by omega) hxL hr1 hrq
  · rw [step_q_exact s Q z k δ x hstride (by omega) (by omega)]
    exact ⟨hretA, hretL⟩

end IntermediateAndReturn

end QBlockStrideOwnership
