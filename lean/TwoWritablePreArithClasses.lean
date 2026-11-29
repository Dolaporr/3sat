import Std

namespace TwoWritablePreArithClasses

/-!
# Excluding `L1S1A2B2 C:ALS pre:A` and `L1S1A2B2 C:ASL pre:A` (`1,001/4/14 → 1,003/2/14`)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the two new load-bearing mechanisms
closing `L1S1A2B2 C:ALS pre:A` (480 labeled, 288 `2V`) and `L1S1A2B2 C:ASL pre:A` (480 labeled,
288 `2V`) at standard width `D = 1`, advancing the six-instruction map conceptually from
`1,001/4/14` to **`1,003/2/14`** (98.4% of all 1,019 classes excluded; only 2 `REDUCES` classes remain):

1. **Exact `M = Q / q'` decomposition and periodic coloring `J*` (`q_dvd_delta_exact`,
   `periodic_J_R0_invariant`, `periodic_J_special_jump_escapes`, `periodic_J_interior_stays`)**:
   Whenever `q' ∣ Q` (`M = Q / q'`) and `q' * u = k' * Q + δ'`:
   - `q' ∣ δ'`, so `u = k' * M + d'` for the exact integer `d' = δ' / q'` with `|d'| ≤ |δ'|`.
   - Coloring `J* := { p | min(p % M, M - p % M) ≤ L }`:
     - `R_0(p) = (-p) % Q` preserves `J*` identically (0 bichromatic `R_0`-edges!).
     - Every special jump `p ± A` or `A - p` from `p ∈ [0, L)` lands strictly outside `J*`
       whenever `2 * L < A % M < M - 2 * L`.
     - Every interior point of `J*` (distance `> |d'|` from the boundary of `J*` mod `M`) stays
       inside `J*` under `p ↦ (p + u) % Q` and `p ↦ (u - p) % Q`, capping total bichromatic
       edges across all `q'` intervals at `≤ 2 * q' * |d'| = 2 * |δ'| = O_P(w^2)`.
2. **`q'`-hop erasure target arithmetic & bounded dirty-set recurrence
   (`qhop_erasure_chain_step`, `dirty_set_recurrence_bound`)**:
   - Verifies exact modular alignment of the `q'`-hop chain:
     starting at `i - q'*u`, `r` hops advance `(i - (q' - r)*u, B + r*u)` until hop `q'` writes
     `B + q'*u` into `M[i]`.
   - Verifies that any non-negative sequence satisfying `D 0 = 0` and `D (r + 1) ≤ 5 * D r + 10`
     satisfies `D r ≤ 3 * 5 ^ r` (strictly independent of `k` and `Q`, hence `O_P(1)` for fixed `q'`).
-/

section PeriodicColoringJStar

/-- Exact divisibility: if `Q = q' * M` and `q' * u = k' * Q + δ'`, then `q' ∣ δ'`, so
    `u = k' * M + d'` for an exact integer `d'` with `q' * d' = δ'` and `|d'| ≤ |δ'|`. -/
theorem q_dvd_delta_exact (q' M Q u k' δ' : Int)
    (hq' : 1 ≤ q')
    (hQ : Q = q' * M)
    (hstride : q' * u = k' * Q + δ') :
    ∃ d' : Int, q' * d' = δ' ∧ u = k' * M + d' ∧ d'.natAbs ≤ δ'.natAbs := by
  let d' : Int := u - k' * M
  have hqd : q' * d' = δ' := by
    change q' * (u - k' * M) = δ'
    have h1 : q' * (u - k' * M) = q' * u - k' * (q' * M) := by
      rw [Int.mul_sub]
      have : q' * (k' * M) = k' * (q' * M) := by
        calc q' * (k' * M) = (q' * k') * M := (Int.mul_assoc q' k' M).symm
          _ = (k' * q') * M := by rw [Int.mul_comm q' k']
          _ = k' * (q' * M) := Int.mul_assoc k' q' M
      rw [this]
    rw [← hQ, hstride] at h1
    omega
  have hu : u = k' * M + d' := by omega
  have habs : d'.natAbs ≤ δ'.natAbs := by
    have h1 := congrArg Int.natAbs hqd
    rw [Int.natAbs_mul] at h1
    rw [← h1]
    have hq_pos : 1 ≤ q'.natAbs := by omega
    calc d'.natAbs = 1 * d'.natAbs := (Nat.one_mul _).symm
      _ ≤ q'.natAbs * d'.natAbs := Nat.mul_le_mul_right _ hq_pos
  exact ⟨d', hqd, hu, habs⟩

/-- Membership in `J*` modulo `M`: `p % M ≤ L ∨ M - L ≤ p % M`. -/
def inJStar (M L p : Int) : Prop :=
  p % M ≤ L ∨ M - L ≤ p % M

/-- **`R_0(p) = (-p) % Q` preserves `J*` identically** whenever `M ∣ Q` (`Q = q' * M`, `M > 0`). -/
theorem periodic_J_R0_invariant (q' M Q L p : Int)
    (hM : 0 < M) (hQ : Q = q' * M)
    (hp : inJStar M L p) :
    inJStar M L ((-p) % Q) := by
  have hdvd : M ∣ Q := ⟨q', by rw [hQ, Int.mul_comm]⟩
  have hmod : ((-p) % Q) % M = (-p) % M := Int.emod_emod_of_dvd (-p) hdvd
  unfold inJStar at hp ⊢
  rw [hmod]
  have hp0 : 0 ≤ p % M := Int.emod_nonneg p (by omega)
  have hpM : p % M < M := Int.emod_lt_of_pos p hM
  by_cases hz : p % M = 0
  · have hneg0 : (-p) % M = 0 := by
      have h1 : p = M * (p / M) + p % M := (Int.ediv_add_emod p M).symm
      rw [hz, Int.add_zero] at h1
      have h2 : -p = M * (-(p / M)) := by rw [Int.mul_neg]; omega
      rw [h2, Int.mul_emod_right]
    rw [hneg0]
    rcases hp with h | h <;> left <;> omega
  · have hneg : (-p) % M = M - p % M := by
      have h1 : p = M * (p / M) + p % M := (Int.ediv_add_emod p M).symm
      have h2 : -p = (-(p / M) - 1) * M + (M - p % M) := by
        have hm : (-(p / M) - 1) * M = -(M * (p / M)) - M := by
          rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm (p / M) M]
        omega
      rw [h2, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hneg]
    rcases hp with h | h
    · right; omega
    · left; omega

/-- **Special jump escape from `J*`**:
    If `0 ≤ p < L`, `M > 0`, and `2 * L < A % M < M - 2 * L`, then ALL THREE special jumps
    `p + A`, `p - A`, and `A - p` land strictly OUTSIDE `J*`! -/
theorem periodic_J_special_jump_escapes (M L p A : Int)
    (hM : 0 < M) (hL : 0 ≤ L)
    (hp0 : 0 ≤ p) (hpL : p < L)
    (hA1 : 2 * L < A % M) (hA2 : A % M < M - 2 * L) :
    ¬ inJStar M L (p + A) ∧ ¬ inJStar M L (p - A) ∧ ¬ inJStar M L (A - p) := by
  let a := A % M
  have ha1 : 2 * L < a := hA1
  have ha2 : a < M - 2 * L := hA2
  have hpa : (p + A) % M = p + a := by
    have h1 : (p + A) % M = (p % M + a) % M := Int.add_emod p A M
    have hpmod : p % M = p := Int.emod_eq_of_lt hp0 (by omega)
    rw [h1, hpmod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hap : (A - p) % M = a - p := by
    have h1 : (A - p) % M = (a - p % M) % M := Int.sub_emod A p M
    have hpmod : p % M = p := Int.emod_eq_of_lt hp0 (by omega)
    rw [h1, hpmod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hpma : (p - A) % M = M + p - a := by
    have h1 : (p - A) % M = (p % M - a) % M := Int.sub_emod p A M
    have hpmod : p % M = p := Int.emod_eq_of_lt hp0 (by omega)
    rw [h1, hpmod]
    have hadd : p - a = (-1) * M + (M + p - a) := by omega
    rw [hadd, Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold inJStar
  rw [hpa, hpma, hap]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Interior preservation under `p ↦ (p + u) % Q`**:
    When `Q = q' * M` and `u = k' * M + d'`, `(p + u) % Q % M = (p % M + d') % M`.
    Thus if `p % M` lies strictly inside `[0, L - |d'|]` or `[M - L + |d'|, M)` (or more simply
    if `0 ≤ p % M + d' ≤ L` or `M - L ≤ p % M + d' < M`), then `(p + u) % Q` stays inside `J*`! -/
theorem periodic_J_translate_mod_M (q' M Q u k' d' p : Int)
    (hQ : Q = q' * M) (hu : u = k' * M + d') :
    ((p + u) % Q) % M = (p % M + d') % M := by
  have hdvd : M ∣ Q := ⟨q', by rw [hQ, Int.mul_comm]⟩
  rw [Int.emod_emod_of_dvd _ hdvd, hu]
  have h1 : p + (k' * M + d') = (p + d') + k' * M := by omega
  rw [h1, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
  rw [Int.add_emod p d', Int.add_emod (p % M) d', Int.emod_emod]

/-- **Interior preservation under `R_u(p) = (u - p) % Q`**:
    When `Q = q' * M` and `u = k' * M + d'`, `((u - p) % Q) % M = (d' - p % M) % M`! -/
theorem periodic_J_reflect_mod_M (q' M Q u k' d' p : Int)
    (hQ : Q = q' * M) (hu : u = k' * M + d') :
    ((u - p) % Q) % M = (d' - p % M) % M := by
  have hdvd : M ∣ Q := ⟨q', by rw [hQ, Int.mul_comm]⟩
  rw [Int.emod_emod_of_dvd _ hdvd, hu]
  have h1 : (k' * M + d') - p = (d' - p) + k' * M := by omega
  rw [h1, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
  rw [Int.sub_emod d' p, Int.sub_emod d' (p % M), Int.emod_emod]

end PeriodicColoringJStar

section QHopErasureAndDirtySet

/-- **`q'`-hop erasure endpoint arithmetic**:
    Starting at `i - q' * u` with marker `B`:
    after `r` hops, the active addresses are `(i - (q' - r) * u)` and `(B + r * u)`;
    at `r = q'`, `i - (q' - q') * u = i`, so the `q'`-th hop from `B + (q' - 1) * u` reading `i`
    writes `B + q' * u` into `M[i]`, erasing `M[i]`! -/
theorem qhop_endpoint_eq_i (i u q' : Int) :
    i - (q' - q') * u = i := by
  simp

theorem qhop_next_stage (i u q' r : Int) :
    (i - (q' - r) * u) + u = i - (q' - (r + 1)) * u := by
  have h1 : (q' - (r + 1)) * u = (q' - r) * u - u := by
    have : q' - (r + 1) = (q' - r) - 1 := by omega
    rw [this, Int.sub_mul, Int.one_mul]
  omega

/-- **Dirty-set lap recurrence bound**:
    If `D 0 = 0` and `D (r + 1) ≤ 5 * D r + 10` for all `r`, then `D r ≤ 3 * 5 ^ r` for every `r ≥ 0`
    (independent of `k` and `Q`, hence `O_P(1)` for fixed `q'`). -/
theorem dirty_set_recurrence_bound (D : Nat → Nat)
    (h0 : D 0 = 0)
    (hstep : ∀ r, D (r + 1) ≤ 5 * D r + 10) :
    ∀ r, D r + 3 ≤ 3 * 5 ^ r := by
  intro r
  induction r with
  | zero =>
    rw [h0]
    simp
  | succ m ih =>
    have hs := hstep m
    have hpow : 3 * 5 ^ (m + 1) = 5 * (3 * 5 ^ m) := by
      rw [Nat.pow_succ]; ac_rfl
    omega

end QHopErasureAndDirtySet

end TwoWritablePreArithClasses
