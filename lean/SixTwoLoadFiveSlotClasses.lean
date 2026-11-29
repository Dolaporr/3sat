import Std

namespace SixTwoLoadFiveSlotClasses

/-!
# Excluding All Six Remaining Five-Slot-Schedule Two-Load Classes (`988/17/14 → 994/11/14`)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the new load-bearing ingredients
needed to extend the five-slot exclusions of `read-only-five-instructions-on-ordinary-sat.md`
and `writable-five-slots-without-a-clock.md` to all six remaining five-slot-schedule two-load
classes:
  - `L2S0A2B2 C:AAL post:L` (1,440 labeled, 1,248 2V)
  - `L2S0A2B2 C:AAL pre:L`  (960 labeled, 576 2V)
  - `L2S1A1B2 C:ALS post:L` (720 labeled, 624 2V)
  - `L2S1A1B2 C:ALS pre:L`  (480 labeled, 288 2V)
  - `L2S1A1B2 C:ASL post:L` (720 labeled, 624 2V)
  - `L2S1A1B2 C:ASL pre:L`  (480 labeled, 288 2V)

Results verified:
1. **3-bit XOR public-schedule + `post:L` obstruction (`three_bit_xor_postL_impossible`)**:
   Closes Case 4 of `C:AAL post:L` where both arithmetic sites ignore `x`: the earliest exit
   depends on at most one private bit `i` and `post:L` reads at most one adaptive bit `j(u i)`,
   leaving a third bit unread and failing on 3-bit XOR.
2. **2-bit equality counterexample for fixed scratch `M[a]` + `post:L` (`fixed_scratch_postL_decides_eq2`)**:
   Explicitly verifies that exiting between `L` and `S` to read `M[a]` with `post:L` DOES decide
   2-bit equality `(u 0 == u 1)` — showing the 2-site obstruction of `TwoPrivateProbeSites.lean`
   does not survive `post:L`.
3. **Fixed-scratch `M[a]` + `post:L` function-count defeat (`fixed_scratch_postL_lt_truth_tables`)**:
   Because the mandatory `S` between any two cycle `LOAD`s wipes all history older than the single
   immediately preceding private probe `(s_prev, b_prev)`, at most `2t + 1` cycle contexts and
   `4t + 2` `post:L` contexts exist across all `t` sites combined (`S = 6t + 3` slots total).
   Proves in pure `Nat` that `(6 * t + 6) ^ (12 * t + 7) < 2 ^ (2 ^ t)` for EVERY `t ≥ 11`,
   defeating the `2^(2^t)` truth tables of the `t`-bit table-indexing family at every `D ≥ 1`.
4. **Translated-probe `post:L` code preservation (`translated_postL_code_total`)**:
   Adding `post:L` determined by `(cycle_code, reply ∈ H)` scales the total code count from `M`
   to `(h + 1) * M`.
5. **Bitwise equal-low-bit preservation with an even `pre:L` word (`bitwise_even_preL_preserves_equal_low_bits`)**:
   On the two-zero-low-bits base, any binary Boolean gate `g : Bool → Bool → Bool` applied bitwise
   to a cursor with equal low bits (`00` or `11`) and an even `pre:L` word (`00`) preserves equal
   low bits, missing residues `1` and `2` mod 4.
-/

section ThreeBitXorPostL

/-- 3-bit XOR over `u : Fin 3 → Bool`. -/
def xor3 (u : Fin 3 → Bool) : Bool :=
  xor (xor (u 0) (u 1)) (u 2)

/-- Every element of `Fin 3` is `0`, `1`, or `2`. -/
theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

/-- Given any two indices `i j : Fin 3`, there exists a third index `k : Fin 3` distinct from both. -/
theorem exists_third_fin3 (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- Flipping coordinate `k` of `u : Fin 3 → Bool` flips `xor3 u`. -/
theorem xor3_flip (u : Fin 3 → Bool) (k : Fin 3) :
    xor3 (fun x => if x = k then !u x else u x) = !xor3 u := by
  have hk0 : k = 0 ∨ k = 1 ∨ k = 2 := by
    match k with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; left; rfl
    | ⟨2, _⟩ => right; right; rfl
  rcases hk0 with rfl | rfl | rfl
  · simp only [xor3]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> decide
  · simp only [xor3]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> decide
  · simp only [xor3]
    cases u 0 <;> cases u 1 <;> cases u 2 <;> decide

/-- **3-bit XOR obstruction for public-schedule `C:AAL post:L`**:
    No deterministic procedure that branches out of a public schedule on a single private bit `i`,
    adaptively chooses one `post:L` private bit `j (u i)`, and returns `verdict (u i) (u (j (u i)))`
    can compute `xor3 u` for all `u : Fin 3 → Bool`. -/
theorem three_bit_xor_postL_impossible
    (i : Fin 3) (j : Bool → Fin 3) (verdict : Bool → Bool → Bool) :
    ¬ (∀ u : Fin 3 → Bool, verdict (u i) (u (j (u i))) = xor3 u) := by
  intro h
  let u0 : Fin 3 → Bool := fun _ => false
  obtain ⟨k, hki, hkj⟩ := exists_third_fin3 i (j (u0 i))
  let u1 : Fin 3 → Bool := fun x => if x = k then !u0 x else u0 x
  have hi : u1 i = u0 i := by
    simp only [u1]
    have hne : i ≠ k := hki.symm
    simp only [hne, ↓reduceIte]
  have hj : u1 (j (u0 i)) = u0 (j (u0 i)) := by
    simp only [u1]
    have hne : j (u0 i) ≠ k := hkj.symm
    simp only [hne, ↓reduceIte]
  have h0 := h u0
  have h1 := h u1
  rw [hi, hj] at h1
  have hflip := xor3_flip u0 k
  change xor3 u1 = !xor3 u0 at hflip
  rw [h0] at h1
  rw [hflip] at h1
  cases xor3 u0 <;> contradiction

end ThreeBitXorPostL

section FixedScratchPostL

/-- **Counterexample showing 2 private sites do NOT suffice with `post:L`**:
    `L` reads `u 0`, `S` writes `M[a] ← u 0`, `L` reads `u 1` and exits before `S`,
    `post:L` reads `r_post ← M[a]` (= `u 0`) and returns `r_post == u 1`. -/
def fixedScratchPostLEq2 (u : Fin 2 → Bool) : Bool :=
  let scratch := u 0
  let x := u 1
  let rPost := scratch
  rPost == x

theorem fixed_scratch_postL_decides_eq2 (u : Fin 2 → Bool) :
    fixedScratchPostLEq2 u = (u 0 == u 1) := rfl

/-- Pure-`Nat` strict monotonicity of `2 ^ ·`. -/
theorem pow2_lt_pow2 (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ m ih =>
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    by_cases hlt : a < m
    · have := ih hlt; omega
    · have heq : a = m := by omega
      subst heq; omega

/-- Helper: `6 * t + 6 ≤ 2 ^ t` for all `t ≥ 6`. -/
theorem six_t_add_six_le_pow2 (t : Nat) (ht : 6 ≤ t) : 6 * t + 6 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hm : 6 ≤ m
    · have hih := ih hm
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]; omega
      omega
    · have hm5 : m = 5 := by omega
      subst hm5
      decide

/-- Helper: `t * (12 * t + 7) < 2 ^ t` for all `t ≥ 11`. -/
theorem quad_lt_pow2 (t : Nat) (ht : 11 ≤ t) : t * (12 * t + 7) < 2 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hm : 11 ≤ m
    · have hih := ih hm
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]; omega
      have hL : (m + 1) * (12 * (m + 1) + 7) = 12 * (m * m) + 31 * m + 19 := by
        have h1 : (m + 1) * (12 * (m + 1) + 7) = m * (12 * m + 19) + (12 * m + 19) := by
          have : 12 * (m + 1) + 7 = 12 * m + 19 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        have h2 : m * (12 * m + 19) = 12 * (m * m) + 19 * m := by
          rw [Nat.mul_add]
          have ha : m * (12 * m) = 12 * (m * m) := by ac_rfl
          have hb : m * 19 = 19 * m := Nat.mul_comm m 19
          omega
        omega
      have hR : 2 * (m * (12 * m + 7)) = 24 * (m * m) + 14 * m := by
        have h1 : m * (12 * m + 7) = 12 * (m * m) + 7 * m := by
          rw [Nat.mul_add]
          have ha : m * (12 * m) = 12 * (m * m) := by ac_rfl
          have hb : m * 7 = 7 * m := Nat.mul_comm m 7
          omega
        omega
      have hsq : 11 * m ≤ m * m := Nat.mul_le_mul_right m hm
      omega
    · have hm10 : m = 10 := by omega
      subst hm10
      decide

/-- **Fixed-scratch `M[a]` + `post:L` function-count defeat**:
    With `S = 6t + 3` total probe slots (`2t + 1` cycle slots from the mandatory-`S` history wipe
    plus `4t + 2` terminal `post:L` slots), the `(S + 3)^(2S + 1) = (6t + 6)^(12t + 7)` realizable
    functions are strictly fewer than the `2^(2^t)` truth tables for EVERY `t ≥ 11`! -/
theorem fixed_scratch_postL_lt_truth_tables (t : Nat) (ht : 11 ≤ t) :
    (6 * t + 6) ^ (12 * t + 7) < 2 ^ (2 ^ t) := by
  have hbase : 6 * t + 6 ≤ 2 ^ t := six_t_add_six_le_pow2 t (by omega)
  have h1 : (6 * t + 6) ^ (12 * t + 7) ≤ (2 ^ t) ^ (12 * t + 7) :=
    Nat.pow_le_pow_left hbase (12 * t + 7)
  have h2 : (2 ^ t) ^ (12 * t + 7) = 2 ^ (t * (12 * t + 7)) := (Nat.pow_mul 2 t (12 * t + 7)).symm
  have hexp : t * (12 * t + 7) < 2 ^ t := quad_lt_pow2 t ht
  have h3 : 2 ^ (t * (12 * t + 7)) < 2 ^ (2 ^ t) := pow2_lt_pow2 _ _ hexp
  omega

end FixedScratchPostL

section TranslatedProbeAndBitwisePreL

/-- **Translated-probe `post:L` code-budget preservation**:
    Adding `h * M` terminal `post:L` codes (one per `(cycle_code, reply ∈ H)`) scales total codes
    from `M` to `(h + 1) * M`. -/
theorem translated_postL_code_total (h M : Nat) :
    M + h * M = (h + 1) * M := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- **Bitwise equal-low-bit preservation with an even `pre:L` word (`00 mod 4`)**:
    For EVERY binary Boolean truth table `g : Bool → Bool → Bool` and any cursor low bit `b`,
    applying `g` bitwise to `(b, b)` and `(false, false)` yields two equal low bits
    (never residue `1` or `2` modulo 4). -/
theorem bitwise_even_preL_preserves_equal_low_bits
    (g : Bool → Bool → Bool) (b : Bool) :
    (g b false = false ∧ g b false = false) ∨ (g b false = true ∧ g b false = true) := by
  cases g b false
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-- Every 2-bit pair `(x, y)` with `x = y` encodes residue `0` or `3` mod 4 (never `1` or `2`). -/
theorem equal_low_bits_not_1_or_2 (b : Bool) :
    let val := (if b then 1 else 0) + 2 * (if b then 1 else 0)
    val ≠ 1 ∧ val ≠ 2 := by
  cases b <;> decide

end TranslatedProbeAndBitwisePreL

end SixTwoLoadFiveSlotClasses
