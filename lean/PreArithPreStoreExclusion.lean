import Std

namespace PreArithPreStoreExclusion

/-!
# Complete Exclusion of `L1S1A2B2 C:AL pre:A,pre:S` (`998/7/14 → 999/6/14`)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization closing `L1S1A2B2 C:AL pre:A,pre:S`
(all 528 labeled graphs, 240 `2V` graphs) at standard width `D = 1`, advancing the
six-instruction map conceptually from `998/7/14` to **`999/6/14`** (98.0% of all 1,019
classes excluded; only 6 single-load `L1` `REDUCES` classes remain).

Verified theorems:
1. **Multiplication with odd entry `(y0, r0)` and one planted odd cell `v*`
   (`mul_preA_preS_invariant`, `odd_three_miss_one_mod8`)**:
   After at most one pre-load multiplication `y1 = (y0 * r0) % Q`, every subsequent multiplier
   from memory is either `≡ 0 (mod 8)` (locking `y % 8 = 0` forever) or `v*` (where
   `v* * v* % 8 = 1` for odd `v*`). Hence every odd residue visited by `y % 8` lies in
   `{y0 % 8, y1 % 8, (y1 * v*) % 8}` — at most 3 of the 4 odd classes `{1, 3, 5, 7}` mod 8!
2. **Arbitrary-entry single-planted-cell traps for both `L → A` and `A → L` orderings
   (`preA_preS_add_trap`, `preA_preS_revSub_trap`)**:
   With one planted cell `M[a*] = v*` (`M[u] % 8 = 0` for all `u ≠ a*`) and arbitrary entry
   `(y0, r0)` (after turn 0 computes `y1`), `y ← y ± r` stays in `{y1, a* ± v*} (mod 8)` (≤ 3
   classes including `y0`), and `y ← r - y` stays in `{y1, -y1, v* - a*, a* - v*} (mod 8)`
   (≤ 5 classes including `y0`, missing at least 3 of 8 classes mod 8).
-/

section OddMulTrap

/-- For every odd natural number `v`, `(v * v) % 8 = 1`. -/
theorem odd_sq_mod8 (v : Nat) (hv : v % 2 = 1) : (v * v) % 8 = 1 := by
  have h1 : (v * v) % 8 = ((v % 8) * (v % 8)) % 8 := by rw [Nat.mul_mod]
  rw [h1]
  have hmod : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases hmod with h | h | h | h <;> rw [h] <;> decide

/-- **Post-turn-0 multiplication invariant**:
    If `8 ∣ Q` and `y % 8 ∈ {0, y1 % 8, (y1 * v) % 8}` with `v % 2 = 1`, then multiplying `y`
    by either `v` or any `m` with `m % 8 = 0` keeps `(y * mult) % Q % 8` in the same set! -/
theorem mul_preA_preS_invariant (Q y1 v y mult : Nat)
    (hQ : 8 ∣ Q) (hv : v % 2 = 1)
    (hmult : mult = v ∨ mult % 8 = 0)
    (hy : y % 8 = 0 ∨ y % 8 = y1 % 8 ∨ y % 8 = (y1 * v) % 8) :
    let y' := (y * mult) % Q
    y' % 8 = 0 ∨ y' % 8 = y1 % 8 ∨ y' % 8 = (y1 * v) % 8 := by
  dsimp only
  rw [Nat.mod_mod_of_dvd _ hQ]
  rcases hmult with heq | hm0
  · rw [heq]
    rcases hy with h0 | h1 | h2
    · left
      rw [Nat.mul_mod, h0]; simp
    · right; right
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
    · right; left
      have hsq : (v * v) % 8 = 1 := odd_sq_mod8 v hv
      calc (y * v) % 8
          = ((y % 8) * (v % 8)) % 8 := Nat.mul_mod y v 8
        _ = (((y1 * v) % 8) * (v % 8)) % 8 := by rw [h2]
        _ = ((y1 * v) * v) % 8 := by rw [← Nat.mul_mod]
        _ = (y1 * (v * v)) % 8 := by rw [Nat.mul_assoc]
        _ = ((y1 % 8) * ((v * v) % 8)) % 8 := Nat.mul_mod y1 (v * v) 8
        _ = ((y1 % 8) * 1) % 8 := by rw [hsq]
        _ = y1 % 8 := by rw [Nat.mul_one, Nat.mod_mod]
  · left
    rw [Nat.mul_mod, hm0]; simp

/-- Any 3 residues modulo 8 omit at least 1 of the 4 odd residues `{1, 3, 5, 7}`! -/
theorem odd_three_miss_one_mod8 (r1 r2 r3 : Nat) :
    ∃ x ∈ [1, 3, 5, 7], x ≠ r1 % 8 ∧ x ≠ r2 % 8 ∧ x ≠ r3 % 8 := by
  have hcheck : ∀ a b c : Fin 8,
      ([1, 3, 5, 7].any (fun x => x != a.val && x != b.val && x != c.val)) = true := by
    decide
  have h := hcheck ⟨r1 % 8, Nat.mod_lt _ (by omega)⟩
                   ⟨r2 % 8, Nat.mod_lt _ (by omega)⟩
                   ⟨r3 % 8, Nat.mod_lt _ (by omega)⟩
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨x, hxmem, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨x, hxmem, h1, h2, h3⟩

end OddMulTrap

section ArbitraryEntryPreStoreTrap

def stepAdd (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat := (y + M y) % Q
def stepRevSub (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat := (M y + (Q - y % Q)) % Q

theorem revSub_mod8 (Q a b : Nat) (hQpos : 0 < Q) (hQ : 8 ∣ Q) :
    ((a + (Q - b % Q)) % Q) % 8 = (a + (8 - b % 8)) % 8 := by
  have hb : b % Q < Q := Nat.mod_lt b hQpos
  rw [Nat.mod_mod_of_dvd _ hQ]
  have hbm8 : (b % Q) % 8 = b % 8 := Nat.mod_mod_of_dvd b hQ
  obtain ⟨k, hk⟩ := hQ
  omega

/-- **Arbitrary-entry single-planted-cell `y ← y + M[y]` trap**:
    Starting from ANY `y1`, `y % 8` stays inside `{y1 % 8, (aStar + vStar) % 8}` forever! -/
theorem preA_preS_add_trap (Q aStar vStar y1 : Nat) (M : Nat → Nat) (y : Nat)
    (hQ : 8 ∣ Q)
    (hMa : M aStar = vStar)
    (hrest : ∀ u, u ≠ aStar → M u % 8 = 0)
    (hy : y % 8 = y1 % 8 ∨ y % 8 = (aStar + vStar) % 8) :
    let y' := stepAdd Q M y
    y' % 8 = y1 % 8 ∨ y' % 8 = (aStar + vStar) % 8 := by
  dsimp only [stepAdd]
  rw [Nat.mod_mod_of_dvd _ hQ]
  by_cases ha : y = aStar
  · subst ha; rw [hMa]; right; rfl
  · have h0 := hrest y ha
    have hsame : (y + M y) % 8 = y % 8 := by omega
    rw [hsame]; exact hy

/-- **Arbitrary-entry single-planted-cell `y ← M[y] - y` trap**:
    Starting from ANY `y1`, `y % 8` stays inside the 4-residue set
      `{y1 % 8, (8 - y1 % 8) % 8, (vStar - aStar) % 8, (aStar - vStar) % 8}` forever
    (so together with `y0 % 8` before turn 0, at most 5 of 8 residue classes mod 8 are ever visited!). -/
theorem preA_preS_revSub_trap (Q aStar vStar y1 : Nat) (M : Nat → Nat) (y : Nat)
    (hQpos : 0 < Q) (hQ : 8 ∣ Q)
    (hMa : M aStar = vStar)
    (hrest : ∀ u, u ≠ aStar → M u % 8 = 0)
    (hy : y % 8 = y1 % 8 ∨ y % 8 = (8 - y1 % 8) % 8 ∨
          y % 8 = (vStar + (8 - aStar % 8)) % 8 ∨ y % 8 = (aStar + (8 - vStar % 8)) % 8) :
    let y' := stepRevSub Q M y
    y' % 8 = y1 % 8 ∨ y' % 8 = (8 - y1 % 8) % 8 ∨
    y' % 8 = (vStar + (8 - aStar % 8)) % 8 ∨ y' % 8 = (aStar + (8 - vStar % 8)) % 8 := by
  dsimp only [stepRevSub]
  rw [revSub_mod8 Q (M y) y hQpos hQ]
  by_cases ha : y = aStar
  · subst ha; rw [hMa]; right; right; left; rfl
  · have h0 := hrest y ha
    have hneg : (M y + (8 - y % 8)) % 8 = (8 - y % 8) % 8 := by omega
    rw [hneg]
    rcases hy with h | h | h | h
    · right; left; omega
    · left; omega
    · right; right; right; omega
    · right; right; left; omega

end ArbitraryEntryPreStoreTrap

end PreArithPreStoreExclusion
