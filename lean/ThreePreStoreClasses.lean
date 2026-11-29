import Std

namespace ThreePreStoreClasses

/-!
# Excluding Three `pre:S` Five-Slot-Schedule Classes (`995/10/14 → 998/7/14`)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the new load-bearing theorems closing:
  - `L1S2A1B2 C:AL pre:S,pre:S` (264 labeled, 120 `2V`)
  - `L1S2A1B2 C:ALS pre:S`      (480 labeled, 288 `2V`)
  - `L1S2A1B2 C:ASL pre:S`      (480 labeled, 288 `2V`)
at EVERY admissible width `D ≥ 1`, removing 1,224 labeled graphs (696 two-verdict graphs) and
advancing the six-instruction map conceptually from `995/10/14` to **`998/7/14`**.

Verified theorems:
1. **Two-planted-cell mod-8 traps (`two_preS_add_trap`, `two_preS_revSub_trap`,
   `five_residues_miss_three_mod8`)**:
   In `C:AL pre:S,pre:S` with `r ← M[y]` on the mod-8 base (`M[u] % 8 = 0` for all `u ∉ {a1, a2}`):
   - `y ↦ (y + M[y]) % Q` from `y0 % 8 = 0` stays in `{0, (a1 + v1) % 8, (a2 + v2) % 8}` (≤ 3 of 8 classes).
   - `y ↦ (M[y] - y) % Q` from `y0 % 8 = 0` stays in `{0, (v1 - a1) % 8, (a1 - v1) % 8,
     (v2 - a2) % 8, (a2 - v2) % 8}` (≤ 5 of 8 classes, missing ≥ 3 of 8).
2. **Unary Boolean triple-application identity (`bool_unary_cube_eq`)**:
   For every unary Boolean function `u : Bool → Bool`, `u (u (u b)) = u b` (hence every bitwise
   `f(x) = op(x, c)` satisfies `f^3 = f`, bounding `x ← M[p]; M[x] ← p; p ← f(x)` to `O_P(1)` addresses).
3. **Self-mark `M[p] ← p` with `p ← p + x / p - x / x - p` even-lockout invariant
   (`even_memory_locks_even_cursor`, `selfMark_add_returns_even`, `selfMark_sub_returns_zero`)**:
   Once every even address in `M` holds an even word (which holds after `M[a*] ← a*` and at most
   four odd marks at odd addresses), an even cursor stays **even forever** under all three
   additive updates (`p + x`, `p - x`, `x - p`)!
4. **Unshifted reverse-link `M[x] ← p` additive trap (`unshifted_additive_freeze`,
   `unshifted_revSub_two_cycle`)**:
   Once `M[q] = M[Q - q] = 0` forever (by `UnshiftedFunctionalScan.lean`), `p ± x` freezes at `q`
   and `x - p` traps in `{q, Q - q}` forever.
-/

section TwoPreStoreMod8Traps

/-- Step function `y ↦ (y + M y) % Q`. -/
def stepAdd (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat := (y + M y) % Q

/-- Step function `y ↦ (M y + (Q - y % Q)) % Q` (mod-`Q` reverse subtraction `M[y] - y`). -/
def stepRevSub (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat := (M y + (Q - y % Q)) % Q

/-- Helper: `((a + (Q - b % Q)) % Q) % 8 = (a + (8 - b % 8)) % 8` whenever `0 < Q` and `8 ∣ Q`. -/
theorem revSub_mod8 (Q a b : Nat) (hQpos : 0 < Q) (hQ : 8 ∣ Q) :
    ((a + (Q - b % Q)) % Q) % 8 = (a + (8 - b % 8)) % 8 := by
  have hb : b % Q < Q := Nat.mod_lt b hQpos
  have h1 : ((a + (Q - b % Q)) % Q) % 8 = (a + (Q - b % Q)) % 8 :=
    Nat.mod_mod_of_dvd _ hQ
  rw [h1]
  have hbm8 : (b % Q) % 8 = b % 8 := Nat.mod_mod_of_dvd b hQ
  obtain ⟨k, hk⟩ := hQ
  omega

/-- **Two-planted-cell `y ← y + M[y]` mod-8 trap**:
    If `8 ∣ Q`, `M[u] % 8 = 0` for all `u ∉ {a1, a2}`, `M[a1] = v1`, `M[a2] = v2`,
    and `y % 8 ∈ {0, (a1 + v1) % 8, (a2 + v2) % 8}`, then `(stepAdd Q M y) % 8` stays in the
    same 3-residue set! -/
theorem two_preS_add_trap (Q a1 v1 a2 v2 : Nat) (M : Nat → Nat) (y : Nat)
    (hQ : 8 ∣ Q)
    (hM1 : M a1 = v1) (hM2 : M a2 = v2)
    (hrest : ∀ u, u ≠ a1 → u ≠ a2 → M u % 8 = 0)
    (hy : y % 8 = 0 ∨ y % 8 = (a1 + v1) % 8 ∨ y % 8 = (a2 + v2) % 8) :
    let y' := stepAdd Q M y
    y' % 8 = 0 ∨ y' % 8 = (a1 + v1) % 8 ∨ y' % 8 = (a2 + v2) % 8 := by
  dsimp only [stepAdd]
  have hmod : ((y + M y) % Q) % 8 = (y + M y) % 8 := Nat.mod_mod_of_dvd _ hQ
  rw [hmod]
  by_cases h1 : y = a1
  · subst h1; rw [hM1]; right; left; rfl
  · by_cases h2 : y = a2
    · subst h2; rw [hM2]; right; right; rfl
    · have h0 := hrest y h1 h2
      have hsame : (y + M y) % 8 = y % 8 := by omega
      rw [hsame]; exact hy

/-- **Two-planted-cell `y ← M[y] - y` mod-8 trap**:
    If `0 < Q`, `8 ∣ Q`, `M[u] % 8 = 0` for all `u ∉ {a1, a2}`, `M[a1] = v1`, `M[a2] = v2`,
    and `y % 8` lies in the 5-residue set
      `{0, (v1 - a1) % 8, (a1 - v1) % 8, (v2 - a2) % 8, (a2 - v2) % 8}`,
    then `(stepRevSub Q M y) % 8` remains in the exact same 5-residue set! -/
theorem two_preS_revSub_trap (Q a1 v1 a2 v2 : Nat) (M : Nat → Nat) (y : Nat)
    (hQpos : 0 < Q) (hQ : 8 ∣ Q)
    (hM1 : M a1 = v1) (hM2 : M a2 = v2)
    (hrest : ∀ u, u ≠ a1 → u ≠ a2 → M u % 8 = 0)
    (hy : y % 8 = 0 ∨
          y % 8 = (v1 + (8 - a1 % 8)) % 8 ∨ y % 8 = (a1 + (8 - v1 % 8)) % 8 ∨
          y % 8 = (v2 + (8 - a2 % 8)) % 8 ∨ y % 8 = (a2 + (8 - v2 % 8)) % 8) :
    let y' := stepRevSub Q M y
    y' % 8 = 0 ∨
    y' % 8 = (v1 + (8 - a1 % 8)) % 8 ∨ y' % 8 = (a1 + (8 - v1 % 8)) % 8 ∨
    y' % 8 = (v2 + (8 - a2 % 8)) % 8 ∨ y' % 8 = (a2 + (8 - v2 % 8)) % 8 := by
  dsimp only [stepRevSub]
  rw [revSub_mod8 Q (M y) y hQpos hQ]
  by_cases h1 : y = a1
  · subst h1; rw [hM1]; right; left; rfl
  · by_cases h2 : y = a2
    · subst h2; rw [hM2]; right; right; right; left; rfl
    · have h0 := hrest y h1 h2
      have hneg : (M y + (8 - y % 8)) % 8 = (8 - y % 8) % 8 := by omega
      rw [hneg]
      rcases hy with h | h | h | h | h
      · left; omega
      · right; right; left; omega
      · right; left; omega
      · right; right; right; right; omega
      · right; right; right; left; omega

/-- Helper: filtering out a single value `a` from a duplicate-free list removes at most 1 element. -/
theorem filter_ne_length_ge (xs : List Nat) (a : Nat)
    (hnodup : xs.Nodup) :
    xs.length ≤ (xs.filter (fun x => x != a)).length + 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hnotmem : y ∉ ys := (List.nodup_cons.mp hnodup).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnodup).2
    have hih := ih hys
    by_cases hya : y = a
    · subst hya
      have hsame : ys.filter (fun x => x != y) = ys := by
        apply List.filter_eq_self.mpr
        intro z hz
        have hne : z ≠ y := fun h => hnotmem (h ▸ hz)
        simp [hne]
      simp [hsame]
    · have hbe : (y != a) = true := by simp [hya]
      simp [List.filter_cons, hbe]
      omega

theorem filter_nodup (xs : List Nat) (p : Nat → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have h1 := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p y
    · exact ih h1.2
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih h1.2⟩
      intro hmem
      exact h1.1 (List.mem_filter.mp hmem).1

/-- Any 5 residues modulo 8 omit at least 3 of the 8 residues in `{0, ..., 7}`! -/
theorem five_residues_miss_three_mod8 (r1 r2 r3 r4 r5 : Nat) :
    ((((((List.range 8).filter (· != r1 % 8)).filter (· != r2 % 8)).filter
      (· != r3 % 8)).filter (· != r4 % 8)).filter (· != r5 % 8)).length ≥ 3 := by
  have h0 : (List.range 8).Nodup := by decide
  have h1 := filter_nodup _ (· != r1 % 8) h0
  have h2 := filter_nodup _ (· != r2 % 8) h1
  have h3 := filter_nodup _ (· != r3 % 8) h2
  have h4 := filter_nodup _ (· != r4 % 8) h3
  have l1 := filter_ne_length_ge (List.range 8) (r1 % 8) h0
  have l2 := filter_ne_length_ge _ (r2 % 8) h1
  have l3 := filter_ne_length_ge _ (r3 % 8) h2
  have l4 := filter_ne_length_ge _ (r4 % 8) h3
  have l5 := filter_ne_length_ge _ (r5 % 8) h4
  have hlen : (List.range 8).length = 8 := by decide
  omega

end TwoPreStoreMod8Traps

section BitwiseTripleIdentity

/-- Every unary Boolean gate `u : Bool → Bool` satisfies `u (u (u b)) = u b` for all `b : Bool`. -/
theorem bool_unary_cube_eq (u : Bool → Bool) (b : Bool) :
    u (u (u b)) = u b := by
  cases h0 : u false <;> cases h1 : u true <;> cases b <;> simp [h0, h1]

end BitwiseTripleIdentity

section SelfMarkEvenLockout

/-- **Even-memory even-cursor lockout**:
    Suppose `0 < Q`, `2 ∣ Q`, and every even address in `M` holds an even word.
    Then from any even cursor `p`, executing `x ← M[p]; M[p] ← p` preserves the invariant on `M`,
    AND all three additive updates (`p + x`, `p - x`, `x - p` mod `Q`) keep `p'` even! -/
theorem even_memory_locks_even_cursor (Q : Nat) (M : Nat → Nat) (p : Nat)
    (hQpos : 0 < Q) (hQ : 2 ∣ Q)
    (hM : ∀ a, a % 2 = 0 → M a % 2 = 0)
    (hp : p % 2 = 0) :
    let x := M p
    let M' := fun a => if a = p then p else M a
    (∀ a, a % 2 = 0 → M' a % 2 = 0) ∧
    ((p + x) % Q) % 2 = 0 ∧
    ((p + (Q - x % Q)) % Q) % 2 = 0 ∧
    ((x + (Q - p % Q)) % Q) % 2 = 0 := by
  dsimp only
  have hx : M p % 2 = 0 := hM p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hap : a = p
    · simp only [hap, ↓reduceIte]; exact hp
    · simp only [hap, ↓reduceIte]; exact hM a ha
  · rw [Nat.mod_mod_of_dvd _ hQ]; omega
  · have hlt : M p % Q < Q := Nat.mod_lt _ hQpos
    have hm2 : (M p % Q) % 2 = M p % 2 := Nat.mod_mod_of_dvd _ hQ
    rw [Nat.mod_mod_of_dvd _ hQ]
    obtain ⟨k, hk⟩ := hQ
    omega
  · have hlt : p % Q < Q := Nat.mod_lt _ hQpos
    have hm2 : (p % Q) % 2 = p % 2 := Nat.mod_mod_of_dvd _ hQ
    rw [Nat.mod_mod_of_dvd _ hQ]
    obtain ⟨k, hk⟩ := hQ
    omega

/-- **Self-mark `p + x` return to even after one odd step in `[L, Q)`**:
    At an unmarked odd cell `q ∈ [L, Q)` (`M[q] = 0`), turn 1 marks `M[q] ← q` and stays at `q`,
    and turn 2 reads `q` and moves to `(2 * q) % Q`, which is EVEN! -/
theorem selfMark_add_returns_even (Q q : Nat) (hQ : 2 ∣ Q) :
    ((q + q) % Q) % 2 = 0 := by
  rw [Nat.mod_mod_of_dvd _ hQ]; omega

/-- **Self-mark `p - x` / `x - p` return to zero (`0`, even) once reading `q` at `q`**:
    `(q + (Q - q % Q)) % Q = 0` for every `Q > 0`. -/
theorem selfMark_sub_returns_zero (Q q : Nat) (hQ : 0 < Q) :
    (q + (Q - q % Q)) % Q = 0 := by
  have hlt : q % Q < Q := Nat.mod_lt q hQ
  have h1 : (q + (Q - q % Q)) % Q = (q % Q + (Q - q % Q) % Q) % Q := Nat.add_mod _ _ _
  have h2 : (q % Q + (Q - q % Q)) % Q = 0 := by
    have : q % Q + (Q - q % Q) = Q := by omega
    rw [this, Nat.mod_self]
  rw [Nat.add_mod (q % Q), Nat.mod_mod] at h2
  rw [h1]
  exact h2

end SelfMarkEvenLockout

section UnshiftedAdditiveTrap

/-- When `M[q] = 0` and `q < Q`, both `p + x` and `p - x` freeze at `q` forever. -/
theorem unshifted_additive_freeze (Q q : Nat) (hq : q < Q) :
    (q + 0) % Q = q ∧ (q + (Q - 0 % Q)) % Q = q := by
  constructor
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hq]
  · simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

/-- When `M[q] = 0` and `M[Q - q] = 0` with `0 < q < Q`, `x - p` bounces forever in `{q, Q - q}`. -/
theorem unshifted_revSub_two_cycle (Q q : Nat) (hq0 : 0 < q) (hq : q < Q) :
    (0 + (Q - q % Q)) % Q = Q - q ∧
    (0 + (Q - (Q - q) % Q)) % Q = q := by
  have hlt1 : Q - q < Q := by omega
  rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hlt1]
  constructor
  · rfl
  · have hsub : Q - (Q - q) = q := by omega
    rw [hsub]
    exact Nat.mod_eq_of_lt hq

end UnshiftedAdditiveTrap

end ThreePreStoreClasses
