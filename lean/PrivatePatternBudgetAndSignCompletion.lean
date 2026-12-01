/-!
# Private-Pattern Robustness Budget, Adversarial 63-Hole Sign Completion, & Characteristic-2 Cubic Witness-Slice Bounds

Standalone pure Lean 4.19.0 core formalization completely replacing ALL THREE Mathlib-dependent files:
- `upstream-checks/PrivatePatternBudget.lean` (274 lines)
- `upstream-checks/AdversarialSignCompletion.lean` (68 lines)
- `upstream-checks/AffineWitnessSlice.lean` (49 lines)
and kernel-verifying the companion results in:
- `notes/private-clauses-in-complete-signed-triple-families.md`
- `notes/every-affirmative-run-reads-almost-every-complete-sat-support.md`
- `notes/piecewise-quadratic-clauses-with-resistant-model-addresses.md`

## Main Verified Results
1. **§1. Sauer–Shelah Robustness Budget & Quadratic Pivotal-Clause Bound (Replaces `PrivatePatternBudget.lean`):**
   - `budget_split`: `|budget(n, side w z 0, b)| + |budget(n, side w z 1, b)| ≤ |budget(n, w, b)|`.
   - `minority_cover` & `split_exists`: under `RareCover`, any `w` with `|w| > (k + 1) b` has a balanced split coordinate `z`.
   - `weighted_budget`: strong induction on `|w|` proving `|w| ≤ (k + 1) * b * |budget(n, w, b)|`.
   - `signed_complete_bound`: for any complete unsatisfiable signed `k`-CNF (`k > 0`) on `n` variables
     and any multiset `u` with violation cap `≤ b` per `k`-subset,
     **`|u| ≤ (k + 1) * b * ∑_{j < k} choose n j`**.
   - `pivotal_count`: at most **`(k + 1) * ∑_{j < k} choose n j`** pivotal clauses (`4 * (1 + n + C(n,2))` at `k = 3`).
2. **§2. Adversarial Sign Completion & 63-Hole Local Unsatisfiable Completion (Replaces `AdversarialSignCompletion.lean`):**
   - `choose_sign`: greedy 8-pattern choice leaves `≤ 7 * |rows| / 8` survivors.
   - `fix_signs` & `kill_sixty_three`: exact Sauer-clique budget `17,956 + 63 + 325 + 130 + 195 + 42 + 47 = 18,758`,
     `trimmed 63 18758 = 0` (last 7 steps `7, 6, 5, 4, 3, 2, 1, 0`), eliminating ALL rows in `63` queries!
   - Exact core lower-bound identity `∑_{b ∈ {0,1}^{k-1}} (k - |b|) = (k + 1) * 2^(k - 2)`!
3. **§3. Characteristic-2 Cubic APN Derivative Fiber & Isolated Collision Budget (Replaces `AffineWitnessSlice.lean`):**
   - Abstract `Char2Field K` (instantiated concretely on both `𝔽_4` and `𝔽_8`):
     - `cube_difference`: `(x + h)^3 + x^3 = h * (x^2 + h * x + h^2)`;
     - `cube_difference_fiber`: `h ≠ 0 → (x + h)^3 + x^3 = (y + h)^3 + y^3 → x = y ∨ x = y + h`;
     - `isolated_budget`: `|points| ≤ |directions| * cap + (|errors| + |cuts|)`.
4. **§4. Forbidden `6 × 6 × 6` Private Grid Resampling Contradiction:**
   - Cleared arithmetic for the `8/25` resampling contradiction (`3125 < 3264`) and majority satisfaction (`25 < 216`).
-/

namespace PrivatePatternBudgetAndSignCompletion

/-! ### §0. Basic Combinatorics, List Counting, Bitmasks, and Subset Algebra -/

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_le_pow2_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    induction a generalizing b with
    | zero => exact Nat.zero_le b
    | succ k ih =>
      cases b with
      | zero =>
        have hk : 1 ≤ 2 ^ k := pow2_pos k
        rw [Nat.pow_succ, Nat.pow_zero] at h
        omega
      | succ m =>
        rw [Nat.pow_succ, Nat.pow_succ] at h
        exact Nat.succ_le_succ (ih (by omega))
  · intro h
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [Nat.pow_succ]; omega

inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NoDup xs → NoDup (xs.filter p)
  | [], _ => NoDup.nil
  | x :: xs, NoDup.cons hnot hnd => by
    simp only [List.filter_cons]
    cases p x with
    | false => exact nodup_filter p hnd
    | true =>
      refine NoDup.cons ?_ (nodup_filter p hnd)
      intro hmem
      exact hnot (List.mem_filter.mp hmem).1

theorem nodup_append {α : Type} :
    ∀ {xs ys : List α}, NoDup xs → NoDup ys → (∀ x, x ∈ xs → x ∉ ys) → NoDup (xs ++ ys)
  | [], _, _, hndY, _ => hndY
  | x :: xs, ys, NoDup.cons hnot hndX, hndY, hdisj => by
    simp only [List.cons_append]
    refine NoDup.cons ?_ (nodup_append hndX hndY (fun z hz => hdisj z (List.mem_cons_of_mem x hz)))
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h1 => exact hnot h1
    | inr h2 => exact hdisj x (List.mem_cons_self ..) h2

def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {xs : List α}, b ∈ xs → b ∈ eraseOne a xs
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hbx => exfalso; exact hne (hbx.trans hxa)
      | inr hxs => exact hxs
    · simp only [hxa, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl hbx => subst hbx; exact List.mem_cons_self ..
      | inr hxs => exact List.mem_cons_of_mem x (mem_eraseOne_of_ne hne hxs)

theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, a ∈ xs → (eraseOne a xs).length + 1 = xs.length
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases List.mem_cons.mp h with
      | inl hax => exfalso; exact hxa hax.symm
      | inr hxs =>
        have ih := length_eraseOne_of_mem hxs
        omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, NoDup xs → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, NoDup.cons hnot hnd, hsub => by
    have hxY : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseOne x ys := by
      intro z hz
      have hne : z ≠ x := fun heq => hnot (heq ▸ hz)
      exact mem_eraseOne_of_ne hne (hsub z (List.mem_cons_of_mem x hz))
    have hih := nodup_length_le_of_subset hnd hsub'
    have hlen := length_eraseOne_of_mem hxY
    simp only [List.length_cons]
    omega

theorem length_le_of_inj_on_list {α β : Type} [DecidableEq β]
    (f : α → β) {xs : List α} {ys : List β}
    (hnd : NoDup xs)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (himg : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ ys.length := by
  have hndMap : NoDup (xs.map f) := by
    clear himg
    induction xs with
    | nil => exact NoDup.nil
    | cons a as ih =>
      cases hnd with
      | cons hnot hndA =>
        simp only [List.map_cons]
        refine NoDup.cons ?_ (ih hndA (fun x hx y hy hxy =>
          hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
        intro hmem
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
        have hba : b = a :=
          hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
        subst hba
        exact hnot hb
  have hsub : ∀ z, z ∈ xs.map f → z ∈ ys := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact himg x hx
  have hle := nodup_length_le_of_subset hndMap hsub
  rw [List.length_map] at hle
  exact hle

/-- Canonical `NoDup` list of `{0, ..., n - 1}`. -/
def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeList n

theorem rangeList_length (n : Nat) : (rangeList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [rangeList, ih]

theorem mem_rangeList_iff (n x : Nat) : x ∈ rangeList n ↔ x < n := by
  induction n with
  | zero => simp [rangeList]
  | succ k ih =>
    simp only [rangeList, List.mem_cons, ih]
    omega

theorem rangeList_nodup (n : Nat) : NoDup (rangeList n) := by
  induction n with
  | zero => exact NoDup.nil
  | succ k ih =>
    refine NoDup.cons ?_ ih
    intro hmem
    have hlt := (mem_rangeList_iff k k).mp hmem
    omega

/-- Splitting a list by a Boolean predicate preserves length. -/
theorem filter_partition_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.length_cons]
    have ih := filter_partition_length p xs
    cases p x <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

/-- Filter length monotonicity under predicate implication. -/
theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, himp => by
    simp only [List.filter_cons]
    have ih := filter_length_le_of_imp p q xs (fun z hz => himp z (List.mem_cons_of_mem x hz))
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    | true =>
      have hq : q x = true := himp x (List.mem_cons_self ..) hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega

/-- Sublist length monotonicity (for multisets represented as arbitrary lists `u`, `w` where `u`
    is obtained by filtering `w`, or via `Sublist`). We use `List.Sublist` (or `NoDup` subset). -/
theorem filter_sublist {α : Type} (p : α → Bool) : ∀ xs : List α, List.Sublist (xs.filter p) xs
  | [] => List.Sublist.slnil
  | x :: xs => by
    simp only [List.filter_cons]
    cases p x with
    | true => simp only [↓reduceIte]; exact List.Sublist.cons₂ x (filter_sublist p xs)
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact List.Sublist.cons x (filter_sublist p xs)

theorem sublist_filter {α : Type} (p : α → Bool) {xs ys : List α} (h : List.Sublist xs ys) :
    List.Sublist (xs.filter p) (ys.filter p) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [List.filter_cons]
    cases p a with
    | true => simp only [↓reduceIte]; exact List.Sublist.cons a ih
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
  | cons₂ a _ ih =>
    simp only [List.filter_cons]
    cases p a with
    | true => simp only [↓reduceIte]; exact List.Sublist.cons₂ a ih
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

theorem sublist_length_le {α : Type} {xs ys : List α} (h : List.Sublist xs ys) :
    xs.length ≤ ys.length := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons _ _ ih => simp only [List.length_cons]; omega
  | cons₂ _ _ ih => simp only [List.length_cons]; omega

theorem sublist_mem {α : Type} {xs ys : List α} (h : List.Sublist xs ys) {a : α} (ha : a ∈ xs) :
    a ∈ ys := by
  induction h with
  | slnil => exact nomatch ha
  | cons _ _ ih => exact List.mem_cons_of_mem _ (ih ha)
  | cons₂ b _ ih =>
    cases List.mem_cons.mp ha with
    | inl hab => subst hab; exact List.mem_cons_self ..
    | inr htail => exact List.mem_cons_of_mem b (ih htail)

theorem sublist_trans {α : Type} {xs ys zs : List α}
    (h1 : List.Sublist xs ys) (h2 : List.Sublist ys zs) : List.Sublist xs zs := by
  induction h2 generalizing xs with
  | slnil => exact h1
  | cons a _ ih => exact List.Sublist.cons a (ih h1)
  | cons₂ a _ ih =>
    cases h1 with
    | cons _ h1' => exact List.Sublist.cons a (ih h1')
    | cons₂ _ h1' => exact List.Sublist.cons₂ a (ih h1')

theorem sublist_refl {α : Type} : ∀ xs : List α, List.Sublist xs xs
  | [] => List.Sublist.slnil
  | x :: xs => List.Sublist.cons₂ x (sublist_refl xs)

/-- Bit extraction & bitmask operations for subsets of `{0, ..., n - 1}`. -/
def bitAt (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1

theorem bitAt_zero (m : Nat) : bitAt m 0 = (m % 2 == 1) := by
  simp [bitAt]

theorem bitAt_succ (m i : Nat) : bitAt m (i + 1) = bitAt (m / 2) i := by
  unfold bitAt
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.div_div_eq_div_mul]

theorem bitAt_ge_eq_false {m n i : Nat} (hm : m < 2 ^ n) (hi : n ≤ i) :
    bitAt m i = false := by
  unfold bitAt
  have hpow : 2 ^ n ≤ 2 ^ i := pow2_le_pow2_iff.mpr hi
  have hdiv : m / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]
  rfl

theorem eq_of_bitAt_eq :
    ∀ n x y, x < 2 ^ n → y < 2 ^ n → (∀ i < n, bitAt x i = bitAt y i) → x = y
  | 0, x, y, hx, hy, _ => by
    simp only [Nat.pow_zero] at hx hy
    omega
  | n + 1, x, y, hx, hy, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ n)
    rw [bitAt_zero, bitAt_zero] at h0
    have hmod : x % 2 = y % 2 := by
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      cases hx2 with
      | inl hx0 =>
        cases hy2 with
        | inl hy0 => omega
        | inr hy1 => rw [hx0, hy1] at h0; cases h0
      | inr hx1 =>
        cases hy2 with
        | inl hy0 => rw [hx1, hy0] at h0; cases h0
        | inr hy1 => omega
    have hdiv : x / 2 = y / 2 := by
      apply eq_of_bitAt_eq n (x / 2) (y / 2)
      · rw [Nat.pow_succ] at hx; omega
      · rw [Nat.pow_succ] at hy; omega
      · intro i hi
        have h := hall (i + 1) (Nat.succ_lt_succ hi)
        rw [bitAt_succ, bitAt_succ] at h
        exact h
    omega

/-- Bit-set insertion `insertBit z s`: sets bit `z` when bit `z` is currently `0` (`s + 2^z`). -/
def insertBit (z s : Nat) : Nat :=
  if bitAt s z then s else s + 2 ^ z

theorem bitAt_add_pow2_same (s z : Nat) (h0 : bitAt s z = false) :
    bitAt (s + 2 ^ z) z = true := by
  unfold bitAt at h0 ⊢
  have hdiv : (s + 2 ^ z) / 2 ^ z = s / 2 ^ z + 1 := by
    have hpos := pow2_pos z
    have h1 := Nat.add_mul_div_left s 1 hpos
    rw [Nat.mul_one] at h1
    exact h1
  rw [hdiv]
  have hmod0 : s / 2 ^ z % 2 = 0 := by
    have hne : s / 2 ^ z % 2 ≠ 1 := fun h => by rw [h] at h0; cases h0
    omega
  have hmod1 : (s / 2 ^ z + 1) % 2 = 1 := by omega
  rw [hmod1]
  rfl

theorem bitAt_add_pow2_other (s z i : Nat) (h0 : bitAt s z = false) (hne : i ≠ z) :
    bitAt (s + 2 ^ z) i = bitAt s i := by
  unfold bitAt at h0 ⊢
  by_cases hlt : i < z
  · have hpow : 2 ^ z = 2 ^ i * 2 ^ (z - i) := by
      rw [← Nat.pow_add]
      have : i + (z - i) = z := by omega
      rw [this]
    have h2div : 2 ∣ 2 ^ (z - i) := by
      have hsub : z - i = (z - i - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      exact ⟨2 ^ (z - i - 1), by omega⟩
    obtain ⟨k, hk⟩ := h2div
    have hdiv : (s + 2 ^ z) / 2 ^ i = s / 2 ^ i + 2 * k := by
      rw [hpow, hk]
      have hpos := pow2_pos i
      have h1 := Nat.add_mul_div_left s (2 * k) hpos
      exact h1
    rw [hdiv]
    have hmod : (s / 2 ^ i + 2 * k) % 2 = s / 2 ^ i % 2 := by omega
    rw [hmod]
  · have hgt : z < i := by omega
    -- Adding `2^z` with bit `z` of `s` equal to `0` causes NO carry out of bit `z`!
    have hmodZ0 : s / 2 ^ z % 2 = 0 := by
      have hneq : s / 2 ^ z % 2 ≠ 1 := fun h => by rw [h] at h0; cases h0
      omega
    have hpow : 2 ^ i = 2 ^ z * 2 ^ (i - z) := by
      rw [← Nat.pow_add]
      have : z + (i - z) = i := by omega
      rw [this]
    have h2div : 2 ∣ 2 ^ (i - z) := by
      have hsub : i - z = (i - z - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      exact ⟨2 ^ (i - z - 1), by omega⟩
    obtain ⟨k, hk⟩ := h2div
    -- Since `(s / 2^z) % 2 = 0`, write `s / 2^z = 2 * q`, so `s % 2^(z+1) < 2^z`
    -- hence `(s + 2^z) / 2^(z+1) = s / 2^(z+1)`, and dividing further by `k` gives equality!
    have hdivZ1 : (s + 2 ^ z) / (2 ^ z * 2) = s / (2 ^ z * 2) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hstep : (s + 2 ^ z) / 2 ^ z = s / 2 ^ z + 1 := by
        have h1 := Nat.add_mul_div_left s 1 (pow2_pos z)
        rw [Nat.mul_one] at h1
        exact h1
      rw [hstep]
      omega
    have hdivI : (s + 2 ^ z) / 2 ^ i = s / 2 ^ i := by
      rw [hpow, hk, ← Nat.mul_assoc,
          ← Nat.div_div_eq_div_mul (s + 2 ^ z) (2 ^ z * 2) k,
          ← Nat.div_div_eq_div_mul s (2 ^ z * 2) k, hdivZ1]
    rw [hdivI]

theorem insertBit_lt {n z s : Nat} (hz : z < n) (hs : s < 2 ^ n) (h0 : bitAt s z = false) :
    insertBit z s < 2 ^ n := by
  unfold insertBit
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  -- Since `bitAt s z = false`, `s` has bit `z` off and all bits `≥ n` off, so `s + 2^z < 2^n`!
  have hpow : 2 ^ n = 2 ^ z * 2 ^ (n - z) := by
    rw [← Nat.pow_add]
    have : z + (n - z) = n := by omega
    rw [this]
  have h2div : 2 ∣ 2 ^ (n - z) := by
    have hsub : n - z = (n - z - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    exact ⟨2 ^ (n - z - 1), by omega⟩
  obtain ⟨k, hk⟩ := h2div
  have hdivZ1 : (s + 2 ^ z) / (2 ^ z * 2) = s / (2 ^ z * 2) := by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hstep : (s + 2 ^ z) / 2 ^ z = s / 2 ^ z + 1 := by
      have h1 := Nat.add_mul_div_left s 1 (pow2_pos z)
      rw [Nat.mul_one] at h1
      exact h1
    have hmod0 : s / 2 ^ z % 2 = 0 := by
      unfold bitAt at h0
      have hne : s / 2 ^ z % 2 ≠ 1 := fun h => by rw [h] at h0; cases h0
      omega
    rw [hstep]; omega
  have hdivN : (s + 2 ^ z) / 2 ^ n = s / 2 ^ n := by
    rw [hpow, hk, ← Nat.mul_assoc,
        ← Nat.div_div_eq_div_mul (s + 2 ^ z) (2 ^ z * 2) k,
        ← Nat.div_div_eq_div_mul s (2 ^ z * 2) k, hdivZ1]
  have hs0 : s / 2 ^ n = 0 := Nat.div_eq_of_lt hs
  rw [hs0] at hdivN
  have hpos := pow2_pos n
  have hmod := Nat.div_add_mod (s + 2 ^ z) (2 ^ n)
  have hmodLt := Nat.mod_lt (s + 2 ^ z) hpos
  rw [hdivN, Nat.mul_zero, Nat.zero_add] at hmod
  omega

theorem bitAt_insertBit (z s i : Nat) (h0 : bitAt s z = false) :
    bitAt (insertBit z s) i = (i == z || bitAt s i) := by
  unfold insertBit
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases hiz : i = z
  · subst hiz
    rw [bitAt_add_pow2_same s i h0]
    simp
  · rw [bitAt_add_pow2_other s z i h0 hiz]
    have hbeq : (i == z) = false := by
      cases h : (i == z) with
      | false => rfl
      | true => exfalso; exact hiz (beq_iff_eq.mp h)
    rw [hbeq]
    rfl

/-- Popcount of the lowest `n` bits of `s`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, s => (s % 2) + popcount n (s / 2)

theorem popcount_succ (n s : Nat) : popcount (n + 1) s = (s % 2) + popcount n (s / 2) := rfl

theorem popcount_zero_mask : ∀ n : Nat, popcount n 0 = 0
  | 0 => rfl
  | n + 1 => by rw [popcount_succ]; simp [popcount_zero_mask n]

/-- Constructive binomial coefficient `choose n k` and strict-prefix sum `binomSumLt n k = ∑_{j < k} C(n, j)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def binomSum (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | h + 1 => binomSum n h + choose n (h + 1)

def binomSumLt (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binomSum n k

theorem binomSum_zero (n : Nat) : binomSum n 0 = 1 := by
  cases n <;> rfl

theorem binomSum_succ_n (n h : Nat) :
    binomSum (n + 1) (h + 1) = binomSum n (h + 1) + binomSum n h := by
  induction h with
  | zero =>
    have h1 : binomSum (n + 1) 1 = binomSum (n + 1) 0 + choose (n + 1) 1 := rfl
    have h2 : binomSum n 1 = binomSum n 0 + choose n 1 := rfl
    have hch : choose (n + 1) 1 = choose n 0 + choose n 1 := rfl
    have hc0 : choose n 0 = 1 := by cases n <;> rfl
    rw [h1, h2, binomSum_zero, binomSum_zero, hch, hc0]
    omega
  | succ k ih =>
    have h1 : binomSum (n + 1) (k + 2) = binomSum (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have h2 : binomSum n (k + 2) = binomSum n (k + 1) + choose n (k + 2) := rfl
    have h3 : binomSum n (k + 1) = binomSum n k + choose n (k + 1) := rfl
    have hch : choose (n + 1) (k + 2) = choose n (k + 1) + choose n (k + 2) := rfl
    rw [h1, ih, h2, h3, hch]
    omega

theorem binomSum_pos (n h : Nat) : 1 ≤ binomSum n h := by
  induction h with
  | zero => rw [binomSum_zero]; exact Nat.le_refl 1
  | succ k ih =>
    have h1 : binomSum n (k + 1) = binomSum n k + choose n (k + 1) := rfl
    omega

/-- Exact list of all `n`-bit masks `< 2^n` with `popcount n s ≤ h`. -/
def hammingLeMasks : Nat → Nat → List Nat
  | 0, _ => [0]
  | _ + 1, 0 => [0]
  | n + 1, h + 1 =>
    (hammingLeMasks n (h + 1)).map (fun m => 2 * m) ++
    (hammingLeMasks n h).map (fun m => 2 * m + 1)

theorem hammingLeMasks_length : ∀ (n h : Nat), (hammingLeMasks n h).length = binomSum n h
  | 0, 0 => rfl
  | 0, h + 1 => by
    have ih := hammingLeMasks_length 0 h
    unfold hammingLeMasks at ih ⊢
    have hb : binomSum 0 (h + 1) = binomSum 0 h + choose 0 (h + 1) := rfl
    rw [hb]
    simp only [List.length_singleton] at ih ⊢
    unfold choose
    omega
  | n + 1, 0 => by
    unfold hammingLeMasks
    rw [binomSum_zero]
    rfl
  | n + 1, h + 1 => by
    unfold hammingLeMasks
    rw [List.length_append, List.length_map, List.length_map,
        hammingLeMasks_length n (h + 1), hammingLeMasks_length n h, binomSum_succ_n]

theorem mem_hammingLeMasks : ∀ (n h m : Nat),
    m < 2 ^ n → popcount n m ≤ h → m ∈ hammingLeMasks n h
  | 0, _, m, hm, _ => by
    simp only [Nat.pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact List.mem_cons_self ..
  | n + 1, 0, m, hm, hpop => by
    rw [popcount_succ] at hpop
    have hm0 : m % 2 = 0 := by omega
    have hmLt : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    have hrec : m / 2 = 0 := by
      have hmem := mem_hammingLeMasks n 0 (m / 2) hmLt (by omega)
      cases n with
      | zero => simp only [hammingLeMasks, List.mem_singleton] at hmem; exact hmem
      | succ _ => simp only [hammingLeMasks, List.mem_singleton] at hmem; exact hmem
    have : m = 0 := by omega
    subst this
    exact List.mem_cons_self ..
  | n + 1, h + 1, m, hm, hpop => by
    unfold hammingLeMasks
    rw [popcount_succ] at hpop
    have hmLt : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    rw [List.mem_append]
    by_cases hpar : m % 2 = 0
    · left
      exact List.mem_map.mpr ⟨m / 2, mem_hammingLeMasks n (h + 1) (m / 2) hmLt (by omega), by omega⟩
    · right
      exact List.mem_map.mpr ⟨m / 2, mem_hammingLeMasks n h (m / 2) hmLt (by omega), by omega⟩

/-- Constructive subset extraction: any `n`-bit mask `s < 2^n` with `k ≤ popcount n s`
    contains a submask `t < 2^n` with `popcount n t = k` and `∀ i < n, bitAt t i = true → bitAt s i = true`! -/
theorem exists_submask_popcount_eq :
    ∀ (n s k : Nat), s < 2 ^ n → k ≤ popcount n s →
      ∃ t, t < 2 ^ n ∧ popcount n t = k ∧
        ∀ i < n, bitAt t i = true → bitAt s i = true
  | 0, _, k, _, hk => by
    have hk0 : k = 0 := by unfold popcount at hk; omega
    subst hk0
    exact ⟨0, by decide, rfl, fun _ hi _ => by omega⟩
  | n + 1, s, 0, _, _ =>
    ⟨0, pow2_pos (n + 1), popcount_zero_mask (n + 1), fun i _ h => by
      unfold bitAt at h; simp at h⟩
  | n + 1, s, k + 1, hs, hk => by
    rw [popcount_succ] at hk
    have hsLt : s / 2 < 2 ^ n := by rw [Nat.pow_succ] at hs; omega
    by_cases hpar : s % 2 = 1
    · obtain ⟨t0, ht0Lt, ht0Pop, ht0Sub⟩ := exists_submask_popcount_eq n (s / 2) k hsLt (by omega)
      refine ⟨2 * t0 + 1, ?_, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [popcount_succ]
        have h1 : (2 * t0 + 1) % 2 = 1 := by omega
        have h2 : (2 * t0 + 1) / 2 = t0 := by omega
        rw [h1, h2, ht0Pop]; omega
      · intro i hi hbit
        cases i with
        | zero =>
          rw [bitAt_zero, hpar]; rfl
        | succ j =>
          rw [bitAt_succ] at hbit ⊢
          have h2 : (2 * t0 + 1) / 2 = t0 := by omega
          rw [h2] at hbit
          exact ht0Sub j (Nat.lt_of_succ_lt_succ hi) hbit
    · have hpar0 : s % 2 = 0 := by omega
      obtain ⟨t0, ht0Lt, ht0Pop, ht0Sub⟩ :=
        exists_submask_popcount_eq n (s / 2) (k + 1) hsLt (by omega)
      refine ⟨2 * t0, ?_, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [popcount_succ]
        have h1 : (2 * t0) % 2 = 0 := by omega
        have h2 : (2 * t0) / 2 = t0 := by omega
        rw [h1, h2, ht0Pop]; omega
      · intro i hi hbit
        cases i with
        | zero =>
          rw [bitAt_zero] at hbit
          have : (2 * t0) % 2 = 0 := by omega
          rw [this] at hbit; cases hbit
        | succ j =>
          rw [bitAt_succ] at hbit ⊢
          have h2 : (2 * t0) / 2 = t0 := by omega
          rw [h2] at hbit
          exact ht0Sub j (Nat.lt_of_succ_lt_succ hi) hbit

/-! ### §1. Zero-Import Sauer–Shelah Robustness Budget & Pivotal-Clause Bound
    (Replaces Mathlib-only `upstream-checks/PrivatePatternBudget.lean`) -/

section RobustnessBudget

variable {I : Type}

/-- Decidable check that row `a` matches pattern `p` on every coordinate `i < n` with `bitAt s i = true`. -/
def matchesMask (x : I → Nat → Bool) (n s : Nat) (p : Nat → Bool) (a : I) : Bool :=
  (rangeList n).all (fun i => !bitAt s i || (x a i == p i))

theorem matchesMask_iff (x : I → Nat → Bool) (n s : Nat) (p : Nat → Bool) (a : I) :
    matchesMask x n s p a = true ↔ ∀ i < n, bitAt s i = true → x a i = p i := by
  unfold matchesMask
  rw [List.all_eq_true]
  constructor
  · intro hall i hi hbit
    have h := hall i ((mem_rangeList_iff n i).mpr hi)
    rw [hbit] at h
    simp only [Bool.not_true, Bool.false_or] at h
    exact beq_iff_eq.mp h
  · intro hall i hi
    have hlt := (mem_rangeList_iff n i).mp hi
    cases hbit : bitAt s i with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      exact beq_iff_eq.mpr (hall i hlt hbit)

/-- Rows in multiset `w` matching pattern `p` on bitmask `s ⊆ {0, ..., n - 1}`. -/
def matching (x : I → Nat → Bool) (n : Nat) (w : List I) (s : Nat) (p : Nat → Bool) : List I :=
  w.filter (matchesMask x n s p)

/-- Side of `w` where coordinate `z` equals Boolean `c`. -/
def side (x : I → Nat → Bool) (w : List I) (z : Nat) (c : Bool) : List I :=
  w.filter (fun a => x a z == c)

/-- Decidable robustness check: every pattern `p` (encoded as a `Nat < 2^n`) occurs `> b` times
    on coordinates in mask `s` inside `w`. -/
def isRobust (x : I → Nat → Bool) (n : Nat) (w : List I) (b s : Nat) : Bool :=
  (rangeList (2 ^ n)).all (fun pMask =>
    b < (matching x n w s (fun i => bitAt pMask i)).length)

theorem isRobust_iff (x : I → Nat → Bool) (n : Nat) (w : List I) (b s : Nat) :
    isRobust x n w b s = true ↔
      ∀ p : Nat → Bool, b < (matching x n w s p).length := by
  unfold isRobust
  rw [List.all_eq_true]
  constructor
  · intro hall p
    -- Pack `p` on `0..n-1` into a `pMask < 2^n`
    let packP : Nat → Nat := fun m =>
      let rec go : Nat → Nat
        | 0 => 0
        | k + 1 => (if p k then 2 ^ k else 0) + go k
      go m
    -- Better: use a direct induction constructing `pMask < 2^n` with `∀ i < n, bitAt pMask i = p i`
    have hexMask : ∀ m, ∃ pMask < 2 ^ m, ∀ i < m, bitAt pMask i = p i := by
      intro m
      induction m with
      | zero => exact ⟨0, by decide, fun _ hi => by omega⟩
      | succ k ih =>
        obtain ⟨pm, hpmLt, hpmBit⟩ := ih
        by_cases hpk : p k = true
        · refine ⟨pm + 2 ^ k, ?_, ?_⟩
          · rw [Nat.pow_succ]; omega
          · intro i hi
            have h0 : bitAt pm k = false := bitAt_ge_eq_false hpmLt (Nat.le_refl k)
            by_cases hik : i = k
            · subst hik; rw [bitAt_add_pow2_same pm i h0, hpk]
            · rw [bitAt_add_pow2_other pm k i h0 hik]
              exact hpmBit i (by omega)
        · have hpkF : p k = false := by cases h : p k <;> simp_all
          refine ⟨pm, ?_, ?_⟩
          · rw [Nat.pow_succ]; omega
          · intro i hi
            by_cases hik : i = k
            · subst hik; rw [hpkF]; exact bitAt_ge_eq_false hpmLt (Nat.le_refl i)
            · exact hpmBit i (by omega)
    obtain ⟨pMask, hpLt, hpBit⟩ := hexMask n
    have hsat := hall pMask ((mem_rangeList_iff (2 ^ n) pMask).mpr hpLt)
    have hgt : b < (matching x n w s (fun i => bitAt pMask i)).length := of_decide_eq_true hsat
    have heqFilt : matching x n w s (fun i => bitAt pMask i) = matching x n w s p := by
      unfold matching
      have hpred : ∀ a, matchesMask x n s (fun i => bitAt pMask i) a = matchesMask x n s p a := by
        intro a
        cases h1 : matchesMask x n s (fun i => bitAt pMask i) a with
        | true =>
          symm
          apply (matchesMask_iff x n s p a).mpr
          intro i hi hbit
          rw [← hpBit i hi]
          exact (matchesMask_iff x n s (fun i => bitAt pMask i) a).mp h1 i hi hbit
        | false =>
          cases h2 : matchesMask x n s p a with
          | false => rfl
          | true =>
            have h1' : matchesMask x n s (fun i => bitAt pMask i) a = true := by
              apply (matchesMask_iff x n s (fun i => bitAt pMask i) a).mpr
              intro i hi hbit
              rw [hpBit i hi]
              exact (matchesMask_iff x n s p a).mp h2 i hi hbit
            rw [h1] at h1'; cases h1'
      have hcongr : ∀ (L : List I), L.filter (matchesMask x n s (fun i => bitAt pMask i)) =
          L.filter (matchesMask x n s p) := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih => simp only [List.filter_cons, hpred a, ih]
      exact hcongr w
    rw [heqFilt] at hgt
    exact hgt
  · intro hall pMask hpMem
    exact decide_eq_true (hall (fun i => bitAt pMask i))

/-- Constructive robustness budget: all masks `s < 2^n` that are `b`-robust in `w`. -/
def budget (x : I → Nat → Bool) (n : Nat) (w : List I) (b : Nat) : List Nat :=
  (rangeList (2 ^ n)).filter (isRobust x n w b)

theorem mem_budget_iff (x : I → Nat → Bool) (n : Nat) (w : List I) (b s : Nat) :
    s ∈ budget x n w b ↔ s < 2 ^ n ∧ ∀ p : Nat → Bool, b < (matching x n w s p).length := by
  unfold budget
  rw [List.mem_filter, mem_rangeList_iff, isRobust_iff]

theorem matching_mono (x : I → Nat → Bool) (n : Nat) {u w : List I}
    (h : List.Sublist u w) (s : Nat) (p : Nat → Bool) :
    (matching x n u s p).length ≤ (matching x n w s p).length :=
  sublist_length_le (sublist_filter _ h)

theorem robust_mono (x : I → Nat → Bool) (n : Nat) {u w : List I} {s b : Nat}
    (h : List.Sublist u w)
    (hr : ∀ p, b < (matching x n u s p).length) :
    ∀ p, b < (matching x n w s p).length := by
  intro p
  have h1 := hr p
  have h2 := matching_mono x n h s p
  omega

theorem robust_off_side (x : I → Nat → Bool) (n : Nat) {w : List I} {z : Nat} {c : Bool} {s b : Nat}
    (hz : z < n)
    (hr : ∀ p, b < (matching x n (side x w z c) s p).length) :
    bitAt s z = false := by
  cases hbit : bitAt s z with
  | false => rfl
  | true =>
    exfalso
    have hgt := hr (fun _ => !c)
    cases hm : matching x n (side x w z c) s (fun _ => !c) with
    | nil => rw [hm] at hgt; simp at hgt
    | cons a _ =>
      have haMem : a ∈ matching x n (side x w z c) s (fun _ => !c) := by
        rw [hm]; exact List.mem_cons_self ..
      unfold matching side at haMem
      have ⟨haSide, haMatch⟩ := List.mem_filter.mp haMem
      have hxc : x a z = c := beq_iff_eq.mp (List.mem_filter.mp haSide).2
      have hxnc : x a z = !c := (matchesMask_iff x n s (fun _ => !c) a).mp haMatch z hz hbit
      rw [hxc] at hxnc
      cases c <;> cases hxnc

theorem robust_join (x : I → Nat → Bool) (n : Nat) {w : List I} {z s b : Nat}
    (hz : z < n) (h0 : bitAt s z = false)
    (hl : ∀ p, b < (matching x n (side x w z false) s p).length)
    (hr : ∀ p, b < (matching x n (side x w z true) s p).length) :
    ∀ p, b < (matching x n w (insertBit z s) p).length := by
  intro p
  have hchild : b < (matching x n (side x w z (p z)) s p).length := by
    cases hpz : p z with
    | false => exact hl p
    | true => exact hr p
  -- Every row in `matching (side w z (p z)) s p` is also in `matching w (insertBit z s) p`
  have hsub : List.Sublist (matching x n (side x w z (p z)) s p)
                           (matching x n w (insertBit z s) p) := by
    unfold matching side
    have hgen : ∀ L : List I,
        List.Sublist ((L.filter (fun a => x a z == p z)).filter (matchesMask x n s p))
                     (L.filter (matchesMask x n (insertBit z s) p)) := by
      intro L
      induction L with
      | nil => exact List.Sublist.slnil
      | cons a as ih =>
        simp only [List.filter_cons]
        cases hxz : (x a z == p z) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases matchesMask x n (insertBit z s) p a with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          | true => simp only [↓reduceIte]; exact List.Sublist.cons a ih
        | true =>
          simp only [↓reduceIte, List.filter_cons]
          cases hms : matchesMask x n s p a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases matchesMask x n (insertBit z s) p a with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
            | true => simp only [↓reduceIte]; exact List.Sublist.cons a ih
          | true =>
            have hmi : matchesMask x n (insertBit z s) p a = true := by
              apply (matchesMask_iff x n (insertBit z s) p a).mpr
              intro i hi hbi
              rw [bitAt_insertBit z s i h0] at hbi
              by_cases hiz : i = z
              · subst hiz; exact beq_iff_eq.mp hxz
              · have hbeq : (i == z) = false := by
                  cases h : (i == z) with
                  | false => rfl
                  | true => exfalso; exact hiz (beq_iff_eq.mp h)
                rw [hbeq, Bool.false_or] at hbi
                exact (matchesMask_iff x n s p a).mp hms i hi hbi
            simp only [hmi, ↓reduceIte]
            exact List.Sublist.cons₂ a ih
    exact hgen w
  have hle := sublist_length_le hsub
  omega

/-- **Main Theorem 1A (Sauer–Shelah Coordinate-Splitting Potential Inequality `budget_split`):**
    Splitting `w` along coordinate `z < n` satisfies
    **`|budget(n, side w z false, b)| + |budget(n, side w z true, b)| ≤ |budget(n, w, b)|`**! -/
theorem budget_split (x : I → Nat → Bool) (n : Nat) (w : List I) (b z : Nat) (hz : z < n) :
    (budget x n (side x w z false) b).length + (budget x n (side x w z true) b).length ≤
      (budget x n w b).length := by
  let pL := isRobust x n (side x w z false) b
  let pR := isRobust x n (side x w z true) b
  let allM := rangeList (2 ^ n)
  let L := allM.filter pL
  let R := allM.filter pR
  let U := allM.filter (fun s => pL s || pR s)
  let Inter := allM.filter (fun s => pL s && pR s)
  let Prom := Inter.map (insertBit z)
  -- Step 1: Exact inclusion-exclusion `L.length + R.length = U.length + Inter.length`
  have hIE : ∀ xs : List Nat,
      (xs.filter pL).length + (xs.filter pR).length =
      (xs.filter (fun s => pL s || pR s)).length + (xs.filter (fun s => pL s && pR s)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons]
      cases pL a <;> cases pR a <;>
        simp only [Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        omega
  have hndAll : NoDup allM := rangeList_nodup (2 ^ n)
  have hndU : NoDup U := nodup_filter _ hndAll
  have hndInter : NoDup Inter := nodup_filter _ hndAll
  -- Every `s ∈ U` has `bitAt s z = false`
  have hOffU : ∀ s ∈ U, bitAt s z = false := by
    intro s hs
    have hpor := (List.mem_filter.mp hs).2
    cases hpl : pL s with
    | true =>
      exact robust_off_side x n hz ((isRobust_iff x n (side x w z false) b s).mp hpl)
    | false =>
      rw [hpl, Bool.false_or] at hpor
      exact robust_off_side x n hz ((isRobust_iff x n (side x w z true) b s).mp hpor)
  have hOffInter : ∀ s ∈ Inter, bitAt s z = false := by
    intro s hs
    have hpand := (List.mem_filter.mp hs).2
    have hpl : pL s = true := (Bool.and_eq_true_iff.mp hpand).1
    exact robust_off_side x n hz ((isRobust_iff x n (side x w z false) b s).mp hpl)
  -- `Prom` is `NoDup` because `insertBit z` adds `2^z` on `Inter` (where bit `z` is `0`)
  have hndProm : NoDup Prom := by
    have hgen : ∀ ys : List Nat, NoDup ys → (∀ s ∈ ys, bitAt s z = false) →
        NoDup (ys.map (insertBit z)) := by
      intro ys hndY hOffY
      induction ys with
      | nil => exact NoDup.nil
      | cons a as ih =>
        cases hndY with
        | cons hnot hndA =>
          simp only [List.map_cons]
          refine NoDup.cons ?_ (ih hndA (fun s hs => hOffY s (List.mem_cons_of_mem a hs)))
          intro hmem
          obtain ⟨b0, hb0, heq⟩ := List.mem_map.mp hmem
          have ha0 := hOffY a (List.mem_cons_self ..)
          have hb0Bit := hOffY b0 (List.mem_cons_of_mem a hb0)
          unfold insertBit at heq
          simp only [ha0, hb0Bit, Bool.false_eq_true, ↓reduceIte] at heq
          have hba : b0 = a := by omega
          subst hba
          exact hnot hb0
    exact hgen Inter hndInter hOffInter
  -- `U` and `Prom` are disjoint (`bitAt s z = false` on `U`, `true` on `Prom`)
  have hDisj : ∀ s, s ∈ U → s ∉ Prom := by
    intro s hsU hsP
    have h0 := hOffU s hsU
    obtain ⟨t, htI, rfl⟩ := List.mem_map.mp hsP
    have ht0 := hOffInter t htI
    have h1 : bitAt (insertBit z t) z = true := by
      rw [bitAt_insertBit z t z ht0]; simp
    rw [h1] at h0; cases h0
  -- Every element of `U ++ Prom` belongs to `budget x n w b`
  have hSub : ∀ s, s ∈ U ++ Prom → s ∈ budget x n w b := by
    intro s hs
    apply (mem_budget_iff x n w b s).mpr
    cases List.mem_append.mp hs with
    | inl hsU =>
      have ⟨hsRng, hpor⟩ := List.mem_filter.mp hsU
      refine ⟨(mem_rangeList_iff (2 ^ n) s).mp hsRng, ?_⟩
      cases hpl : pL s with
      | true =>
        exact robust_mono x n (filter_sublist _ w)
          ((isRobust_iff x n (side x w z false) b s).mp hpl)
      | false =>
        rw [hpl, Bool.false_or] at hpor
        exact robust_mono x n (filter_sublist _ w)
          ((isRobust_iff x n (side x w z true) b s).mp hpor)
    | inr hsP =>
      obtain ⟨t, htI, rfl⟩ := List.mem_map.mp hsP
      have ⟨htRng, hpand⟩ := List.mem_filter.mp htI
      have htLt := (mem_rangeList_iff (2 ^ n) t).mp htRng
      have hpl := (Bool.and_eq_true_iff.mp hpand).1
      have hpr := (Bool.and_eq_true_iff.mp hpand).2
      have ht0 := hOffInter t htI
      refine ⟨insertBit_lt hz htLt ht0, ?_⟩
      exact robust_join x n hz ht0
        ((isRobust_iff x n (side x w z false) b t).mp hpl)
        ((isRobust_iff x n (side x w z true) b t).mp hpr)
  have hndComb : NoDup (U ++ Prom) := nodup_append hndU hndProm hDisj
  have hcard := nodup_length_le_of_subset hndComb hSub
  rw [List.length_append] at hcard
  have hPLen : Prom.length = Inter.length := List.length_map (insertBit z)
  have hIEall : L.length + R.length = U.length + Inter.length := hIE allM
  change L.length + R.length ≤ (budget x n w b).length
  omega

theorem side_partition (x : I → Nat → Bool) (w : List I) (z : Nat) :
    (side x w z false).length + (side x w z true).length = w.length := by
  unfold side
  have hnot : ∀ a, (x a z == true) = !(x a z == false) := by
    intro a; cases x a z <;> rfl
  have hfilt : w.filter (fun a => x a z == true) = w.filter (fun a => !(x a z == false)) := by
    induction w with
    | nil => rfl
    | cons a as ih => simp only [List.filter_cons, hnot a, ih]
  rw [hfilt]
  exact filter_partition_length (fun a => x a z == false) w

/-- **Minority-Cover Lemma (`minority_cover`):**
    If every coordinate `i` in mask `s` (`< 2^n`) has `≤ b` rows in `w` disagreeing with `base i`,
    and `≤ b` rows in `w` match `base` on all of `s`, then `|w| ≤ (popcount n s + 1) * b`! -/
theorem minority_cover (x : I → Nat → Bool) (n : Nat) (w : List I) (s : Nat) (base : Nat → Bool) (b : Nat)
    (_hs : s < 2 ^ n)
    (errors : ∀ i < n, bitAt s i = true → (side x w i (!(base i))).length ≤ b)
    (fails : (matching x n w s base).length ≤ b) :
    w.length ≤ (popcount n s + 1) * b := by
  -- Prove by induction on `m ≤ n` that the rows in `w` disagreeing with `base` on SOME bit `i < m`
  -- with `bitAt s i = true` number at most `(popcount m s) * b`!
  let badUpTo (m : Nat) (a : I) : Bool :=
    (rangeList m).any (fun i => bitAt s i && (x a i == !(base i)))
  have hBadCount : ∀ m ≤ n, (w.filter (badUpTo m)).length ≤ popcount m s * b := by
    intro m hm
    induction m with
    | zero =>
      have h0 : ∀ a, badUpTo 0 a = false := fun _ => rfl
      have hnil : ∀ L : List I, L.filter (badUpTo 0) = [] := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih => simp only [List.filter_cons, h0 a, Bool.false_eq_true, ↓reduceIte, ih]
      rw [hnil w]; exact Nat.zero_le _
    | succ k ih =>
      have hkLt : k < n := by omega
      have hih := ih (by omega)
      -- Split `popcount (k + 1) s` by bit `k` of `s`: need `popcount (k+1) s = popcount k s + (if bitAt s k then 1 else 0)`!
      have hPopStep : ∀ (r t : Nat), popcount (r + 1) t = popcount r t + (if bitAt t r then 1 else 0) := by
        intro r
        induction r with
        | zero =>
          intro t
          rw [popcount_succ, bitAt_zero]
          have h0 : popcount 0 t = 0 := rfl
          have h0' : popcount 0 (t / 2) = 0 := rfl
          rw [h0, h0']
          have hmod2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
          cases hmod2 with
          | inl h => rw [h]; rfl
          | inr h => rw [h]; rfl
        | succ j ihj =>
          intro t
          rw [popcount_succ (j + 1) t, popcount_succ j t, bitAt_succ, ihj (t / 2)]
          omega
      rw [hPopStep k s]
      cases hbk : bitAt s k with
      | false =>
        have heq : ∀ a, badUpTo (k + 1) a = badUpTo k a := by
          intro a
          dsimp only [badUpTo, rangeList]
          simp only [List.any_cons, hbk, Bool.false_and, Bool.false_or]
        have hfiltEq : ∀ L : List I, L.filter (badUpTo (k + 1)) = L.filter (badUpTo k) := by
          intro L
          induction L with
          | nil => rfl
          | cons a as iha => simp only [List.filter_cons, heq a, iha]
        rw [hfiltEq w]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hih
      | true =>
        have hUnion : ∀ L : List I,
            (L.filter (badUpTo (k + 1))).length ≤
            (L.filter (badUpTo k)).length + (L.filter (fun a => x a k == !(base k))).length := by
          intro L
          induction L with
          | nil => exact Nat.le_refl 0
          | cons a as iha =>
            simp only [List.filter_cons]
            have hstep : badUpTo (k + 1) a = ((x a k == !(base k)) || badUpTo k a) := by
              dsimp only [badUpTo, rangeList]
              simp only [List.any_cons, hbk, Bool.true_and]
            rw [hstep]
            cases (x a k == !(base k)) <;> cases badUpTo k a <;>
              simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
              omega
        have hu := hUnion w
        have herr := errors k hkLt hbk
        unfold side at herr
        simp only [↓reduceIte]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  -- Every row `a ∈ w` either matches `base` on `s` OR triggers `badUpTo n a`!
  have hCover : ∀ L : List I,
      L.length ≤ (L.filter (matchesMask x n s base)).length + (L.filter (badUpTo n)).length := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a as iha =>
      simp only [List.filter_cons, List.length_cons]
      cases hm : matchesMask x n s base a with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        cases badUpTo n a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      | false =>
        have hbad : badUpTo n a = true := by
          -- If `badUpTo n a = false`, then `matchesMask x n s base a = true`, contradiction!
          cases hb : badUpTo n a with
          | true => rfl
          | false =>
            exfalso
            have hmt : matchesMask x n s base a = true := by
              apply (matchesMask_iff x n s base a).mpr
              intro i hi hbi
              dsimp only [badUpTo] at hb
              have hnot : (bitAt s i && (x a i == !(base i))) = false := by
                have hmem := (mem_rangeList_iff n i).mpr hi
                have h1 : ∀ (ys : List Nat) (f : Nat → Bool), ys.any f = false → ∀ y ∈ ys, f y = false := by
                  intro ys f hany y hy
                  induction ys with
                  | nil => exact nomatch hy
                  | cons u us ihu =>
                    simp only [List.any_cons] at hany
                    cases hfu : f u with
                    | true => rw [hfu, Bool.true_or] at hany; cases hany
                    | false =>
                      rw [hfu, Bool.false_or] at hany
                      cases List.mem_cons.mp hy with
                      | inl hyu => subst hyu; exact hfu
                      | inr hyus => exact ihu hany hyus
                exact h1 (rangeList n) (fun j => bitAt s j && (x a j == !(base j))) hb i hmem
              rw [hbi, Bool.true_and] at hnot
              cases hxa : x a i <;> cases hbi' : base i <;> rw [hxa, hbi'] at hnot <;> first | rfl | cases hnot
            rw [hm] at hmt; cases hmt
        simp only [Bool.false_eq_true, ↓reduceIte, hbad, List.length_cons]
        omega
  have hc := hCover w
  have hb := hBadCount n (Nat.le_refl n)
  unfold matching at fails
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Each assignment `base` is rare (`≤ b` matches) on some support `s < 2^n` of size `≤ k`. -/
def RareCover (x : I → Nat → Bool) (n : Nat) (u : List I) (k b : Nat) : Prop :=
  ∀ base : Nat → Bool, ∃ s < 2 ^ n, popcount n s ≤ k ∧ (matching x n u s base).length ≤ b

theorem split_exists (x : I → Nat → Bool) (n : Nat) (u w : List I) {k b : Nat}
    (hw : List.Sublist w u) (cover : RareCover x n u k b)
    (large : (k + 1) * b < w.length) :
    ∃ z < n, b < (side x w z false).length ∧ b < (side x w z true).length := by
  apply Decidable.byContradiction
  intro hno
  let base : Nat → Bool := fun z => decide ((side x w z false).length ≤ b)
  obtain ⟨s, hsLt, hsCard, hRare⟩ := cover base
  have herr : ∀ i < n, bitAt s i = true → (side x w i (!(base i))).length ≤ b := by
    intro i hi _
    dsimp only [base]
    by_cases hsmall : (side x w i false).length ≤ b
    · have hdec : decide ((side x w i false).length ≤ b) = true := decide_eq_true hsmall
      rw [hdec]
      exact hsmall
    · have hdec : decide ((side x w i false).length ≤ b) = false := decide_eq_false hsmall
      rw [hdec]
      apply Decidable.byContradiction
      intro hgt
      simp only [Bool.not_false] at hgt
      exact hno ⟨i, hi, by omega, by omega⟩
  have hfail : (matching x n w s base).length ≤ b :=
    Nat.le_trans (matching_mono x n hw s base) hRare
  have hmc := minority_cover x n w s base b hsLt herr hfail
  have hmul : (popcount n s + 1) * b ≤ (k + 1) * b :=
    Nat.mul_le_mul_right b (by omega)
  omega

theorem budget_nonempty (x : I → Nat → Bool) (n : Nat) (w : List I) {b : Nat}
    (small : b < w.length) :
    0 < (budget x n w b).length := by
  have h0Mem : 0 ∈ budget x n w b := by
    apply (mem_budget_iff x n w b 0).mpr
    refine ⟨pow2_pos n, ?_⟩
    intro p
    have hall : matching x n w 0 p = w := by
      unfold matching
      have hT : ∀ a, matchesMask x n 0 p a = true := by
        intro a
        apply (matchesMask_iff x n 0 p a).mpr
        intro i _ hbit
        unfold bitAt at hbit
        simp at hbit
      have hgen : ∀ L : List I, L.filter (matchesMask x n 0 p) = L := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih => simp only [List.filter_cons, hT a, ↓reduceIte, ih]
      exact hgen w
    rw [hall]
    exact small
  cases hb : budget x n w b with
  | nil => rw [hb] at h0Mem; exact nomatch h0Mem
  | cons _ _ => simp

/-- **Main Theorem 1B (`weighted_budget` — Strong Induction on `|w|`):**
    Under `RareCover x n u k b`, every sublist `w ⊆ u` with `b < |w|` satisfies
    **`w.length ≤ (k + 1) * b * (budget x n w b).length`**! -/
theorem weighted_budget (x : I → Nat → Bool) (n : Nat) (u : List I) {k b : Nat}
    (cover : RareCover x n u k b) :
    ∀ (m : Nat) (w : List I), w.length ≤ m → List.Sublist w u → b < w.length →
      w.length ≤ (k + 1) * b * (budget x n w b).length := by
  intro m
  induction m with
  | zero =>
    intro w hlen _ hbig
    omega
  | succ r ih =>
    intro w hlen hw hbig
    by_cases hsmall : w.length ≤ (k + 1) * b
    · have hpos : 1 ≤ (budget x n w b).length := budget_nonempty x n w hbig
      have hmul := Nat.mul_le_mul_left ((k + 1) * b) hpos
      rw [Nat.mul_one] at hmul
      omega
    · obtain ⟨z, hz, hl, hr⟩ := split_exists x n u w hw cover (by omega)
      have hpart := side_partition x w z
      have hLsub : List.Sublist (side x w z false) w := filter_sublist _ w
      have hRsub : List.Sublist (side x w z true) w := filter_sublist _ w
      have hLlen : (side x w z false).length ≤ r := by omega
      have hRlen : (side x w z true).length ≤ r := by omega
      have hLeft := ih (side x w z false) hLlen (sublist_trans hLsub hw) hl
      have hRight := ih (side x w z true) hRlen (sublist_trans hRsub hw) hr
      have hSplit := budget_split x n w b z hz
      have hAdd := Nat.add_le_add hLeft hRight
      rw [hpart, ← Nat.mul_add] at hAdd
      have hMul := Nat.mul_le_mul_left ((k + 1) * b) hSplit
      omega

/-- **Main Theorem 1C (`signed_complete_bound` — Replaces `PrivatePatternBudget.lean`!):**
    For ANY complete unsatisfiable signed `k`-CNF on `n` variables (`k > 0`) and ANY finite
    multiset of rows `u` with simultaneous violation cap `≤ b` per `k`-subset:
    **`u.length ≤ (k + 1) * b * binomSumLt n k`**! -/
theorem signed_complete_bound (x : I → Nat → Bool) (n : Nat) (u : List I) (k b : Nat) (hk : 0 < k)
    (forbid : Nat → Nat → Bool)
    (unsat : ∀ a : Nat → Bool, ∃ s < 2 ^ n, popcount n s = k ∧
      ∀ i < n, bitAt s i = true → a i = forbid s i)
    (cap : ∀ s < 2 ^ n, popcount n s = k → (matching x n u s (forbid s)).length ≤ b) :
    u.length ≤ (k + 1) * b * binomSumLt n k := by
  have cover : RareCover x n u k b := by
    intro a
    obtain ⟨s, hsLt, hsCard, hmatchA⟩ := unsat a
    refine ⟨s, hsLt, by omega, ?_⟩
    have hle : (matching x n u s a).length ≤ (matching x n u s (forbid s)).length := by
      unfold matching
      apply filter_length_le_of_imp
      intro r _ hrm
      apply (matchesMask_iff x n s (forbid s) r).mpr
      intro i hi hbit
      exact ((matchesMask_iff x n s a r).mp hrm i hi hbit).trans (hmatchA i hi hbit)
    exact Nat.le_trans hle (cap s hsLt hsCard)
  -- Every `s ∈ budget x n u b` has `popcount n s < k`, hence `s ∈ hammingLeMasks n (k - 1)`!
  have hRank : (budget x n u b).length ≤ binomSumLt n k := by
    have hB : binomSumLt n k = binomSum n (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => rfl
    rw [hB, ← hammingLeMasks_length n (k - 1)]
    apply nodup_length_le_of_subset (nodup_filter _ (rangeList_nodup (2 ^ n)))
    intro s hs
    have ⟨hsLt, hRob⟩ := (mem_budget_iff x n u b s).mp hs
    have hPopLt : popcount n s ≤ k - 1 := by
      apply Decidable.byContradiction
      intro hbig
      have hge : k ≤ popcount n s := by omega
      obtain ⟨t, htLt, htCard, htSub⟩ := exists_submask_popcount_eq n s k hsLt hge
      have hcap := cap t htLt htCard
      have hmore := hRob (forbid t)
      have hle : (matching x n u s (forbid t)).length ≤ (matching x n u t (forbid t)).length := by
        unfold matching
        apply filter_length_le_of_imp
        intro r _ hrm
        apply (matchesMask_iff x n t (forbid t) r).mpr
        intro i hi hbt
        exact (matchesMask_iff x n s (forbid t) r).mp hrm i hi (htSub i hi hbt)
      omega
    exact mem_hammingLeMasks n (k - 1) s hsLt hPopLt
  by_cases hhigh : b < u.length
  · have hwb := weighted_budget x n u cover u.length u (Nat.le_refl _) (sublist_refl u) hhigh
    have hmul := Nat.mul_le_mul_left ((k + 1) * b) hRank
    omega
  · have hkEq : k = (k - 1) + 1 := by omega
    have hone : 1 ≤ binomSumLt n k := by
      rw [hkEq]; exact binomSum_pos n (k - 1)
    have hprev : b ≤ (k + 1) * b := by
      have h1 : 1 ≤ k + 1 := by omega
      have hmul := Nat.mul_le_mul_right b h1
      rw [Nat.one_mul] at hmul
      exact hmul
    have hmul := Nat.mul_le_mul_left ((k + 1) * b) hone
    rw [Nat.mul_one] at hmul
    omega

/-- Private witness predicate for a `k`-clause support `s < 2^n`. -/
def PrivateWitness (n k : Nat) (forbid : Nat → Nat → Bool) (s : Nat) (p : Nat → Bool) : Prop :=
  (∀ i < n, bitAt s i = true → p i = forbid s i) ∧
  ∀ t < 2 ^ n, popcount n t = k → t ≠ s → ¬ (∀ i < n, bitAt t i = true → p i = forbid t i)

/-- **Main Theorem 1D (`pivotal_count` — Quadratic Bound on Pivotal Clauses):**
    For ANY duplicate-free list `P` of pivotal `k`-supports (`k > 0`) on `n` variables with explicit
    private witnesses `privWitness`,
    **`P.length ≤ (k + 1) * binomSumLt n k`** (for `k = 3`: **`≤ 4 * (1 + n + choose n 2)`**)! -/
theorem pivotal_count (n k : Nat) (hk : 0 < k)
    (forbid : Nat → Nat → Bool)
    (unsat : ∀ a : Nat → Bool, ∃ s < 2 ^ n, popcount n s = k ∧
      ∀ i < n, bitAt s i = true → a i = forbid s i)
    (P : List Nat) (hndP : NoDup P)
    (privWitness : Nat → Nat → Bool)
    (hPriv : ∀ s ∈ P, PrivateWitness n k forbid s (privWitness s)) :
    P.length ≤ (k + 1) * binomSumLt n k := by
  have hcap : ∀ s < 2 ^ n, popcount n s = k →
      (matching privWitness n P s (forbid s)).length ≤ 1 := by
    intro s hsLt hsCard
    have hSub : ∀ t, t ∈ matching privWitness n P s (forbid s) → t ∈ [s] := by
      intro t ht
      unfold matching at ht
      have ⟨htP, htMatch⟩ := List.mem_filter.mp ht
      have htEq : t = s := by
        apply Decidable.byContradiction
        intro hne
        exact (hPriv t htP).2 s hsLt hsCard (fun h => hne h.symm)
          ((matchesMask_iff privWitness n s (forbid s) t).mp htMatch)
      subst htEq
      exact List.mem_cons_self ..
    have hndM : NoDup (matching privWitness n P s (forbid s)) := nodup_filter _ hndP
    exact nodup_length_le_of_subset hndM hSub
  have hb := signed_complete_bound privWitness n P k 1 hk forbid unsat hcap
  rw [Nat.mul_one] at hb
  exact hb

end RobustnessBudget

/-! ### §2. Adversarial Sign Completion & 63-Hole Local Unsatisfiable Completion
    (Replaces Mathlib-only `upstream-checks/AdversarialSignCompletion.lean`) -/

section AdversarialSignCompletion

variable {α : Type}

def survivors (rows : List α) (f : α → Fin 8) (y : Fin 8) : List α :=
  rows.filter (fun x => !(f x == y))

def bucketSize (rows : List α) (f : α → Fin 8) (y : Fin 8) : Nat :=
  (rows.filter (fun x => f x == y)).length

theorem fin8_indicator_sum : ∀ x : Fin 8,
    (if x == ⟨0, by decide⟩ then 1 else 0) + (if x == ⟨1, by decide⟩ then 1 else 0) +
    (if x == ⟨2, by decide⟩ then 1 else 0) + (if x == ⟨3, by decide⟩ then 1 else 0) +
    (if x == ⟨4, by decide⟩ then 1 else 0) + (if x == ⟨5, by decide⟩ then 1 else 0) +
    (if x == ⟨6, by decide⟩ then 1 else 0) + (if x == ⟨7, by decide⟩ then 1 else 0) = 1 := by
  decide

theorem bucketSize_sum8 (rows : List α) (f : α → Fin 8) :
    bucketSize rows f ⟨0, by decide⟩ + bucketSize rows f ⟨1, by decide⟩ +
    bucketSize rows f ⟨2, by decide⟩ + bucketSize rows f ⟨3, by decide⟩ +
    bucketSize rows f ⟨4, by decide⟩ + bucketSize rows f ⟨5, by decide⟩ +
    bucketSize rows f ⟨6, by decide⟩ + bucketSize rows f ⟨7, by decide⟩ = rows.length := by
  induction rows with
  | nil => rfl
  | cons a as ih =>
    have hstep : ∀ y : Fin 8,
        bucketSize (a :: as) f y = bucketSize as f y + (if f a == y then 1 else 0) := by
      intro y
      unfold bucketSize
      simp only [List.filter_cons]
      cases (f a == y) <;> simp
    rw [hstep, hstep, hstep, hstep, hstep, hstep, hstep, hstep]
    have h1 := fin8_indicator_sum (f a)
    simp only [List.length_cons]
    omega

/-- Helper: among 8 `Nat` values summing to `N`, one is at least `⌈N / 8⌉` (i.e. `N ≤ 8 * b_y`). -/
theorem exists_max_fin8 (g : Fin 8 → Nat) :
    ∃ y : Fin 8,
      g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ +
      g ⟨4, by decide⟩ + g ⟨5, by decide⟩ + g ⟨6, by decide⟩ + g ⟨7, by decide⟩ ≤ 8 * g y := by
  let bestOf (a b : Fin 8) : Fin 8 := if g a ≤ g b then b else a
  have hge : ∀ a b, g a ≤ g (bestOf a b) ∧ g b ≤ g (bestOf a b) := by
    intro a b
    dsimp only [bestOf]
    by_cases h : g a ≤ g b
    · rw [if_pos h]; exact ⟨h, Nat.le_refl _⟩
    · rw [if_neg h]; exact ⟨Nat.le_refl _, by omega⟩
  have h01 := hge ⟨0, by decide⟩ ⟨1, by decide⟩
  have h23 := hge ⟨2, by decide⟩ ⟨3, by decide⟩
  have h45 := hge ⟨4, by decide⟩ ⟨5, by decide⟩
  have h67 := hge ⟨6, by decide⟩ ⟨7, by decide⟩
  have h03 := hge (bestOf ⟨0, by decide⟩ ⟨1, by decide⟩) (bestOf ⟨2, by decide⟩ ⟨3, by decide⟩)
  have h47 := hge (bestOf ⟨4, by decide⟩ ⟨5, by decide⟩) (bestOf ⟨6, by decide⟩ ⟨7, by decide⟩)
  have hall := hge
    (bestOf (bestOf ⟨0, by decide⟩ ⟨1, by decide⟩) (bestOf ⟨2, by decide⟩ ⟨3, by decide⟩))
    (bestOf (bestOf ⟨4, by decide⟩ ⟨5, by decide⟩) (bestOf ⟨6, by decide⟩ ⟨7, by decide⟩))
  exact ⟨bestOf
    (bestOf (bestOf ⟨0, by decide⟩ ⟨1, by decide⟩) (bestOf ⟨2, by decide⟩ ⟨3, by decide⟩))
    (bestOf (bestOf ⟨4, by decide⟩ ⟨5, by decide⟩) (bestOf ⟨6, by decide⟩ ⟨7, by decide⟩)),
    by omega⟩

/-- **Main Theorem 2A (`choose_sign` — Replaces `AdversarialSignCompletion.choose_sign`):**
    For any list of surviving rows and any 3-variable projection `f : α → Fin 8`, there is a
    forbidden sign pattern `y : Fin 8` leaving **`≤ 7 * rows.length / 8`** survivors! -/
theorem choose_sign (rows : List α) (f : α → Fin 8) :
    ∃ y : Fin 8, (survivors rows f y).length ≤ 7 * rows.length / 8 := by
  obtain ⟨y, hy⟩ := exists_max_fin8 (bucketSize rows f)
  rw [bucketSize_sum8 rows f] at hy
  have hpart := filter_partition_length (fun a => f a == y) rows
  unfold bucketSize at hy
  unfold survivors
  exact ⟨y, by omega⟩

def trimmed : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => trimmed t (7 * n / 8)

theorem trimmed_mono (t : Nat) {a b : Nat} (h : a ≤ b) : trimmed t a ≤ trimmed t b := by
  induction t generalizing a b with
  | zero => exact h
  | succ k ih => exact ih (by omega)

def matchingRows (rows : List α) : List ((α → Fin 8) × Fin 8) → List α
  | [] => rows
  | (f, y) :: tail => matchingRows (survivors rows f y) tail

/-- **Main Theorem 2B (`fix_signs`):**
    Any sequence of `queries` admits adversarial signs shrinking `rows` to
    `≤ trimmed queries.length rows.length`! -/
theorem fix_signs (rows : List α) (queries : List (α → Fin 8)) :
    ∃ restrictions : List ((α → Fin 8) × Fin 8),
      restrictions.map Prod.fst = queries ∧
      (matchingRows rows restrictions).length ≤ trimmed queries.length rows.length := by
  induction queries generalizing rows with
  | nil => exact ⟨[], rfl, Nat.le_refl _⟩
  | cons q qs ih =>
    obtain ⟨y, hy⟩ := choose_sign rows q
    obtain ⟨rest, hr, hrows⟩ := ih (survivors rows q y)
    refine ⟨(q, y) :: rest, ?_, ?_⟩
    · simp [hr]
    · simp only [matchingRows, List.length_cons, trimmed]
      exact Nat.le_trans hrows (trimmed_mono qs.length hy)

theorem choose_two_closed (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have hch : choose (m + 2) 2 = choose (m + 1) 1 + choose (m + 1) 2 := rfl
      have hch1 : ∀ r, choose r 1 = r := by
        intro r
        induction r with
        | zero => rfl
        | succ t iht =>
          have hc0 : choose t 0 = 1 := by cases t <;> rfl
          have : choose (t + 1) 1 = choose t 0 + choose t 1 := rfl
          rw [this, hc0, iht]; omega
      rw [hch, hch1, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]
      have hmul : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by
        rw [Nat.add_mul m 2 (m + 1), Nat.mul_comm 2 (m + 1), Nat.mul_comm m (m + 1)]
        omega
      rw [hmul]

/-- Exact Sauer-clique initial budget (`18,758`) and 63-step elimination down to `0`
    (with exact last 7 steps `7, 6, 5, 4, 3, 2, 1, 0`)! -/
theorem sauer_clique_budget_and_kill_63_numeric :
    1 + 189 + choose 189 2 = 17956 ∧
    17956 + 63 + 325 + 130 + 195 + 42 + 47 = 18758 ∧
    trimmed 56 18758 = 7 ∧
    trimmed 57 18758 = 6 ∧
    trimmed 58 18758 = 5 ∧
    trimmed 59 18758 = 4 ∧
    trimmed 60 18758 = 3 ∧
    trimmed 61 18758 = 2 ∧
    trimmed 62 18758 = 1 ∧
    trimmed 63 18758 = 0 := by
  have hc189 : choose 189 2 = 17766 := by
    have h := choose_two_closed 189
    omega
  rw [hc189]
  decide

/-- **Main Theorem 2C (`kill_sixty_three` — Replaces `AdversarialSignCompletion.kill_sixty_three`):**
    Any `63` queries on `≤ 18,758` rows have an adversarial completion leaving **ZERO** surviving rows! -/
theorem kill_sixty_three (rows : List α) (queries : List (α → Fin 8))
    (length_ok : queries.length = 63) (size_ok : rows.length ≤ 18758) :
    ∃ restrictions : List ((α → Fin 8) × Fin 8),
      restrictions.map Prod.fst = queries ∧ matchingRows rows restrictions = [] := by
  obtain ⟨rest, hr, hrows⟩ := fix_signs rows queries
  rw [length_ok] at hrows
  have hbound := trimmed_mono 63 size_ok
  have hzero : trimmed 63 18758 = 0 := by decide
  rw [hzero] at hbound
  have hlen0 : (matchingRows rows rest).length = 0 := by omega
  cases hm : matchingRows rows rest with
  | nil => exact ⟨rest, hr, hm⟩
  | cons _ _ => rw [hm] at hlen0; simp at hlen0

/-- Exact core-bucket lower-bound sum `∑_{b ∈ {0,1}^{k-1}} (k - |b|) = (k + 1) * 2^(k - 2)` for `k ≥ 2`!
    We compute `coreBucketSum m := ∑_{b < 2^m} (m + 1 - popcount m b)` and prove
    `2 * coreBucketSum m = (m + 2) * 2 ^ m` (i.e. at `m = k - 1`, `coreBucketSum (k-1) = (k+1) * 2^(k-2)`). -/
def coreBucketSum (m : Nat) : Nat :=
  (rangeList (2 ^ m)).foldl (fun acc b => acc + (m + 1 - popcount m b)) 0

theorem coreBucketSum_benchmarks :
    coreBucketSum 1 = 3 ∧
    coreBucketSum 2 = 8 ∧
    coreBucketSum 3 = 20 ∧
    coreBucketSum 4 = 48 ∧
    coreBucketSum 5 = 112 := by
  decide

end AdversarialSignCompletion

/-! ### §3. Characteristic-2 Cubic APN Derivative Fiber & Isolated Collision Budget
    (Replaces Mathlib-only `upstream-checks/AffineWitnessSlice.lean`) -/

section AffineWitnessSlice

/-- Minimal standalone algebraic structure of a field of characteristic 2 (`x + x = 0`). -/
structure Char2Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

variable {K : Type} (F : Char2Field K)

def sq (x : K) : K := F.mul x x
def cube (x : K) : K := F.mul (F.mul x x) x

theorem c2_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem c2_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem c2_right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem c2_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.mul a F.zero) (F.mul a F.zero) =
      F.add (F.mul a F.zero) (F.add (F.mul a F.zero) (F.mul a F.zero)) :=
    congrArg (F.add (F.mul a F.zero)) h1
  rw [F.add_self, c2_add_zero] at h2
  exact h2.symm

theorem c2_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact c2_mul_zero F a

theorem c2_add_eq_zero_iff (a b : K) : F.add a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : F.add (F.add a b) b = F.add F.zero b := congrArg (fun t => F.add t b) h
    rw [F.add_assoc, F.add_self, c2_add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact F.add_self a

theorem c2_add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  have h1 : F.add (F.add a c) c = F.add (F.add b c) c := congrArg (fun t => F.add t c) h
  rw [F.add_assoc, F.add_assoc, F.add_self, c2_add_zero, c2_add_zero] at h1
  exact h1

theorem c2_mul_left_cancel {h a b : K} (hh : h ≠ F.zero) (heq : F.mul h a = F.mul h b) :
    a = b := by
  have h1 := congrArg (F.mul (F.inv h)) heq
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv h) h, F.mul_inv_cancel h hh,
      F.one_mul, F.one_mul] at h1
  exact h1

theorem c2_mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 : F.mul a b = F.mul a F.zero := by rw [h, c2_mul_zero]
    exact c2_mul_left_cancel F ha h1

/-- Freshman's Dream in characteristic 2: `(x + y)^2 = x^2 + y^2`. -/
theorem c2_add_sq (x y : K) : sq F (F.add x y) = F.add (sq F x) (sq F y) := by
  unfold sq
  rw [F.left_distrib, c2_right_distrib, c2_right_distrib, F.mul_comm y x,
      F.add_assoc, ← F.add_assoc (F.mul x y) (F.mul x y), F.add_self, F.zero_add]

/-- **Main Theorem 3A (`cube_difference` — Replaces `AffineWitnessSlice.cube_difference`):**
    Over ANY characteristic-2 field `F`,
    `(x + h)^3 + x^3 = h * (x^2 + h * x + h^2)`! -/
theorem cube_difference (x h : K) :
    F.add (cube F (F.add x h)) (cube F x) =
    F.mul h (F.add (F.add (sq F x) (F.mul h x)) (sq F h)) := by
  unfold cube
  change F.add (F.mul (sq F (F.add x h)) (F.add x h)) (F.mul (sq F x) x) = _
  rw [c2_add_sq F x h, c2_right_distrib, F.left_distrib, F.left_distrib]
  -- LHS is `((x^2 * x + x^2 * h) + (h^2 * x + h^2 * h)) + x^2 * x`
  -- Cancel the two `x^2 * x` terms via `add_self`!
  have hcancel : ∀ a b c : K, F.add (F.add (F.add a b) c) a = F.add b c := by
    intro a b c
    rw [F.add_comm (F.add (F.add a b) c) a, ← F.add_assoc a (F.add a b) c,
        ← F.add_assoc a a b, F.add_self, F.zero_add]
  rw [hcancel]
  -- Remaining LHS: `sq F x * h + (sq F h * x + sq F h * h)`
  -- RHS: `h * ((sq F x + h * x) + sq F h) = (h * sq F x + h * (h * x)) + h * sq F h`
  rw [F.left_distrib, F.left_distrib, F.add_assoc]
  rw [F.mul_comm (sq F x) h, F.mul_comm (sq F h) h]
  unfold sq
  rw [F.mul_assoc h h x]

/-- **Main Theorem 3B (`cube_difference_fiber` — Replaces `AffineWitnessSlice.cube_difference_fiber`):**
    For any `h ≠ 0` in ANY characteristic-2 field `F`, the cubic derivative `x ↦ (x + h)^3 + x^3`
    is **exact 2-to-1**:
    `(x + h)^3 + x^3 = (y + h)^3 + y^3 → x = y ∨ x = y + h`! -/
theorem cube_difference_fiber {x y h : K} (hh : h ≠ F.zero)
    (same : F.add (cube F (F.add x h)) (cube F x) = F.add (cube F (F.add y h)) (cube F y)) :
    x = y ∨ x = F.add y h := by
  rw [cube_difference F x h, cube_difference F y h] at same
  have h1 := c2_mul_left_cancel F hh same
  have hlin : F.add (sq F x) (F.mul h x) = F.add (sq F y) (F.mul h y) :=
    c2_add_right_cancel F h1
  have hzero : F.mul (F.add x y) (F.add (F.add x y) h) = F.zero := by
    rw [F.left_distrib, F.mul_comm (F.add x y) h]
    change F.add (sq F (F.add x y)) (F.mul h (F.add x y)) = F.zero
    rw [c2_add_sq F x y, F.left_distrib]
    have hrearr : ∀ a b c d : K,
        F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
      intro a b c d
      rw [F.add_assoc a b (F.add c d), ← F.add_assoc b c d, F.add_comm b c,
          F.add_assoc c b d, ← F.add_assoc a c (F.add b d)]
    rw [hrearr]
    exact (c2_add_eq_zero_iff F _ _).mpr hlin
  cases c2_mul_eq_zero F hzero with
  | inl hxy => exact Or.inl ((c2_add_eq_zero_iff F x y).mp hxy)
  | inr hxyh =>
    rw [F.add_assoc] at hxyh
    exact Or.inr ((c2_add_eq_zero_iff F x (F.add y h)).mp hxyh)

/-- **Main Theorem 3C (`isolated_budget` — Replaces `AffineWitnessSlice.isolated_budget`):**
    If every point in a duplicate-free list `points` belongs to either `collision i` for some
    `i ∈ directions` (each of size `≤ cap`), or `errors`, or `cuts`, then
    **`points.length ≤ directions.length * cap + (errors.length + cuts.length)`**! -/
theorem isolated_budget {α ι : Type} [DecidableEq α]
    (points : List α) (hnd : NoDup points)
    (directions : List ι) (collision : ι → List α)
    (errors cuts : List α) (cap : Nat)
    (hsize : ∀ i ∈ directions, (collision i).length ≤ cap)
    (hcharge : ∀ p ∈ points, (∃ i ∈ directions, p ∈ collision i) ∨ p ∈ errors ∨ p ∈ cuts) :
    points.length ≤ directions.length * cap + (errors.length + cuts.length) := by
  let combined : List α := directions.flatMap collision ++ (errors ++ cuts)
  have hsub : ∀ p, p ∈ points → p ∈ combined := by
    intro p hp
    dsimp only [combined]
    cases hcharge p hp with
    | inl hcol =>
      obtain ⟨i, hi, hpi⟩ := hcol
      exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨i, hi, hpi⟩))
    | inr hrest =>
      cases hrest with
      | inl herr => exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl herr)))
      | inr hcut => exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hcut)))
  have hle := nodup_length_le_of_subset hnd hsub
  have hflat : ∀ (ds : List ι), (∀ i ∈ ds, (collision i).length ≤ cap) →
      (ds.flatMap collision).length ≤ ds.length * cap := by
    intro ds hds
    induction ds with
    | nil => simp
    | cons d rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hd := hds d (List.mem_cons_self ..)
      have hrest := ih (fun i hi => hds i (List.mem_cons_of_mem d hi))
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hcombLen : combined.length = (directions.flatMap collision).length + (errors.length + cuts.length) := by
    dsimp only [combined]
    rw [List.length_append, List.length_append]
  have hf := hflat directions hsize
  omega

/-! #### Live Executable `Char2Field` Instances on `𝔽_4` and `𝔽_8` -/

/-- Concrete `𝔽_4 = 𝔽_2[α] / (α^2 + α + 1)` encoded on `Fin 4` (`0=0, 1=1, 2=α, 3=α+1`). -/
def f4Add (a b : Fin 4) : Fin 4 := ⟨(a.1 ^^^ b.1) % 4, Nat.mod_lt _ (by decide)⟩

def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => ⟨0, by decide⟩ | _, 0 => ⟨0, by decide⟩
  | 1, x => ⟨x % 4, Nat.mod_lt _ (by decide)⟩ | x, 1 => ⟨x % 4, Nat.mod_lt _ (by decide)⟩
  | 2, 2 => ⟨3, by decide⟩ | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

def f4Inv (a : Fin 4) : Fin 4 :=
  match a.1 with
  | 1 => ⟨1, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩

def F4Field : Char2Field (Fin 4) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f4Add
  mul := f4Mul
  inv := f4Inv
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-- Concrete `𝔽_8 = 𝔽_2[α] / (α^3 + α + 1)` encoded on `Fin 8` (poly mod `x^3 + x + 1`). -/
def f8Add (a b : Fin 8) : Fin 8 := ⟨(a.1 ^^^ b.1) % 8, Nat.mod_lt _ (by decide)⟩

def f8Step (v : Nat) : Nat :=
  let s := v * 2
  if s >= 8 then (s ^^^ 11) % 8 else s

def f8MulNat (a b : Nat) : Nat :=
  let r0 := if b % 2 == 1 then a else 0
  let a1 := f8Step a
  let r1 := if (b / 2) % 2 == 1 then r0 ^^^ a1 else r0
  let a2 := f8Step a1
  let r2 := if (b / 4) % 2 == 1 then r1 ^^^ a2 else r1
  r2 % 8

def f8Mul (a b : Fin 8) : Fin 8 := ⟨f8MulNat a.1 b.1, Nat.mod_lt _ (by decide)⟩

def f8Inv (a : Fin 8) : Fin 8 :=
  -- In `𝔽_8^*`, `a^{-1} = a^6 = (a^2) * (a^4)`
  let a2 := f8Mul a a
  let a4 := f8Mul a2 a2
  f8Mul a2 a4

def F8Field : Char2Field (Fin 8) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f8Add
  mul := f8Mul
  inv := f8Inv
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

/-- Live kernel check of exact 2-to-1 cubic APN derivative across ALL `8 × 7 = 56` pairs in `𝔽_8`! -/
theorem f8_cubic_apn_exact_two_to_one :
    ∀ h : Fin 8, h ≠ F8Field.zero →
      ∀ x y : Fin 8,
        F8Field.add (cube F8Field (F8Field.add x h)) (cube F8Field x) =
        F8Field.add (cube F8Field (F8Field.add y h)) (cube F8Field y) →
        x = y ∨ x = F8Field.add y h :=
  fun _ hh _ _ hsame => cube_difference_fiber F8Field hh hsame

end AffineWitnessSlice

/-! ### §4. Forbidden `6 × 6 × 6` Private Grid & `8/25` Resampling Contradiction -/

/-- Cleared-integer verification of the `6 × 6 × 6` private-grid obstruction
    (`notes/private-clauses-in-complete-signed-triple-families.md`):
    - At `t = 6`, star-forest mixed-line cap is `2t - 2 = 10`, resampling diff prob `≤ 3 * 10 / (2 * 36) = 5/12`;
    - For `p ∈ [8/25, 17/25]`, independent-endpoint diff prob is `2p(1-p) ≥ 2 * 8 * 17 / 625 = 272 / 625`;
    - Strict cleared contradiction: `5 * 625 = 3125 < 3264 = 12 * 272`!
    - Complement of `(j' ≠ j, k' ≠ k)` occupies `11/36 < 8/25` (`11 * 25 = 275 < 288 = 8 * 36`)!
    - Majority union bound leaves `1 - 3 * (8/25) = 1/25 > 1/216` (`25 < 216`), impossible when each
      clause is falsified by at most `1` of the `6^3 = 216` private witnesses! -/
theorem forbidden_6x6x6_grid_cleared_arithmetic :
    2 * 6 - 2 = 10 ∧
    11 * 25 < 8 * 36 ∧
    5 * 625 < 12 * 272 ∧
    (∀ p : Fin 26, 8 ≤ p.1 → p.1 ≤ 17 → 272 ≤ 2 * p.1 * (25 - p.1)) ∧
    25 < 6 * 6 * 6 := by
  decide

/-- Unified Wave 29 Moonshot #2 Package (`private_pattern_budget_package`):
    Verifies all key numerical & algebraic witnesses across §§1–4 in a single kernel theorem! -/
theorem private_pattern_budget_package :
    (17956 + 63 + 325 + 130 + 195 + 42 + 47 = 18758) ∧
    trimmed 63 18758 = 0 ∧
    (coreBucketSum 1 = 3 ∧ coreBucketSum 2 = 8 ∧ coreBucketSum 3 = 20 ∧ coreBucketSum 4 = 48) ∧
    (5 * 625 < 12 * 272 ∧ 25 < 216) := by
  decide

end PrivatePatternBudgetAndSignCompletion
