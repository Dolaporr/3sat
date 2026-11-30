/-!
# Sipser–Gács–Lautemann Theorem (`BPP ⊆ Σ_2^p ∩ Π_2^p`) & Constructive Majority Amplification

100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
ZERO logarithms, ZERO probability measure, ZERO `sorry`, ZERO `admit`, ZERO warnings):

1. **Bitstring XOR Group (`allBits m`, `xorBits`):**
   - Exact cardinality `(allBits m).length = 2 ^ m`, `Nodup`, involution `xorBits_invol`,
     and exact shift invariance `count_xor_shift_eq`: for every fixed shift `s ∈ allBits m`,
     `count (fun r => A (xorBits r s)) (allBits m) = count A (allBits m)`.
2. **Theorem 1 — Lautemann Covering Lemma (`lautemann_covering_lemma`):**
   - Exact double counting over `k`-tuples of shifts `allShiftTuples m k` (`(2 ^ m) ^ k` tuples):
     every `r ∈ allBits m` is missed by exactly `(2 ^ m - |A|) ^ k` tuples.
   - Hence whenever `2 ^ m * (2 ^ m - |A|) ^ k < (2 ^ m) ^ k`, there EXISTS a `k`-tuple `S`
     of shifts covering ALL of `{0, 1}^m`: `∀ r ∈ allBits m, ∃ s ∈ S, A (xorBits r s) = true`!
3. **Theorem 2 — Lautemann Soundness / Non-Covering (`lautemann_non_covering_lemma`):**
   - Union bound over `k` shifts: whenever `k * |A| < 2 ^ m`, NO `k`-tuple `S` of shifts can
     cover `{0, 1}^m` (`∀ S, ∃ r ∈ allBits m, ∀ s ∈ S, A (xorBits r s) = false`).
4. **Theorem 3 — Sipser–Gács–Lautemann (`sipser_gacs_lautemann_sigma2_and_pi2`):**
   - For ANY `m ≥ 1` and ANY amplified `BPP` predicate `A` with error `≤ 1 / (2 * m + 2)`:
     * YES-instance (`(2 * m + 2) * (2 ^ m - |A|) ≤ 2 ^ m`) ⇒ **BOTH** `Sigma2Sat m m A` **AND** `Pi2Sat m m A` hold!
     * NO-instance (`(2 * m + 2) * |A| ≤ 2 ^ m`) ⇒ **NEITHER** `Sigma2Sat m m A` **NOR** `Pi2Sat m m A` holds!
5. **Theorem 4 — Constructive `BPP` Majority Amplification (`bpp_majority_amplification`):**
   - Pure-`Nat` `(8 / 9) ^ s` exponential error decay directly from standard `1 / 3` error:
     for ANY `r`-bit machine with `3 * err ≤ 2 ^ r`, taking majority over `T = 2 * s + 1`
     independent trials (`m = r * T` bits) satisfies:
       **`3 * 9 ^ s * err_maj ≤ 8 ^ s * (2 ^ r) ^ (2 * s + 1)`**!
   - Composed end-to-end in **`bpp_one_third_in_sigma2_and_pi2`**: standard `1/3`-error `BPP`
     collapses directly into BOTH `Σ_2` and `Π_2`!
6. **Kernel-Verified Concrete Witness (`sample_lautemann_shift_cover_verified`):**
   - Concrete `m = 3`, `k = 2` witness verified inside Lean's kernel.
-/

namespace SipserGacsLautemannBppSigma2

/-! ==========================================================================
    SECTION 1: BITSTRINGS `allBits m`, XOR BIJECTION, AND SHIFT INVARIANCE
    ========================================================================== -/

abbrev Bits := List Bool

def allBits : Nat → List Bits
  | 0 => [[]]
  | m + 1 => (allBits m).map (false :: ·) ++ (allBits m).map (true :: ·)

theorem allBits_length (m : Nat) : (allBits m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allBits_iff : ∀ (m : Nat) (x : Bits), x ∈ allBits m ↔ x.length = m := by
  intro m
  induction m with
  | zero =>
    intro x
    simp only [allBits, List.mem_singleton]
    cases x <;> simp
  | succ m' ih =>
    intro x
    simp only [allBits, List.mem_append, List.mem_map]
    cases x with
    | nil => simp
    | cons b rest =>
      cases b
      · constructor
        · rintro (⟨r, hr, h⟩ | ⟨r, _, h⟩)
          · injection h with _ hr'; subst hr'; simp [(ih r).mp hr]
          · cases h
        · intro hlen
          left; refine ⟨rest, (ih rest).mpr (by simp at hlen; omega), rfl⟩
      · constructor
        · rintro (⟨r, _, h⟩ | ⟨r, hr, h⟩)
          · cases h
          · injection h with _ hr'; subst hr'; simp [(ih r).mp hr]
        · intro hlen
          right; refine ⟨rest, (ih rest).mpr (by simp at hlen; omega), rfl⟩

theorem list_nodup_append {α : Type} :
    ∀ (A B : List α), A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup := by
  intro A
  induction A with
  | nil => intro B _ hB _; exact hB
  | cons a rest ih =>
    intro B hA hB hdisj
    rcases List.nodup_cons.mp hA with ⟨ha, hrest⟩
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ih B hrest hB (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ha h1
    · exact hdisj a List.mem_cons_self h2

theorem list_nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
    have hba := hinj b a heq
    subst hba; exact ha hb

theorem allBits_nodup (m : Nat) : (allBits m).Nodup := by
  induction m with
  | zero => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ m' ih =>
    apply list_nodup_append
    · exact list_nodup_map_inj (false :: ·) (fun _ _ h => by injection h) (allBits m') ih
    · exact list_nodup_map_inj (true :: ·) (fun _ _ h => by injection h) (allBits m') ih
    · intro x hx hm
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hm with ⟨b, _, h⟩
      cases h

def xorBits : Bits → Bits → Bits
  | [], [] => []
  | a :: as, b :: bs => Bool.xor a b :: xorBits as bs
  | _, _ => []

theorem xorBits_length : ∀ (a b : Bits), a.length = b.length → (xorBits a b).length = a.length := by
  intro a
  induction a with
  | nil => intro b hb; cases b with | nil => rfl | cons _ _ => simp at hb
  | cons x xs ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons y ys => simp only [xorBits, List.length_cons, ih ys (by simp at hb; omega)]

theorem xorBits_invol : ∀ (s r : Bits), s.length = r.length → xorBits (xorBits r s) s = r := by
  intro s
  induction s with
  | nil => intro r hr; cases r with | nil => rfl | cons _ _ => simp at hr
  | cons a as ih =>
    intro r hr
    cases r with
    | nil => simp at hr
    | cons b bs =>
      simp only [xorBits]
      have hb : Bool.xor (Bool.xor b a) a = b := by cases a <;> cases b <;> rfl
      rw [hb, ih bs (by simp at hr; omega)]

theorem xorBits_comm : ∀ (a b : Bits), xorBits a b = xorBits b a := by
  intro a; induction a with
  | nil => intro b; cases b <;> rfl
  | cons x xs ih =>
    intro b; cases b with
    | nil => rfl
    | cons y ys =>
      have hxy : Bool.xor x y = Bool.xor y x := by cases x <;> cases y <;> rfl
      simp only [xorBits, hxy, ih ys]

theorem nodup_subset_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro B hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (B.erase a) hrest hsub'
    have herase : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
    have hBpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
    simp only [List.length_cons]
    omega

theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.Nodup → (L.filter p).Nodup := by
  intro L; induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    simp only [List.filter_cons]
    cases p a
    · exact ih hrest
    · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih hrest⟩

/-- **Exact XOR Shift Invariance (`count_xor_shift_eq`):**
    Shifting `allBits m` by any fixed `s ∈ allBits m` is an exact bijection preserving counts! -/
theorem count_xor_shift_eq (m : Nat) (s : Bits) (hs : s ∈ allBits m) (A : Bits → Bool) :
    ((allBits m).filter (fun r => A (xorBits r s))).length =
    ((allBits m).filter A).length := by
  have hslen : s.length = m := (mem_allBits_iff m s).mp hs
  have hmap_nd : ∀ (L : List Bits), L.Nodup → (∀ r ∈ L, r.length = m) →
      (L.map (fun r => xorBits r s)).Nodup := by
    intro L; induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hlen
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      refine List.nodup_cons.mpr ⟨?_, ih hrest (fun x hx => hlen x (List.mem_cons_of_mem a hx))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
      have ha_eq : a = b := by
        have h1 := xorBits_invol s a (by rw [hslen, hlen a List.mem_cons_self])
        have h2 := xorBits_invol s b (by rw [hslen, hlen b (List.mem_cons_of_mem a hb)])
        dsimp only at heq
        rw [← h1, ← heq, h2]
      subst ha_eq; exact ha hb
  have h1 : ((allBits m).filter (fun r => A (xorBits r s))).length ≤ ((allBits m).filter A).length := by
    let L := ((allBits m).filter (fun r => A (xorBits r s))).map (fun r => xorBits r s)
    have hLnd : L.Nodup := hmap_nd _ (list_nodup_filter _ _ (allBits_nodup m))
      (fun r hr => (mem_allBits_iff m r).mp (List.mem_filter.mp hr).1)
    have hLsub : ∀ x ∈ L, x ∈ (allBits m).filter A := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      rcases List.mem_filter.mp hr with ⟨hrm, hArs⟩
      have hrlen : r.length = m := (mem_allBits_iff m r).mp hrm
      refine List.mem_filter.mpr ⟨(mem_allBits_iff m _).mpr ?_, hArs⟩
      rw [xorBits_length r s (by omega), hrlen]
    have hle := nodup_subset_length_le L ((allBits m).filter A) hLnd hLsub
    simp only [L, List.length_map] at hle
    exact hle
  have h2 : ((allBits m).filter A).length ≤ ((allBits m).filter (fun r => A (xorBits r s))).length := by
    let L := ((allBits m).filter A).map (fun x => xorBits x s)
    have hLnd : L.Nodup := hmap_nd _ (list_nodup_filter _ _ (allBits_nodup m))
      (fun x hx => (mem_allBits_iff m x).mp (List.mem_filter.mp hx).1)
    have hLsub : ∀ r ∈ L, r ∈ (allBits m).filter (fun r => A (xorBits r s)) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxm, hAx⟩
      have hxlen : x.length = m := (mem_allBits_iff m x).mp hxm
      refine List.mem_filter.mpr ⟨(mem_allBits_iff m _).mpr ?_, ?_⟩
      · rw [xorBits_length x s (by omega), hxlen]
      · rw [xorBits_invol s x (by omega)]; exact hAx
    have hle := nodup_subset_length_le L _ hLnd hLsub
    simp only [L, List.length_map] at hle
    exact hle
  omega

theorem count_complement_add {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega

/-! ==========================================================================
    SECTION 2: LAUTEMANN COVERING LEMMA (THEOREM 1) & SOUNDNESS (THEOREM 2)
    ========================================================================== -/

def allShiftTuples (m : Nat) : Nat → List (List Bits)
  | 0 => [[]]
  | k + 1 => (allBits m).flatMap (fun s => (allShiftTuples m k).map (s :: ·))

theorem allShiftTuples_length (m k : Nat) : (allShiftTuples m k).length = (2 ^ m) ^ k := by
  induction k with
  | zero => simp [allShiftTuples]
  | succ k' ih =>
    simp only [allShiftTuples]
    have hflat : ∀ (L : List Bits) (M : List (List Bits)),
        (L.flatMap (fun s => M.map (s :: ·))).length = L.length * M.length := by
      intro L M; induction L with
      | nil => simp
      | cons _ xs ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
    rw [hflat, allBits_length, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_allShiftTuples_iff (m : Nat) :
    ∀ (k : Nat) (S : List Bits), S ∈ allShiftTuples m k ↔ S.length = k ∧ ∀ s ∈ S, s ∈ allBits m := by
  intro k
  induction k with
  | zero =>
    intro S
    simp only [allShiftTuples, List.mem_singleton]
    cases S <;> simp
  | succ k' ih =>
    intro S
    simp only [allShiftTuples, List.mem_flatMap, List.mem_map]
    cases S with
    | nil => simp
    | cons s rest =>
      constructor
      · rintro ⟨s', hs', r', hr', h⟩
        injection h with hs1 hr1; subst hs1; subst hr1
        rcases (ih r').mp hr' with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hur
        · exact hs'
        · exact hall u hur
      · rintro ⟨hlen, hall⟩
        exact ⟨s, hall s List.mem_cons_self, rest,
          (ih rest).mpr ⟨by simp at hlen; omega, fun u hu => hall u (List.mem_cons_of_mem s hu)⟩, rfl⟩

theorem flatMap_filter_length {α β : Type} (L : List α) (F : α → List β) (p : β → Bool) :
    ((L.flatMap F).filter p).length = (L.map (fun x => ((F x).filter p).length)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

theorem sum_const_eq {α : Type} (L : List α) (v : Nat) :
    (L.map (fun _ => v)).sum = L.length * v := by
  induction L with
  | nil => simp
  | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

theorem sum_swap {α β : Type} (A : List α) (B : List β) (g : α → β → Nat) :
    (A.map (fun a => (B.map (fun b => g a b)).sum)).sum =
    (B.map (fun b => (A.map (fun a => g a b)).sum)).sum := by
  induction A with
  | nil =>
    induction B with
    | nil => simp
    | cons b bs ihB => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ihB ⊢; exact ihB
  | cons a as ihA =>
    simp only [List.map_cons, List.sum_cons, ihA]
    have hadd : ∀ (L : List β) (f1 f2 : β → Nat),
        (L.map f1).sum + (L.map f2).sum = (L.map (fun x => f1 x + f2 x)).sum := by
      intro L f1 f2; induction L with
      | nil => simp
      | cons x xs ihL => simp only [List.map_cons, List.sum_cons]; omega
    rw [hadd]

theorem count_filter_as_sum {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih] <;> omega

/-- Exact count of `k`-shift tuples that miss a fixed `r ∈ allBits m`. -/
theorem count_tuples_missing_r (m : Nat) (A : Bits → Bool) (r : Bits) (hr : r ∈ allBits m) :
    ∀ k : Nat,
      ((allShiftTuples m k).filter (fun S => S.all (fun s => !(A (xorBits r s))))).length =
      ((allBits m).filter (fun x => !(A x))).length ^ k := by
  intro k
  induction k with
  | zero => simp [allShiftTuples]
  | succ k' ih =>
    simp only [allShiftTuples, flatMap_filter_length]
    have hcongr :
        (allBits m).map (fun s => (((allShiftTuples m k').map (s :: ·)).filter (fun S => S.all (fun u => !(A (xorBits r u))))).length) =
        (allBits m).map (fun s => if !(A (xorBits r s)) then ((allBits m).filter (fun x => !(A x))).length ^ k' else 0) := by
      apply List.map_congr_left
      intro s _
      rw [List.filter_map, List.length_map]
      cases hArs : A (xorBits r s)
      · simp only [Bool.not_false, ↓reduceIte]
        have hfeq : ∀ M : List (List Bits),
            M.filter ((fun S => S.all (fun u => !(A (xorBits r u)))) ∘ (s :: ·)) =
            M.filter (fun S => S.all (fun u => !(A (xorBits r u)))) := by
          intro M; induction M with
          | nil => rfl
          | cons T Ts ihM =>
            simp only [List.filter_cons, Function.comp_apply, List.all_cons, hArs, Bool.not_false, Bool.true_and]
            cases T.all (fun u => !(A (xorBits r u))) <;> simp [ihM]
        rw [hfeq, ih]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hnil : ∀ M : List (List Bits),
            M.filter ((fun S => S.all (fun u => !(A (xorBits r u)))) ∘ (s :: ·)) = [] := by
          intro M; induction M with
          | nil => rfl
          | cons T Ts ihM =>
            simp only [List.filter_cons, Function.comp_apply, List.all_cons, hArs, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            exact ihM
        rw [hnil]; rfl
    rw [hcongr]
    have hsum_ite : ∀ (L : List Bits) (q : Bits → Bool) (v : Nat),
        (L.map (fun s => if q s then v else 0)).sum = (L.filter q).length * v := by
      intro L q v; induction L with
      | nil => simp
      | cons a rest ihL =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases q a <;> simp [ihL, Nat.succ_mul] <;> omega
    rw [hsum_ite]
    have hshift := count_xor_shift_eq m r hr (fun x => !(A x))
    have hcomm_filt : (allBits m).filter (fun s => !(A (xorBits r s))) =
        (allBits m).filter (fun s => !(A (xorBits s r))) := by
      have hgen : ∀ L : List Bits, L.filter (fun s => !(A (xorBits r s))) = L.filter (fun s => !(A (xorBits s r))) := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihL => simp only [List.filter_cons, xorBits_comm r x]; cases A (xorBits x r) <;> simp [ihL]
      exact hgen _
    rw [hcomm_filt, hshift, Nat.pow_succ, Nat.mul_comm]

/-- **THEOREM 1 (Lautemann Covering Lemma — `lautemann_covering_lemma`):**
    If `2 ^ m * (2 ^ m - |A|) ^ k < (2 ^ m) ^ k`, then there constructively EXISTS a `k`-tuple
    `S` of `m`-bit shifts such that `∀ r ∈ allBits m, ∃ s ∈ S, A (xorBits r s) = true`! -/
theorem lautemann_covering_lemma (m k : Nat) (A : Bits → Bool)
    (hsmall : 2 ^ m * ((allBits m).filter (fun x => !(A x))).length ^ k < (2 ^ m) ^ k) :
    ∃ S : List Bits, S.length = k ∧ (∀ s ∈ S, s ∈ allBits m) ∧
      ∀ r ∈ allBits m, ∃ s ∈ S, A (xorBits r s) = true := by
  let misses (S : List Bits) (r : Bits) : Bool := S.all (fun s => !(A (xorBits r s)))
  -- Total `(S, r)` misses = `2 ^ m * (|¬A|) ^ k`!
  have htotal :
      ((allShiftTuples m k).map (fun S => ((allBits m).filter (misses S)).length)).sum =
      2 ^ m * ((allBits m).filter (fun x => !(A x))).length ^ k := by
    have h1 :
        ((allShiftTuples m k).map (fun S => ((allBits m).filter (misses S)).length)).sum =
        ((allShiftTuples m k).map (fun S => ((allBits m).map (fun r => if misses S r then 1 else 0)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro S _; exact count_filter_as_sum (allBits m) (misses S)
    rw [h1, sum_swap]
    have h2 :
        ((allBits m).map (fun r => ((allShiftTuples m k).map (fun S => if misses S r then 1 else 0)).sum)).sum =
        ((allBits m).map (fun r => ((allShiftTuples m k).filter (fun S => misses S r)).length)).sum := by
      congr 1; apply List.map_congr_left; intro r _; exact (count_filter_as_sum (allShiftTuples m k) (fun S => misses S r)).symm
    rw [h2]
    have h3 :
        (allBits m).map (fun r => ((allShiftTuples m k).filter (fun S => misses S r)).length) =
        (allBits m).map (fun _ => ((allBits m).filter (fun x => !(A x))).length ^ k) := by
      apply List.map_congr_left
      intro r hr
      exact count_tuples_missing_r m A r hr k
    rw [h3, sum_const_eq, allBits_length]
  -- Since total misses `< (allShiftTuples m k).length`, some `S ∈ allShiftTuples m k` has 0 misses!
  have hex_zero : ∃ S ∈ allShiftTuples m k, ((allBits m).filter (misses S)).length = 0 := by
    have hgen : ∀ (L : List (List Bits)) (g : List Bits → Nat),
        (L.map g).sum < L.length → ∃ S ∈ L, g S = 0 := by
      intro L g; induction L with
      | nil => intro h; simp at h
      | cons S rest ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons] at h
        cases hS : g S with
        | zero => exact ⟨S, List.mem_cons_self, hS⟩
        | succ _ =>
          rcases ih (by omega) with ⟨T, hT, hT0⟩
          exact ⟨T, List.mem_cons_of_mem S hT, hT0⟩
    apply hgen (allShiftTuples m k) (fun S => ((allBits m).filter (misses S)).length)
    rw [htotal, allShiftTuples_length]; exact hsmall
  rcases hex_zero with ⟨S, hSmem, hSzero⟩
  rcases (mem_allShiftTuples_iff m k S).mp hSmem with ⟨hSlen, hSbits⟩
  refine ⟨S, hSlen, hSbits, fun r hr => ?_⟩
  have hmiss_f : misses S r = false := by
    cases hb : misses S r
    · rfl
    · exfalso
      have hmem : r ∈ (allBits m).filter (misses S) := List.mem_filter.mpr ⟨hr, hb⟩
      have hpos : ((allBits m).filter (misses S)).length ≥ 1 := by
        cases hf : (allBits m).filter (misses S) with
        | nil => rw [hf] at hmem; cases hmem
        | cons _ _ => simp
      omega
  -- `S.all (fun s => !A (xorBits r s)) = false` -> `∃ s ∈ S, A (xorBits r s) = true`!
  have hex_s : ∀ L : List Bits, L.all (fun s => !(A (xorBits r s))) = false → ∃ s ∈ L, A (xorBits r s) = true := by
    intro L; induction L with
    | nil => intro h; simp at h
    | cons s rest ih =>
      intro h; simp only [List.all_cons, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      rcases h with hs | hrest
      · exact ⟨s, List.mem_cons_self, hs⟩
      · rcases ih hrest with ⟨u, hu, hut⟩; exact ⟨u, List.mem_cons_of_mem s hu, hut⟩
  exact hex_s S hmiss_f

/-- **THEOREM 2 (Lautemann Non-Covering / Soundness — `lautemann_non_covering_lemma`):**
    If `k * |A| < 2 ^ m`, then NO `k`-tuple `S` of `m`-bit shifts can cover `{0, 1}^m`:
    for every `S`, there EXISTS `r ∈ allBits m` missed by every shift `s ∈ S`! -/
theorem lautemann_non_covering_lemma (m k : Nat) (A : Bits → Bool)
    (hsmall : k * ((allBits m).filter A).length < 2 ^ m) :
    ∀ S : List Bits, S.length = k → (∀ s ∈ S, s ∈ allBits m) →
      ∃ r ∈ allBits m, ∀ s ∈ S, A (xorBits r s) = false := by
  intro S hSlen hSbits
  have hunion :
      ((allBits m).filter (fun r => S.any (fun s => A (xorBits r s)))).length ≤
      S.length * ((allBits m).filter A).length := by
    have hgen : ∀ L : List Bits, (∀ s ∈ L, s ∈ allBits m) →
        ((allBits m).filter (fun r => L.any (fun s => A (xorBits r s)))).length ≤
        L.length * ((allBits m).filter A).length := by
      intro L; induction L with
      | nil =>
        intro _
        have h0 : ∀ M : List Bits, M.filter (fun _ => false) = [] := by
          intro M; induction M with | nil => rfl | cons _ xs ihM => simp [ihM]
        simp only [List.any_nil, List.length_nil, Nat.zero_mul]
        rw [h0]; exact Nat.le_refl 0
      | cons s rest ih =>
        intro hL
        have hsplit :
            ((allBits m).filter (fun r => (s :: rest).any (fun u => A (xorBits r u)))).length ≤
            ((allBits m).filter (fun r => A (xorBits r s))).length +
            ((allBits m).filter (fun r => rest.any (fun u => A (xorBits r u)))).length := by
          have haux : ∀ M : List Bits,
              (M.filter (fun r => A (xorBits r s) || rest.any (fun u => A (xorBits r u)))).length ≤
              (M.filter (fun r => A (xorBits r s))).length +
              (M.filter (fun r => rest.any (fun u => A (xorBits r u)))).length := by
            intro M; induction M with
            | nil => simp
            | cons x xs ihM =>
              simp only [List.filter_cons]
              cases A (xorBits x s) <;> cases rest.any (fun u => A (xorBits x u)) <;> simp <;> omega
          exact haux (allBits m)
        have hshift := count_xor_shift_eq m s (hL s List.mem_cons_self) A
        have hrest := ih (fun u hu => hL u (List.mem_cons_of_mem s hu))
        simp only [List.length_cons, Nat.succ_mul]
        omega
    exact hgen S hSbits
  rw [hSlen] at hunion
  have hcomp := count_complement_add (allBits m) (fun r => S.any (fun s => A (xorBits r s)))
  rw [allBits_length] at hcomp
  have hmiss_pos : ((allBits m).filter (fun r => !(S.any (fun s => A (xorBits r s))))).length ≥ 1 := by omega
  cases hf : (allBits m).filter (fun r => !(S.any (fun s => A (xorBits r s)))) with
  | nil => rw [hf] at hmiss_pos; simp at hmiss_pos
  | cons r _ =>
    have hrm : r ∈ (allBits m).filter (fun r => !(S.any (fun s => A (xorBits r s)))) := by
      rw [hf]; exact List.mem_cons_self
    rcases List.mem_filter.mp hrm with ⟨hrbits, hrnot⟩
    refine ⟨r, hrbits, fun s hs => ?_⟩
    cases hb : A (xorBits r s)
    · rfl
    · exfalso
      have hany : S.any (fun u => A (xorBits r u)) = true := List.any_eq_true.mpr ⟨s, hs, hb⟩
      rw [hany] at hrnot; cases hrnot

/-! ==========================================================================
    SECTION 3: SIPSER–GÁCS–LAUTEMANN (`BPP ⊆ Σ_2^p ∩ Π_2^p` — THEOREM 3)
    ========================================================================== -/

/-- Explicit `Σ_2` (`∃ S ∀ r`) predicate for Lautemann covering. -/
def Sigma2Sat (m k : Nat) (A : Bits → Bool) : Prop :=
  ∃ S : List Bits, S.length = k ∧ (∀ s ∈ S, s ∈ allBits m) ∧
    ∀ r ∈ allBits m, ∃ s ∈ S, A (xorBits r s) = true

/-- Explicit `Π_2` (`∀ S ∃ r`) dual predicate (negation of `Sigma2Sat` on `¬A`). -/
def Pi2Sat (m k : Nat) (A : Bits → Bool) : Prop :=
  ∀ S : List Bits, S.length = k → (∀ s ∈ S, s ∈ allBits m) →
    ∃ r ∈ allBits m, ∀ s ∈ S, A (xorBits r s) = true

/-- **THEOREM 3 (Sipser–Gács–Lautemann Theorem — `sipser_gacs_lautemann_sigma2_and_pi2`):**
    For EVERY `m ≥ 1` and ANY amplified `BPP` machine `A : Bits → Bool` with error `≤ 1 / (2 * m + 2)`:
    - **YES-instance** (`(2 * m + 2) * |¬A| ≤ 2 ^ m`) ⇒ **BOTH** `Sigma2Sat m m A` **AND** `Pi2Sat m m A`!
    - **NO-instance** (`(2 * m + 2) * |A| ≤ 2 ^ m`) ⇒ **NEITHER** `Sigma2Sat m m A` **NOR** `Pi2Sat m m A`! -/
theorem sipser_gacs_lautemann_sigma2_and_pi2 (m : Nat) (hm : m ≥ 1) (A : Bits → Bool) :
    (((2 * m + 2) * ((allBits m).filter (fun x => !(A x))).length ≤ 2 ^ m) →
      Sigma2Sat m m A ∧ Pi2Sat m m A) ∧
    (((2 * m + 2) * ((allBits m).filter A).length ≤ 2 ^ m) →
      ¬ Sigma2Sat m m A ∧ ¬ Pi2Sat m m A) := by
  have hpow_strict : ∀ e : Nat, (2 * m + 2) * e ≤ 2 ^ m → 2 ^ m * e ^ m < (2 ^ m) ^ m := by
    intro e he
    have h4_le : 4 ≤ 2 * m + 2 := by omega
    have h4e : 4 * e ≤ 2 ^ m := Nat.le_trans (Nat.mul_le_mul_right e h4_le) he
    have hpow4 : (4 * e) ^ m ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left h4e m
    rw [Nat.mul_pow] at hpow4
    have h4m_gt : 2 ^ m < 4 ^ m := by
      have hgen : ∀ t : Nat, t ≥ 1 → 2 ^ t < 4 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ t' ih =>
          cases t' with
          | zero => decide
          | succ t'' =>
            have h1 := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            omega
      exact hgen m hm
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · have h0 : 0 ^ m = 0 := by
        cases m with | zero => omega | succ m' => simp [Nat.pow_succ]
      rw [h0, Nat.mul_zero]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    · have hep_pos : e ^ m > 0 := Nat.pow_pos hepos
      have hlt : 2 ^ m * e ^ m < 4 ^ m * e ^ m := Nat.mul_lt_mul_of_pos_right h4m_gt hep_pos
      exact Nat.lt_of_lt_of_le hlt hpow4
  have hlin_strict : ∀ e : Nat, (2 * m + 2) * e ≤ 2 ^ m → m * e < 2 ^ m := by
    intro e he
    have hpos : 2 ^ m > 0 := Nat.pow_pos (by omega)
    have h1 : m * e + (m + 2) * e = (2 * m + 2) * e := by rw [← Nat.add_mul]; congr 1; omega
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp; exact hpos
    · have h2 : (m + 2) * e ≥ 1 := Nat.mul_pos (by omega) hepos
      omega
  constructor
  · intro hyes
    refine ⟨lautemann_covering_lemma m m A (hpow_strict _ hyes), ?_⟩
    intro S hSlen hSbits
    rcases lautemann_non_covering_lemma m m (fun x => !(A x)) (hlin_strict _ hyes) S hSlen hSbits with ⟨r, hr, hmiss⟩
    refine ⟨r, hr, fun s hs => ?_⟩
    have := hmiss s hs
    cases hArs : A (xorBits r s)
    · rw [hArs] at this; cases this
    · rfl
  · intro hno
    constructor
    · rintro ⟨S, hSlen, hSbits, hcov⟩
      rcases lautemann_non_covering_lemma m m A (hlin_strict _ hno) S hSlen hSbits with ⟨r, hr, hmiss⟩
      rcases hcov r hr with ⟨s, hs, htrue⟩
      rw [hmiss s hs] at htrue; cases htrue
    · intro hpi
      have hnot_filt : (allBits m).filter (fun x => !(!(A x))) = (allBits m).filter A := by
        have hgen : ∀ L : List Bits, L.filter (fun x => !(!(A x))) = L.filter A := by
          intro L; induction L with
          | nil => rfl
          | cons a rest ih => rw [List.filter_cons, List.filter_cons, Bool.not_not]; cases A a <;> simp [ih]
        exact hgen _
      have hcov_not := lautemann_covering_lemma m m (fun x => !(A x)) (by rw [hnot_filt]; exact hpow_strict _ hno)
      rcases hcov_not with ⟨S, hSlen, hSbits, hcov⟩
      rcases hpi S hSlen hSbits with ⟨r, hr, hall⟩
      rcases hcov r hr with ⟨s, hs, hfalse⟩
      dsimp only at hfalse
      rw [hall s hs] at hfalse; cases hfalse

/-! ==========================================================================
    SECTION 4: CONSTRUCTIVE `BPP` MAJORITY AMPLIFICATION (`(8 / 9) ^ s` DECAY)
               AND END-TO-END `BPP_{1/3} ⊆ Σ_2^p ∩ Π_2^p` (THEOREM 4)
    ========================================================================== -/

/-- Split an `(r * T)`-bit vector into `T` blocks of `r` bits and run predicate `B` on each block. -/
def runTrials (r : Nat) (B : Bits → Bool) : Nat → Bits → List Bool
  | 0, _ => []
  | t + 1, bs => B (bs.take r) :: runTrials r B t (bs.drop r)

def countTrues : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + countTrues rest

/-- Majority vote over `2 * s + 1` independent `r`-bit trials of `B`. -/
def majPred (r s : Nat) (B : Bits → Bool) (bs : Bits) : Bool :=
  decide (countTrues (runTrials r B (2 * s + 1) bs) ≥ s + 1)

theorem allBits_add (a b : Nat) :
    allBits (a + b) = (allBits a).flatMap (fun u => (allBits b).map (fun v => u ++ v)) := by
  induction a generalizing b with
  | zero =>
    simp [allBits]
  | succ a' ih =>
    have hsucc : a' + 1 + b = (a' + b) + 1 := by omega
    rw [hsucc, allBits, ih b, allBits, List.flatMap_append]
    congr 1
    · have hgen : ∀ (L : List Bits) (M : List Bits),
          (L.flatMap (fun u => M.map (fun v => u ++ v))).map (false :: ·) =
          (L.map (false :: ·)).flatMap (fun u => M.map (fun v => u ++ v)) := by
        intro L M; induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, ihL]
          congr 1
          induction M with
          | nil => rfl
          | cons y ys ihM => simp [ihM]
      exact hgen (allBits a') (allBits b)
    · have hgen : ∀ (L : List Bits) (M : List Bits),
          (L.flatMap (fun u => M.map (fun v => u ++ v))).map (true :: ·) =
          (L.map (true :: ·)).flatMap (fun u => M.map (fun v => u ++ v)) := by
        intro L M; induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, ihL]
          congr 1
          induction M with
          | nil => rfl
          | cons y ys ihM => simp [ihM]
      exact hgen (allBits a') (allBits b)

theorem list_take_append_exact {α : Type} : ∀ (u v : List α), (u ++ v).take u.length = u := by
  intro u; induction u with
  | nil => intro _; simp
  | cons a rest ih => intro v; simp [ih]

theorem list_drop_append_exact {α : Type} : ∀ (u v : List α), (u ++ v).drop u.length = v := by
  intro u; induction u with
  | nil => intro _; simp
  | cons a rest ih => intro v; simp [ih]

/-- Exact count of `(r * T)`-bit inputs producing a fixed Boolean outcome pattern `pat` of length `T`! -/
theorem count_trials_pattern (r : Nat) (B : Bits → Bool) :
    ∀ (T : Nat) (pat : List Bool), pat.length = T →
      ((allBits (r * T)).filter (fun bs => runTrials r B T bs == pat)).length =
      ((allBits r).filter B).length ^ (countTrues pat) *
      ((allBits r).filter (fun x => !(B x))).length ^ (T - countTrues pat) := by
  intro T
  induction T with
  | zero =>
    intro pat hpat
    cases pat with
    | nil => simp [allBits, runTrials, countTrues]
    | cons _ _ => simp at hpat
  | succ T' ih =>
    intro pat hpat
    cases pat with
    | nil => simp at hpat
    | cons b rest =>
      have hmul : r * (T' + 1) = r + r * T' := by rw [Nat.mul_succ, Nat.add_comm]
      rw [hmul, allBits_add, flatMap_filter_length]
      have hcongr :
          (allBits r).map (fun u =>
            (((allBits (r * T')).map (fun v => u ++ v)).filter (fun bs => runTrials r B (T' + 1) bs == b :: rest)).length) =
          (allBits r).map (fun u =>
            if B u == b then
              ((allBits (r * T')).filter (fun v => runTrials r B T' v == rest)).length
            else 0) := by
        apply List.map_congr_left
        intro u hu
        have hulen : u.length = r := (mem_allBits_iff r u).mp hu
        rw [List.filter_map, List.length_map]
        have hstep : ∀ v : Bits,
            ((fun bs => runTrials r B (T' + 1) bs == b :: rest) ∘ (fun v => u ++ v)) v =
            ((B u == b) && (runTrials r B T' v == rest)) := by
          intro v
          simp only [Function.comp_apply, runTrials]
          rw [← hulen, list_take_append_exact, list_drop_append_exact]
          cases h1 : B u <;> cases b <;> simp
        have hfeq : ∀ M : List Bits,
            M.filter ((fun bs => runTrials r B (T' + 1) bs == b :: rest) ∘ (fun v => u ++ v)) =
            M.filter (fun v => (B u == b) && (runTrials r B T' v == rest)) := by
          intro M; induction M with
          | nil => rfl
          | cons v vs ihM =>
            rw [List.filter_cons, List.filter_cons, hstep v]
            cases ((B u == b) && (runTrials r B T' v == rest)) <;> simp [ihM]
        rw [hfeq]
        cases hBub : (B u == b)
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ M : List Bits, M.filter (fun _ => false) = [] := by
            intro M; induction M with | nil => rfl | cons _ xs ihM => simp [ihM]
          rw [h0]; rfl
        · simp only [Bool.true_and, ↓reduceIte]
      rw [hcongr]
      have hsum_ite : ∀ (L : List Bits) (q : Bits → Bool) (v : Nat),
          (L.map (fun u => if q u then v else 0)).sum = (L.filter q).length * v := by
        intro L q v; induction L with
        | nil => simp
        | cons a as ihL =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases q a <;> simp [ihL, Nat.succ_mul] <;> omega
      rw [hsum_ite, ih rest (by simp at hpat; omega)]
      have hct_le : countTrues rest ≤ T' := by
        have hgen : ∀ L : List Bool, countTrues L ≤ L.length := by
          intro L; induction L with
          | nil => simp [countTrues]
          | cons x xs ihL => simp only [countTrues, List.length_cons]; cases x <;> simp <;> omega
        have := hgen rest; simp at hpat; omega
      cases b
      · -- `b = false`: `B u == false` is `!(B u)`!
        have hfilt : (allBits r).filter (fun u => B u == false) = (allBits r).filter (fun u => !(B u)) := by
          have hgen : ∀ L : List Bits, L.filter (fun u => B u == false) = L.filter (fun u => !(B u)) := by
            intro L; induction L with
            | nil => rfl
            | cons x xs ihL => simp only [List.filter_cons]; cases B x <;> simp [ihL]
          exact hgen _
        rw [hfilt]
        have hsub : T' + 1 - countTrues (false :: rest) = (T' - countTrues rest) + 1 := by
          simp only [countTrues, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
        have hct : countTrues (false :: rest) = countTrues rest := by simp [countTrues]
        rw [hsub, hct, Nat.pow_succ]
        ac_rfl
      · -- `b = true`: `B u == true` is `B u`!
        have hfilt : (allBits r).filter (fun u => B u == true) = (allBits r).filter B := by
          have hgen : ∀ L : List Bits, L.filter (fun u => B u == true) = L.filter B := by
            intro L; induction L with
            | nil => rfl
            | cons x xs ihL => simp only [List.filter_cons]; cases B x <;> simp [ihL]
          exact hgen _
        rw [hfilt]
        have hsub : T' + 1 - countTrues (true :: rest) = T' - countTrues rest := by
          simp only [countTrues, ↓reduceIte]; omega
        have hct : countTrues (true :: rest) = countTrues rest + 1 := by
          simp only [countTrues, ↓reduceIte]; omega
        rw [hsub, hct, Nat.pow_succ]
        ac_rfl

/-- Exactly half of `allBits (2 * s + 1)` have `countTrues pat ≥ s + 1`, namely `4 ^ s`! -/
theorem count_majority_patterns (s : Nat) :
    ((allBits (2 * s + 1)).filter (fun pat => decide (countTrues pat ≥ s + 1))).length = 4 ^ s := by
  let flipPat (pat : Bits) : Bits := pat.map Bool.not
  have hct_flip : ∀ pat : Bits, countTrues pat + countTrues (flipPat pat) = pat.length := by
    intro pat; induction pat with
    | nil => simp [countTrues, flipPat]
    | cons b rest ih =>
      dsimp only [flipPat] at ih ⊢
      simp only [countTrues, List.map_cons, List.length_cons]
      cases b <;> simp <;> omega
  have hflip_invol : ∀ pat : Bits, flipPat (flipPat pat) = pat := by
    intro pat; induction pat with
    | nil => rfl
    | cons b rest ih => simp only [flipPat, List.map_cons, Bool.not_not, ih]
  have hflip_inj : ∀ a b : Bits, flipPat a = flipPat b → a = b := fun a b h => by
    rw [← hflip_invol a, h, hflip_invol b]
  let Hi := (allBits (2 * s + 1)).filter (fun pat => decide (countTrues pat ≥ s + 1))
  let Lo := (allBits (2 * s + 1)).filter (fun pat => !(decide (countTrues pat ≥ s + 1)))
  have h1 : Hi.length ≤ Lo.length := by
    have hnd : (Hi.map flipPat).Nodup := list_nodup_map_inj flipPat hflip_inj Hi (list_nodup_filter _ _ (allBits_nodup _))
    have hsub : ∀ x ∈ Hi.map flipPat, x ∈ Lo := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨pat, hpat, rfl⟩
      rcases List.mem_filter.mp hpat with ⟨hpm, hge⟩
      have hplen := (mem_allBits_iff (2 * s + 1) pat).mp hpm
      have hge' : countTrues pat ≥ s + 1 := of_decide_eq_true hge
      have hcf := hct_flip pat
      refine List.mem_filter.mpr ⟨(mem_allBits_iff (2 * s + 1) _).mpr (by simp [flipPat, hplen]), ?_⟩
      have hnot : ¬(countTrues (flipPat pat) ≥ s + 1) := by omega
      simp [hnot]
    have hle := nodup_subset_length_le (Hi.map flipPat) Lo hnd hsub
    simp only [List.length_map] at hle; exact hle
  have h2 : Lo.length ≤ Hi.length := by
    have hnd : (Lo.map flipPat).Nodup := list_nodup_map_inj flipPat hflip_inj Lo (list_nodup_filter _ _ (allBits_nodup _))
    have hsub : ∀ x ∈ Lo.map flipPat, x ∈ Hi := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨pat, hpat, rfl⟩
      rcases List.mem_filter.mp hpat with ⟨hpm, hlt⟩
      have hplen := (mem_allBits_iff (2 * s + 1) pat).mp hpm
      have hlt' : ¬(countTrues pat ≥ s + 1) := by intro h; simp [h] at hlt
      have hcf := hct_flip pat
      refine List.mem_filter.mpr ⟨(mem_allBits_iff (2 * s + 1) _).mpr (by simp [flipPat, hplen]), ?_⟩
      exact decide_eq_true (by omega)
    have hle := nodup_subset_length_le (Lo.map flipPat) Hi hnd hsub
    simp only [List.length_map] at hle; exact hle
  have hsum := count_complement_add (allBits (2 * s + 1)) (fun pat => decide (countTrues pat ≥ s + 1))
  rw [allBits_length] at hsum
  have hpow : 2 ^ (2 * s + 1) = 2 * 4 ^ s := by
    rw [Nat.pow_succ, Nat.pow_mul]; change (2 ^ 2) ^ s * 2 = 2 * 4 ^ s; rw [Nat.mul_comm]
  have heq : Hi.length = Lo.length := Nat.le_antisymm h1 h2
  have hsum' : Hi.length + Lo.length = 2 * 4 ^ s := by rw [← hpow]; exact hsum
  change Hi.length = 4 ^ s
  omega

/-- Pure-`Nat` quadratic inequality: if `3 * e ≤ N`, then `9 * (e * (N - e)) ≤ 2 * N ^ 2`! -/
theorem nine_mul_err_comp_le (e N : Nat) (h : 3 * e ≤ N) :
    9 * (e * (N - e)) ≤ 2 * N ^ 2 := by
  have hprod : (N - 3 * e) * (2 * N - 3 * e) ≥ 0 := Nat.zero_le _
  have h1 : 9 * e * N = 9 * (e * (N - e)) + 9 * e * e := by
    have heN : e ≤ N := by omega
    have hsub : e * (N - e) + e * e = e * N := by rw [← Nat.mul_add]; congr 1; omega
    have hm : 9 * (e * (N - e) + e * e) = 9 * (e * N) := congrArg (9 * ·) hsub
    rw [Nat.mul_add] at hm
    calc 9 * e * N = 9 * (e * N) := by ac_rfl
      _ = 9 * (e * (N - e)) + 9 * (e * e) := hm.symm
      _ = 9 * (e * (N - e)) + 9 * e * e := by ac_rfl
  have h2 : (N - 3 * e) * (2 * N - 3 * e) + 9 * e * N = 2 * N ^ 2 + 9 * e * e := by
    have hA : (N - 3 * e) * (2 * N - 3 * e) + 3 * e * (2 * N - 3 * e) = N * (2 * N - 3 * e) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hB : N * (2 * N - 3 * e) + N * (3 * e) = N * (2 * N) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hC : 3 * e * (2 * N - 3 * e) + 3 * e * (3 * e) = 3 * e * (2 * N) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hN2 : N * (2 * N) = 2 * N ^ 2 := by rw [Nat.pow_two]; ac_rfl
    have h9ee : 3 * e * (3 * e) = 9 * e * e := by ac_rfl
    have h9eN : N * (3 * e) + 3 * e * (2 * N) = 9 * e * N := by
      have : N * (3 * e) = 3 * (e * N) := by ac_rfl
      have : 3 * e * (2 * N) = 6 * (e * N) := by ac_rfl
      have : 9 * e * N = 9 * (e * N) := by ac_rfl
      omega
    omega
  omega

/-- **THEOREM 4 (Constructive `BPP` Majority Amplification — `bpp_majority_amplification`):**
    If `B : Bits → Bool` on `r`-bit coins accepts at most `1 / 3` of inputs (`3 * |B| ≤ 2 ^ r`),
    then the `(2 * s + 1)`-trial majority predicate `majPred r s B` on `r * (2 * s + 1)` bits satisfies:
      **`3 * 9 ^ s * |majPred r s B| ≤ 8 ^ s * 2 ^ (r * (2 * s + 1))`**! -/
theorem bpp_majority_amplification (r s : Nat) (B : Bits → Bool)
    (herr : 3 * ((allBits r).filter B).length ≤ 2 ^ r) :
    3 * 9 ^ s * ((allBits (r * (2 * s + 1))).filter (majPred r s B)).length ≤
    8 ^ s * 2 ^ (r * (2 * s + 1)) := by
  let N := 2 ^ r
  let e := ((allBits r).filter B).length
  let c := ((allBits r).filter (fun x => !(B x))).length
  have hec : e + c = N := by
    have := count_complement_add (allBits r) B
    rw [allBits_length] at this; exact this
  have hcomp_eq : c = N - e := by omega
  have he_le_c : e ≤ c := by omega
  let T := 2 * s + 1
  let majPats := (allBits T).filter (fun pat => decide (countTrues pat ≥ s + 1))
  -- Partition `allBits (r * T)` by outcome pattern `pat = runTrials r B T bs`!
  have hpart :
      ((allBits (r * T)).filter (majPred r s B)).length =
      (majPats.map (fun pat => ((allBits (r * T)).filter (fun bs => runTrials r B T bs == pat)).length)).sum := by
    have hrun_len : ∀ (k : Nat) (bs : Bits), (runTrials r B k bs).length = k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k' ihk => intro bs; simp [runTrials, ihk]
    have h1 :
        ((allBits (r * T)).filter (majPred r s B)).length =
        ((allBits (r * T)).map (fun bs => if majPred r s B bs then 1 else 0)).sum :=
      count_filter_as_sum _ _
    have h2 :
        (majPats.map (fun pat => ((allBits (r * T)).filter (fun bs => runTrials r B T bs == pat)).length)).sum =
        (majPats.map (fun pat => ((allBits (r * T)).map (fun bs => if runTrials r B T bs == pat then 1 else 0)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro pat _; exact count_filter_as_sum _ _
    rw [h1, h2, sum_swap]
    congr 1
    apply List.map_congr_left
    intro bs _
    have huniq_sum : ∀ (L : List Bits) (x : Bits), L.Nodup →
        (L.map (fun pat => if x == pat then 1 else 0)).sum = if x ∈ L then 1 else 0 := by
      intro L x; induction L with
      | nil => intro _; simp
      | cons a rest ihL =>
        intro hnd; rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
        simp only [List.map_cons, List.sum_cons, ihL hrest]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hbeq : (x == a) = false := beq_false_of_ne hxa
          simp [hbeq, hxa]
    rw [huniq_sum majPats (runTrials r B T bs) (list_nodup_filter _ _ (allBits_nodup T))]
    have hmem_iff : runTrials r B T bs ∈ majPats ↔ majPred r s B bs = true := by
      simp only [majPats, List.mem_filter, mem_allBits_iff, hrun_len T bs, true_and, majPred, T]
    by_cases hm : majPred r s B bs = true
    · have h1 := hmem_iff.mpr hm; simp [hm, h1]
    · have h1 : runTrials r B T bs ∉ majPats := fun h => hm (hmem_iff.mp h)
      have hf : majPred r s B bs = false := by cases hb : majPred r s B bs; rfl; exact absurd hb hm
      simp [hf, h1]
  -- Bound EVERY pattern `pat ∈ majPats` after multiplying by `3 * 9 ^ s`!
  have hpat_bound : ∀ pat ∈ majPats,
      3 * 9 ^ s * ((allBits (r * T)).filter (fun bs => runTrials r B T bs == pat)).length ≤
      2 ^ s * N ^ T := by
    intro pat hpat
    rcases List.mem_filter.mp hpat with ⟨hpm, hge⟩
    have hplen : pat.length = T := (mem_allBits_iff T pat).mp hpm
    have hj_ge : countTrues pat ≥ s + 1 := of_decide_eq_true hge
    have hj_le : countTrues pat ≤ T := by
      have hgen : ∀ L : List Bool, countTrues L ≤ L.length := by
        intro L; induction L with | nil => simp [countTrues] | cons x xs ihL => simp only [countTrues, List.length_cons]; cases x <;> simp <;> omega
      rw [← hplen]; exact hgen pat
    rw [count_trials_pattern r B T pat hplen]
    let j := countTrues pat
    -- Since `e ≤ c` and `j ≥ s + 1`, `e ^ j * c ^ (T - j) ≤ e ^ (s + 1) * c ^ s`!
    have hpow_mono : e ^ j * c ^ (T - j) ≤ e ^ (s + 1) * c ^ s := by
      have hj_split : j = (s + 1) + (j - (s + 1)) := by omega
      have hs_split : s = (T - j) + (j - (s + 1)) := by omega
      have h1 : e ^ (j - (s + 1)) ≤ c ^ (j - (s + 1)) := Nat.pow_le_pow_left he_le_c _
      calc e ^ j * c ^ (T - j)
          = (e ^ (s + 1) * e ^ (j - (s + 1))) * c ^ (T - j) := by rw [← Nat.pow_add, ← hj_split]
        _ = (e ^ (s + 1) * c ^ (T - j)) * e ^ (j - (s + 1)) := by ac_rfl
        _ ≤ (e ^ (s + 1) * c ^ (T - j)) * c ^ (j - (s + 1)) := Nat.mul_le_mul_left _ h1
        _ = e ^ (s + 1) * (c ^ (T - j) * c ^ (j - (s + 1))) := by ac_rfl
        _ = e ^ (s + 1) * c ^ s := by rw [← Nat.pow_add, ← hs_split]
    have h9ec : 9 * (e * c) ≤ 2 * N ^ 2 := by rw [hcomp_eq]; exact nine_mul_err_comp_le e N herr
    have hpow9 : (9 * (e * c)) ^ s ≤ (2 * N ^ 2) ^ s := Nat.pow_le_pow_left h9ec s
    have hNT : N * (N ^ 2) ^ s = N ^ T := by
      have h1 : (N ^ 2) ^ s = N ^ (2 * s) := (Nat.pow_mul N 2 s).symm
      rw [h1, Nat.mul_comm, ← Nat.pow_succ]
    calc 3 * 9 ^ s * (e ^ j * c ^ (T - j))
        ≤ 3 * 9 ^ s * (e ^ (s + 1) * c ^ s) := Nat.mul_le_mul_left _ hpow_mono
      _ = (3 * e) * (9 ^ s * (e ^ s * c ^ s)) := by rw [Nat.pow_succ]; ac_rfl
      _ = (3 * e) * (9 * (e * c)) ^ s := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ N * (2 * N ^ 2) ^ s := Nat.mul_le_mul herr hpow9
      _ = 2 ^ s * (N * (N ^ 2) ^ s) := by rw [Nat.mul_pow]; ac_rfl
      _ = 2 ^ s * N ^ T := by rw [hNT]
  have hsum_mul : ∀ (L : List Bits) (k : Nat) (g : Bits → Nat),
      k * (L.map g).sum = (L.map (fun x => k * g x)).sum := by
    intro L k g; induction L with
    | nil => simp
    | cons a rest ihL => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ihL]
  have hsum_le : ∀ (L : List Bits) (g : Bits → Nat) (M : Nat),
      (∀ x ∈ L, g x ≤ M) → (L.map g).sum ≤ L.length * M := by
    intro L g M; induction L with
    | nil => intro _; simp
    | cons a rest ihL =>
      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ihL (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega
  rw [hpart, hsum_mul]
  have hbound := hsum_le majPats _ (2 ^ s * N ^ T) hpat_bound
  have hmaj_len : majPats.length = 4 ^ s := count_majority_patterns s
  rw [hmaj_len] at hbound
  have h42 : 4 ^ s * 2 ^ s = 8 ^ s := by rw [← Nat.mul_pow]
  have hNpow : N ^ T = 2 ^ (r * T) := (Nat.pow_mul 2 r T).symm
  calc (majPats.map (fun pat => 3 * 9 ^ s * ((allBits (r * T)).filter (fun bs => runTrials r B T bs == pat)).length)).sum
      ≤ 4 ^ s * (2 ^ s * N ^ T) := hbound
    _ = (4 ^ s * 2 ^ s) * N ^ T := by ac_rfl
    _ = 8 ^ s * 2 ^ (r * T) := by rw [h42, hNpow]

/-- Symmetry of `majPred`: `(!(majPred r s B bs)) = majPred r s (fun x => !(B x)) bs`! -/
theorem not_majPred_eq (r s : Nat) (B : Bits → Bool) (bs : Bits) :
    (!(majPred r s B bs)) = majPred r s (fun x => !(B x)) bs := by
  have hcomp : ∀ (k : Nat) (v : Bits),
      countTrues (runTrials r B k v) + countTrues (runTrials r (fun x => !(B x)) k v) = k := by
    intro k; induction k with
    | zero => intro _; simp [runTrials, countTrues]
    | succ k' ihk =>
      intro v; simp only [runTrials, countTrues]
      have := ihk (v.drop r)
      cases B (v.take r) <;> simp <;> omega
  have hc := hcomp (2 * s + 1) bs
  unfold majPred
  by_cases h1 : countTrues (runTrials r B (2 * s + 1) bs) ≥ s + 1
  · have h2 : ¬(countTrues (runTrials r (fun x => !(B x)) (2 * s + 1) bs) ≥ s + 1) := by omega
    simp [h1, h2]
  · have h2 : countTrues (runTrials r (fun x => !(B x)) (2 * s + 1) bs) ≥ s + 1 := by omega
    simp [h1, h2]

/-- **End-to-End Sipser–Gács–Lautemann from Standard `1/3`-Error `BPP` (`bpp_one_third_in_sigma2_and_pi2`):**
    Given ANY `r`-bit `BPP` predicate `B` (`r ≥ 1`) and any repetition parameter `s` satisfying
    `(2 * (r * (2 * s + 1)) + 2) * 8 ^ s ≤ 3 * 9 ^ s`, letting `m := r * (2 * s + 1)` and
    `A := majPred r s B`:
    - If `3 * |¬B| ≤ 2 ^ r` (standard `≥ 2/3` YES-instance) ⇒ **BOTH `Sigma2Sat m m A` AND `Pi2Sat m m A`**!
    - If `3 * |B| ≤ 2 ^ r` (standard `≤ 1/3` NO-instance) ⇒ **NEITHER `Sigma2Sat m m A` NOR `Pi2Sat m m A`**! -/
theorem bpp_one_third_in_sigma2_and_pi2 (r s : Nat) (hr : r ≥ 1)
    (hs : (2 * (r * (2 * s + 1)) + 2) * 8 ^ s ≤ 3 * 9 ^ s) (B : Bits → Bool) :
    let m := r * (2 * s + 1)
    let A := majPred r s B
    (3 * ((allBits r).filter (fun x => !(B x))).length ≤ 2 ^ r → Sigma2Sat m m A ∧ Pi2Sat m m A) ∧
    (3 * ((allBits r).filter B).length ≤ 2 ^ r → ¬ Sigma2Sat m m A ∧ ¬ Pi2Sat m m A) := by
  intro m A
  have hm1 : m ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have h9pos : 3 * 9 ^ s > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hscale : ∀ err : Nat, 3 * 9 ^ s * err ≤ 8 ^ s * 2 ^ m → (2 * m + 2) * err ≤ 2 ^ m := by
    intro err hamp
    have hmul : (3 * 9 ^ s) * ((2 * m + 2) * err) ≤ (3 * 9 ^ s) * 2 ^ m := by
      calc (3 * 9 ^ s) * ((2 * m + 2) * err)
          = (2 * m + 2) * (3 * 9 ^ s * err) := by ac_rfl
        _ ≤ (2 * m + 2) * (8 ^ s * 2 ^ m) := Nat.mul_le_mul_left _ hamp
        _ = ((2 * m + 2) * 8 ^ s) * 2 ^ m := by ac_rfl
        _ ≤ (3 * 9 ^ s) * 2 ^ m := Nat.mul_le_mul_right _ hs
    exact Nat.le_of_mul_le_mul_left hmul h9pos
  constructor
  · intro hyes
    have hamp := bpp_majority_amplification r s (fun x => !(B x)) hyes
    have hfilt : (allBits m).filter (fun bs => !(A bs)) = (allBits m).filter (majPred r s (fun x => !(B x))) := by
      have hgen : ∀ L : List Bits, L.filter (fun bs => !(A bs)) = L.filter (majPred r s (fun x => !(B x))) := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihL =>
          rw [List.filter_cons, List.filter_cons]
          have hnx : (!(A x)) = majPred r s (fun x => !(B x)) x := not_majPred_eq r s B x
          rw [hnx]
          cases majPred r s (fun x => !(B x)) x <;> simp [ihL]
      exact hgen _
    rw [← hfilt] at hamp
    exact (sipser_gacs_lautemann_sigma2_and_pi2 m hm1 A).1 (hscale _ hamp)
  · intro hno
    have hamp := bpp_majority_amplification r s B hno
    exact (sipser_gacs_lautemann_sigma2_and_pi2 m hm1 A).2 (hscale _ hamp)

/-! ==========================================================================
    SECTION 5: KERNEL-VERIFIED CONCRETE WITNESS
    ========================================================================== -/

/-- Concrete `m = 3`, `k = 2` witness: `A` accepts 7 of 8 3-bit strings (`|¬A| = 1`, `8 * 1^2 = 8 < 64`),
    and the 2-shift tuple `[[false, false, false], [true, true, true]]` covers all of `{0, 1}^3`! -/
def sampleAccept3 (x : Bits) : Bool := !(x == [false, false, false])

theorem sample_lautemann_shift_cover_verified :
    Sigma2Sat 3 2 sampleAccept3 ∧ Pi2Sat 3 2 sampleAccept3 := by
  refine ⟨?_, ?_⟩
  · exact lautemann_covering_lemma 3 2 sampleAccept3 (by decide)
  · intro S hSlen hSbits
    rcases lautemann_non_covering_lemma 3 2 (fun x => !(sampleAccept3 x)) (by decide) S hSlen hSbits with ⟨r, hr, hmiss⟩
    refine ⟨r, hr, fun s hs => ?_⟩
    have := hmiss s hs
    cases hb : sampleAccept3 (xorBits r s)
    · rw [hb] at this; cases this
    · rfl

end SipserGacsLautemannBppSigma2
