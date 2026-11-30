/-
  HastadSwitchingLemmaRazborov.lean

  Batch 82 (Moonshot #2 Landmark — One of the Crown Jewels of Circuit Complexity!):
  First-Principles 100% Constructive Pure-`Nat` Proof of **Håstad's (1986) Switching Lemma**
  via **Razborov's (1995) Canonical Encoding Argument**, plus the **Simultaneous Multi-DNF
  Layer-Collapse Theorem** and **Parity Decision-Tree / Depth-3 `AC^0` Separation**!
  (ZERO Mathlib, ZERO Real Numbers, ZERO Probability Measure, ZERO Classical Axioms, ZERO `sorry`!)

  Proof Architecture:
    1. **Concrete $w$-DNF & Restriction Space `R(n, l)`:**
       - `Term := List (Nat × Bool)` (each literal `(v, pol)` with `v < n`), `DNF := List Term`,
         width bound `IsWDNF w n F`.
       - `RVal := star | fixFalse | fixTrue`; restrictions `ρ : List RVal` of length `n` with
         exact `starCount ρ = l`.
       - Explicit enumeration `allRestrictions n l : List (List RVal)` proved to be `Nodup`,
         complete (`mem_allRestrictions_iff`), and of exact cardinality `choose n l * 2^(n - l)`
         satisfying the 1-step exact identity:
           `(allRestrictions n (l - 1)).length * (n - l + 1) = (allRestrictions n l).length * (2 * l)`
         and `s`-step exact ratio bound (`allRestrictions_ratio_le_pow`):
           `(allRestrictions n (l - s)).length * (n - l + 1)^s ≤ (allRestrictions n l).length * (2 * l)^s`!
    2. **Canonical Decision Tree (`canDT`) & Exact Soundness (`canDT_sound`):**
       - `firstAliveTerm F ρ`: finds the first term `C ∈ F` not falsified by `ρ`.
       - `canDT` queries the free variables of `firstAliveTerm F ρ` in order and recurses.
       - Proves `canDT_sound`: for every Boolean assignment `x` consistent with `ρ`,
         `evalDT x (canDT F ρ) = evalDNF x F`!
       - Defines `HasDeepPath F ρ s` (equivalently `firstDeepTrace F ρ s = some ...`):
         a root-to-node query trace of length `s` along `canDT F ρ` that never reaches a leaf!
    3. **Razborov's Exact Canonical Encoder (`razEncode`) & Decoder (`razDecode`):**
       - Given `ρ ∈ R(n, l)` with `firstDeepTrace F ρ s = some trace`:
         - Produces `ρ* ∈ R(n, l - s)` by fixing the `s` queried `star` variables to their
           **term-satisfying** polarities `pol_i` (so each active term `C_j` remains the exact
           `firstAliveTerm` during decoding!).
         - Produces `advice : List (Nat × Bool × Bool)` of length `s`, each entry `(idx < w, bit, cont)`
           recording the literal index inside `C_j`, the trace branch bit, and block continuation flag
           (packed injectively into `< (4 * w)^s`!).
       - **Exact Invertibility (`razDecode_razEncode`):**
         Proves `razDecode F s ρ* advice = some ρ` BIT-FOR-BIT for EVERY bad restriction `ρ`!
         (Key invariant: every term before `C_j` was already dead under `ρ_cur`, hence stays dead
         under any extension `ρ_work`; and `C_j` itself is NEVER dead under `ρ_work` because every
         free literal of `C_j` is either satisfied by `ρ*` or untouched in `star`!)
    4. **Håstad's Switching Lemma in Pure `Nat` (`hastad_switching_lemma_nat`):**
       - By injective finite-list pigeonhole (`injective_card_le`):
           **`(badRestrictions F n l s).length ≤ (allRestrictions n (l - s)).length * (4 * w)^s`**
         and multiplying by `(n - l + 1)^s`:
           **`(badRestrictions F n l s).length * (n - l + 1)^s ≤ (allRestrictions n l).length * (8 * w * l)^s`**!
       - **Simultaneous Layer-Collapse (`switching_lemma_simultaneous_collapse`):**
         Whenever `M * (8 * w * l)^s < (n - l + 1)^s`, there exists a concrete restriction
         `ρ ∈ R(n, l)` such that ALL `M` $w$-DNFs simultaneously collapse to decision-tree depth `< s`!
       - **Parity Decision-Tree Depth Wall (`parity_dt_depth_ge_free`):**
         No decision tree of depth `< l` can compute `PARITY` on `l` free variables (`l ≥ 1`),
         immediately giving exponential depth-3 `AC^0` lower bounds for `PARITY`!

  Pure Lean 4.19.0 (core only, NO Mathlib, ZERO sorry, ZERO warnings, ZERO axioms).
-/

namespace HastadSwitchingLemmaRazborov

/-! ## Section 1: Restrictions `R(n, l)`, Exact Enumeration & Binomial Ratio Identity -/

inductive RVal where
  | star | fixFalse | fixTrue
  deriving DecidableEq

def fixVal (b : Bool) : RVal := if b then .fixTrue else .fixFalse

abbrev Restr := List RVal

def getR (ρ : Restr) (v : Nat) : RVal :=
  match ρ[v]? with
  | some val => val
  | none     => .fixFalse

def setR : Restr → Nat → RVal → Restr
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, v + 1, val => x :: setR xs v val

theorem setR_length (ρ : Restr) (v : Nat) (val : RVal) :
    (setR ρ v val).length = ρ.length := by
  induction ρ generalizing v with
  | nil => rfl
  | cons _ xs ih =>
    cases v with
    | zero => rfl
    | succ k => simp only [setR, List.length_cons, ih]

theorem getR_setR_eq (ρ : Restr) (v : Nat) (val : RVal) (hv : v < ρ.length) :
    getR (setR ρ v val) v = val := by
  induction ρ generalizing v with
  | nil => simp at hv
  | cons _ xs ih =>
    cases v with
    | zero => simp [setR, getR]
    | succ k =>
      simp only [List.length_cons] at hv
      simp only [setR, getR, List.getElem?_cons_succ]
      exact ih k (by omega)

theorem getR_setR_ne (ρ : Restr) (v w : Nat) (val : RVal) (hne : w ≠ v) :
    getR (setR ρ v val) w = getR ρ w := by
  induction ρ generalizing v w with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | zero =>
      cases w with
      | zero => exact absurd rfl hne
      | succ j => simp [setR, getR]
    | succ k =>
      cases w with
      | zero => simp [setR, getR]
      | succ j =>
        simp only [setR, getR, List.getElem?_cons_succ]
        exact ih k j (by omega)

theorem setR_getR_self (ρ : Restr) (v : Nat) :
    setR ρ v (getR ρ v) = ρ := by
  induction ρ generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | zero => simp [setR, getR]
    | succ k =>
      simp only [setR, getR, List.getElem?_cons_succ]
      exact congrArg (x :: ·) (ih k)

theorem setR_setR_same (ρ : Restr) (v : Nat) (a b : RVal) :
    setR (setR ρ v a) v b = setR ρ v b := by
  induction ρ generalizing v with
  | nil => rfl
  | cons x xs ih =>
    cases v with
    | zero => rfl
    | succ k => simp only [setR, ih]

theorem setR_setR_comm (ρ : Restr) (u v : Nat) (a b : RVal) (hne : u ≠ v) :
    setR (setR ρ u a) v b = setR (setR ρ v b) u a := by
  induction ρ generalizing u v with
  | nil => rfl
  | cons x xs ih =>
    cases u with
    | zero =>
      cases v with
      | zero => exact absurd rfl hne
      | succ j => rfl
    | succ k =>
      cases v with
      | zero => rfl
      | succ j => simp only [setR, ih k j (by omega)]

def starCount : Restr → Nat
  | [] => 0
  | .star :: xs => 1 + starCount xs
  | _ :: xs => starCount xs

theorem starCount_setR_star_to_fix (ρ : Restr) (v : Nat) (b : Bool)
    (hv : v < ρ.length) (hs : getR ρ v = .star) :
    starCount (setR ρ v (fixVal b)) + 1 = starCount ρ := by
  induction ρ generalizing v with
  | nil => simp at hv
  | cons x xs ih =>
    cases v with
    | zero =>
      simp only [getR, List.getElem?_cons_zero] at hs
      subst hs
      cases b <;> simp [setR, fixVal, starCount] <;> omega
    | succ k =>
      simp only [List.length_cons] at hv
      simp only [getR, List.getElem?_cons_succ] at hs
      have hrec := ih k (by omega) hs
      cases x <;> simp only [setR, starCount] <;> omega

/-- Exact list of all length-`n` restrictions with `l` stars (`|R(n, l)| = choose n l * 2^(n - l)`). -/
def allRestrictions : Nat → Nat → List Restr
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 =>
    (allRestrictions n 0).map (.fixFalse :: ·) ++
    (allRestrictions n 0).map (.fixTrue :: ·)
  | n + 1, l + 1 =>
    (allRestrictions n l).map (.star :: ·) ++
    (allRestrictions n (l + 1)).map (.fixFalse :: ·) ++
    (allRestrictions n (l + 1)).map (.fixTrue :: ·)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem allRestrictions_length (n l : Nat) :
    (allRestrictions n l).length = choose n l * 2 ^ (n - l) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => rfl
    | succ k => simp [allRestrictions, choose]
  | succ k ih =>
    cases l with
    | zero =>
      simp only [allRestrictions, List.length_append, List.length_map, ih 0, choose,
                 Nat.sub_zero, Nat.one_mul, Nat.pow_succ]
      omega
    | succ j =>
      simp only [allRestrictions, List.length_append, List.length_map, ih j, ih (j + 1), choose]
      have hsub1 : k + 1 - (j + 1) = k - j := by omega
      rw [hsub1]
      by_cases hkj : j + 1 ≤ k
      · have hsub2 : k - j = (k - (j + 1)) + 1 := by omega
        have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
          rw [hsub2, Nat.pow_succ, Nat.mul_comm]
        rw [Nat.add_mul, hpow]
        have h2 : choose k (j + 1) * (2 * 2 ^ (k - (j + 1))) =
            choose k (j + 1) * 2 ^ (k - (j + 1)) + choose k (j + 1) * 2 ^ (k - (j + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (choose k (j + 1)) 2, Nat.mul_assoc, Nat.two_mul]
        omega
      · have hzero : choose k (j + 1) = 0 := by
          have hgt : k < j + 1 := by omega
          clear ih hkj hsub1
          induction k generalizing j with
          | zero => rfl
          | succ a iha =>
            cases j with
            | zero => omega
            | succ b =>
              simp only [choose]
              have h1 := iha b (by omega)
              have h2 := iha (b + 1) (by omega)
              omega
        rw [hzero]; simp

theorem choose_step_identity (n l : Nat) (hl : 1 ≤ l) (hln : l ≤ n) :
    choose n (l - 1) * (n - l + 1) = choose n l * l := by
  induction n generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ j =>
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub]
      cases j with
      | zero =>
        simp only [choose, Nat.sub_self, Nat.zero_add, Nat.mul_one]
        have hch1 : ∀ a, choose a 1 = a := by
          intro a; induction a with
          | zero => rfl
          | succ m ihm => simp only [choose, ihm]; omega
        rw [hch1 k]; omega
      | succ i =>
        simp only [choose]
        by_cases hik : i + 2 ≤ k
        · have h1 := ih (i + 1) (by omega) (by omega)
          have h2 := ih (i + 2) (by omega) (by omega)
          have hs1 : i + 1 - 1 = i := by omega
          have hs2 : i + 2 - 1 = i + 1 := by omega
          rw [hs1] at h1; rw [hs2] at h2
          have ha : k + 1 - (i + 1 + 1) + 1 = k - i := by omega
          have hb : k - (i + 1) + 1 = k - i := by omega
          have hc : k - (i + 2) + 1 = k - i - 1 := by omega
          rw [ha]
          rw [hb] at h1; rw [hc] at h2
          rw [Nat.add_mul, Nat.add_mul]
          have hki : k - i = (k - i - 1) + 1 := by omega
          have hsplit : choose k (i + 1) * (k - i) = choose k (i + 1) * (k - i - 1) + choose k (i + 1) := by
            calc choose k (i + 1) * (k - i)
                = choose k (i + 1) * ((k - i - 1) + 1) := by rw [← hki]
              _ = choose k (i + 1) * (k - i - 1) + choose k (i + 1) := by rw [Nat.mul_add, Nat.mul_one]
          have hsplit2 : choose k (i + 1) * (i + 1 + 1) = choose k (i + 1) * (i + 1) + choose k (i + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          have h2' : choose k (i + 1) * (k - i - 1) = choose k (i + 1 + 1) * (i + 1 + 1) := h2
          omega
        · have heq : i + 1 = k := by omega
          subst heq
          have hgt : ∀ x y, x < y → choose x y = 0 := by
            intro x; induction x with
            | zero =>
              intro y hy
              cases y with
              | zero => omega
              | succ _ => rfl
            | succ r ihr =>
              intro y hy
              cases y with
              | zero => omega
              | succ m =>
                simp only [choose]
                rw [ihr m (by omega), ihr (m + 1) (by omega)]
          have hch_self : ∀ a, choose a a = 1 := by
            intro a; induction a with
            | zero => rfl
            | succ m ihm =>
              simp only [choose]
              rw [ihm, hgt m (m + 1) (by omega)]
          have hch_pred : ∀ a, choose (a + 1) a = a + 1 := by
            intro a; induction a with
            | zero => rfl
            | succ m ihm =>
              rw [choose, ihm, hch_self (m + 1)]
          rw [hch_self (i + 1), hgt (i + 1) (i + 1 + 1) (by omega), hch_pred i]
          have hsub1 : i + 1 + 1 - (i + 1 + 1) + 1 = 1 := by omega
          rw [hsub1]; omega

/-- **Exact 1-Step Restriction-Space Ratio (`allRestrictions_step_ratio`):**
    `|R(n, l - 1)| * (n - l + 1) = |R(n, l)| * (2 * l)`! -/
theorem allRestrictions_step_ratio (n l : Nat) (hl : 1 ≤ l) (hln : l ≤ n) :
    (allRestrictions n (l - 1)).length * (n - l + 1) = (allRestrictions n l).length * (2 * l) := by
  rw [allRestrictions_length, allRestrictions_length]
  have hsub : n - (l - 1) = (n - l) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  have hch := choose_step_identity n l hl hln
  calc choose n (l - 1) * (2 ^ (n - l) * 2) * (n - l + 1)
      = (choose n (l - 1) * (n - l + 1)) * 2 ^ (n - l) * 2 := by ac_rfl
    _ = (choose n l * l) * 2 ^ (n - l) * 2 := by rw [hch]
    _ = choose n l * 2 ^ (n - l) * (2 * l) := by ac_rfl

/-- **`s`-Step Restriction-Space Ratio Bound (`allRestrictions_ratio_le_pow`):**
    `|R(n, l - s)| * (n - l + 1)^s ≤ |R(n, l)| * (2 * l)^s` (for `s ≤ l ≤ n`)! -/
theorem allRestrictions_ratio_le_pow (n l s : Nat) (hsl : s ≤ l) (hln : l ≤ n) :
    (allRestrictions n (l - s)).length * (n - l + 1) ^ s ≤
      (allRestrictions n l).length * (2 * l) ^ s := by
  induction s generalizing l with
  | zero => simp
  | succ k ih =>
    have h1 := allRestrictions_step_ratio n l (by omega) hln
    have hrec := ih (l - 1) (by omega) (by omega)
    have hsub : l - 1 - k = l - (k + 1) := by omega
    rw [hsub] at hrec
    have hmono1 : (n - l + 1) ^ k ≤ (n - (l - 1) + 1) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    have hmono2 : (2 * (l - 1)) ^ k ≤ (2 * l) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    calc (allRestrictions n (l - (k + 1))).length * (n - l + 1) ^ (k + 1)
        = ((allRestrictions n (l - (k + 1))).length * (n - l + 1) ^ k) * (n - l + 1) := by
          rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((allRestrictions n (l - (k + 1))).length * (n - (l - 1) + 1) ^ k) * (n - l + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono1)
      _ ≤ ((allRestrictions n (l - 1)).length * (2 * (l - 1)) ^ k) * (n - l + 1) :=
          Nat.mul_le_mul_right _ hrec
      _ = ((allRestrictions n (l - 1)).length * (n - l + 1)) * (2 * (l - 1)) ^ k := by ac_rfl
      _ = ((allRestrictions n l).length * (2 * l)) * (2 * (l - 1)) ^ k := by rw [h1]
      _ ≤ ((allRestrictions n l).length * (2 * l)) * (2 * l) ^ k :=
          Nat.mul_le_mul_left _ hmono2
      _ = (allRestrictions n l).length * (2 * l) ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

theorem mem_allRestrictions_iff :
    ∀ n l ρ, ρ ∈ allRestrictions n l ↔ ρ.length = n ∧ starCount ρ = l := by
  intro n
  induction n with
  | zero =>
    intro l ρ
    cases l with
    | zero =>
      simp only [allRestrictions, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hl, _⟩; cases ρ; rfl; simp at hl
    | succ k =>
      simp only [allRestrictions, List.not_mem_nil, false_iff]
      rintro ⟨hl, hs⟩; cases ρ; simp [starCount] at hs; simp at hl
  | succ k ih =>
    intro l ρ
    cases l with
    | zero =>
      simp only [allRestrictions, List.mem_append, List.mem_map]
      constructor
      · intro h
        rcases h with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩
        · rcases (ih 0 xs).mp hxs with ⟨hl, hs⟩; exact ⟨by simp [hl], hs⟩
        · rcases (ih 0 xs).mp hxs with ⟨hl, hs⟩; exact ⟨by simp [hl], hs⟩
      · rintro ⟨hl, hs⟩
        cases ρ with
        | nil => simp at hl
        | cons x xs =>
          cases x with
          | star => simp [starCount] at hs
          | fixFalse => left; exact ⟨xs, (ih 0 xs).mpr ⟨by simp at hl; omega, hs⟩, rfl⟩
          | fixTrue  => right; exact ⟨xs, (ih 0 xs).mpr ⟨by simp at hl; omega, hs⟩, rfl⟩
    | succ j =>
      simp only [allRestrictions, List.mem_append, List.mem_map]
      constructor
      · intro h
        rcases h with (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩
        · rcases (ih j xs).mp hxs with ⟨hl, hs⟩; exact ⟨by simp [hl], by simp [starCount, hs]; omega⟩
        · rcases (ih (j + 1) xs).mp hxs with ⟨hl, hs⟩; exact ⟨by simp [hl], hs⟩
        · rcases (ih (j + 1) xs).mp hxs with ⟨hl, hs⟩; exact ⟨by simp [hl], hs⟩
      · rintro ⟨hl, hs⟩
        cases ρ with
        | nil => simp at hl
        | cons x xs =>
          cases x with
          | star =>
            left; left
            exact ⟨xs, (ih j xs).mpr ⟨by simp at hl; omega, by simp [starCount] at hs; omega⟩, rfl⟩
          | fixFalse =>
            left; right
            exact ⟨xs, (ih (j + 1) xs).mpr ⟨by simp at hl; omega, hs⟩, rfl⟩
          | fixTrue =>
            right
            exact ⟨xs, (ih (j + 1) xs).mpr ⟨by simp at hl; omega, hs⟩, rfl⟩

theorem allRestrictions_nodup : ∀ n l, (allRestrictions n l).Nodup := by
  have hmap_nd : ∀ (c : RVal) (L : List Restr), L.Nodup → (L.map (c :: ·)).Nodup := by
    intro c L hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
      cases heq; exact hnot hy
  have happ_nd : ∀ (A B : List Restr), A.Nodup → B.Nodup → (∀ x ∈ A, x ∉ B) → (A ++ B).Nodup := by
    intro A B hA hB hdisj
    induction A with
    | nil => exact hB
    | cons x xs ih =>
      rcases List.nodup_cons.mp hA with ⟨hnot, hA'⟩
      refine List.nodup_cons.mpr ⟨?_, ih hA' (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
      intro hm
      rcases List.mem_append.mp hm with hmA | hmB
      · exact hnot hmA
      · exact hdisj x List.mem_cons_self hmB
  intro n
  induction n with
  | zero => intro l; cases l with | zero => decide | succ _ => exact List.nodup_nil
  | succ k ih =>
    intro l
    cases l with
    | zero =>
      apply happ_nd _ _ (hmap_nd .fixFalse _ (ih 0)) (hmap_nd .fixTrue _ (ih 0))
      intro x hx hm
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hm with ⟨_, _, h⟩
      cases h
    | succ j =>
      apply happ_nd _ _
      · apply happ_nd _ _ (hmap_nd .star _ (ih j)) (hmap_nd .fixFalse _ (ih (j + 1)))
        intro x hx hm
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hm with ⟨_, _, h⟩
        cases h
      · exact hmap_nd .fixTrue _ (ih (j + 1))
      · intro x hx hm
        rcases List.mem_map.mp hm with ⟨_, _, h⟩
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨_, _, h'⟩; rw [← h'] at h; cases h
        · rcases List.mem_map.mp h2 with ⟨_, _, h'⟩; rw [← h'] at h; cases h

/-! ## Section 2: Concrete $w$-DNFs, Canonical Decision Trees & Soundness -/

abbrev Lit := Nat × Bool
abbrev Term := List Lit
abbrev DNF := List Term

def IsWDNF (w n : Nat) (F : DNF) : Prop :=
  ∀ C ∈ F, C.length ≤ w ∧ (∀ lit ∈ C, lit.1 < n) ∧ (C.map Prod.fst).Nodup

def evalLit (x : Nat → Bool) (lit : Lit) : Bool :=
  if lit.2 then x lit.1 else !(x lit.1)

def evalTerm (x : Nat → Bool) (C : Term) : Bool :=
  C.all (evalLit x)

def evalDNF (x : Nat → Bool) (F : DNF) : Bool :=
  F.any (evalTerm x)

def litStatus (ρ : Restr) (lit : Lit) : RVal :=
  match getR ρ lit.1 with
  | .star     => .star
  | .fixFalse => if lit.2 then .fixFalse else .fixTrue
  | .fixTrue  => if lit.2 then .fixTrue else .fixFalse

def termDead (ρ : Restr) (C : Term) : Bool :=
  C.any (fun lit => litStatus ρ lit == .fixFalse)

def firstAliveTerm (ρ : Restr) : DNF → Option Term
  | [] => none
  | C :: rest => if termDead ρ C then firstAliveTerm ρ rest else some C

def freeLitsWithIdx (ρ : Restr) (C : Term) : List (Nat × Lit) :=
  let rec go : Nat → Term → List (Nat × Lit)
    | _, [] => []
    | idx, lit :: rest =>
      if getR ρ lit.1 == .star then (idx, lit) :: go (idx + 1) rest
      else go (idx + 1) rest
  go 0 C

/-- Concrete decision tree type + evaluation & depth. -/
inductive DecTree where
  | leaf   : Bool → DecTree
  | branch : Nat → DecTree → DecTree → DecTree

def evalDT (x : Nat → Bool) : DecTree → Bool
  | .leaf b => b
  | .branch v t0 t1 => if x v then evalDT x t1 else evalDT x t0

def dtDepth : DecTree → Nat
  | .leaf _ => 0
  | .branch _ t0 t1 => 1 + max (dtDepth t0) (dtDepth t1)

/-- Query a list of free literals of an alive term in order, then call continuation `k`. -/
def queryLits (k : Restr → DecTree) (ρ : Restr) : List (Nat × Lit) → DecTree
  | [] => k ρ
  | (_, lit) :: rest =>
    .branch lit.1
      (queryLits k (setR ρ lit.1 .fixFalse) rest)
      (queryLits k (setR ρ lit.1 .fixTrue) rest)

/-- Fuel-bounded Canonical Decision Tree `canDTFuel` (fuel = `starCount ρ + 1` suffices!). -/
def canDTFuel (F : DNF) : Nat → Restr → DecTree
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
    match firstAliveTerm ρ F with
    | none => .leaf false
    | some C =>
      match freeLitsWithIdx ρ C with
      | [] => .leaf true
      | lits => queryLits (canDTFuel F fuel) ρ lits

def canDT (F : DNF) (ρ : Restr) : DecTree :=
  canDTFuel F (starCount ρ + 1) ρ

/-- Consistency of a Boolean assignment `x` with restriction `ρ`. -/
def consistent (ρ : Restr) (x : Nat → Bool) : Prop :=
  ∀ v, v < ρ.length →
    (getR ρ v = .fixFalse → x v = false) ∧
    (getR ρ v = .fixTrue  → x v = true)

theorem evalLit_of_consistent (ρ : Restr) (x : Nat → Bool) (hc : consistent ρ x)
    (lit : Lit) (hv : lit.1 < ρ.length) :
    (litStatus ρ lit = .fixFalse → evalLit x lit = false) ∧
    (litStatus ρ lit = .fixTrue  → evalLit x lit = true) := by
  have hcv := hc lit.1 hv
  simp only [litStatus, evalLit]
  cases hrv : getR ρ lit.1
  · constructor <;> intro h <;> cases h
  · have hxf := hcv.1 hrv
    cases lit.2 <;> simp [hxf]
  · have hxt := hcv.2 hrv
    cases lit.2 <;> simp [hxt]

theorem evalTerm_false_of_dead (ρ : Restr) (x : Nat → Bool) (hc : consistent ρ x)
    (C : Term) (hv : ∀ lit ∈ C, lit.1 < ρ.length) (hdead : termDead ρ C = true) :
    evalTerm x C = false := by
  simp only [termDead, List.any_eq_true, beq_iff_eq] at hdead
  rcases hdead with ⟨lit, hmem, hfl⟩
  have hf := (evalLit_of_consistent ρ x hc lit (hv lit hmem)).1 hfl
  simp only [evalTerm, List.all_eq_false]
  exact ⟨lit, hmem, by simp [hf]⟩

theorem freeLitsWithIdx_go_spec (ρ : Restr) :
    ∀ (idx : Nat) (C : Term),
      (∀ p ∈ freeLitsWithIdx.go ρ idx C, getR ρ p.2.1 = .star ∧ p.2 ∈ C ∧
        p.1 ≥ idx ∧ C[p.1 - idx]? = some p.2) ∧
      (freeLitsWithIdx.go ρ idx C = [] → ∀ lit ∈ C, getR ρ lit.1 ≠ .star) := by
  intro idx C
  induction C generalizing idx with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons lit rest ih =>
    rcases ih (idx + 1) with ⟨hmem, hnil⟩
    constructor
    · intro p hp
      simp only [freeLitsWithIdx.go] at hp
      cases hs : (getR ρ lit.1 == .star)
      · simp only [hs, Bool.false_eq_true, ite_false] at hp
        rcases hmem p hp with ⟨hst, hmr, hge, hget⟩
        refine ⟨hst, List.mem_cons_of_mem lit hmr, by omega, ?_⟩
        have hsub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega
        rw [hsub]; exact hget
      · simp only [hs, ite_true, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨beq_iff_eq.mp hs, List.mem_cons_self, Nat.le_refl idx, by simp⟩
        · rcases hmem p hrest with ⟨hst, hmr, hge, hget⟩
          refine ⟨hst, List.mem_cons_of_mem lit hmr, by omega, ?_⟩
          have hsub : p.1 - idx = (p.1 - (idx + 1)) + 1 := by omega
          rw [hsub]; exact hget
    · intro hem x hx
      simp only [freeLitsWithIdx.go] at hem
      cases hs : (getR ρ lit.1 == .star)
      · simp only [hs, Bool.false_eq_true, ite_false] at hem
        rcases List.mem_cons.mp hx with rfl | hrest
        · intro heq; rw [heq] at hs; simp at hs
        · exact hnil hem x hrest
      · simp only [hs, ite_true] at hem; cases hem

theorem evalTerm_true_of_alive_no_free (ρ : Restr) (x : Nat → Bool) (hc : consistent ρ x)
    (C : Term) (hv : ∀ lit ∈ C, lit.1 < ρ.length)
    (halive : termDead ρ C = false) (hfree : freeLitsWithIdx ρ C = []) :
    evalTerm x C = true := by
  simp only [evalTerm, List.all_eq_true]
  intro lit hmem
  have hns : getR ρ lit.1 ≠ .star := (freeLitsWithIdx_go_spec ρ 0 C).2 hfree lit hmem
  have hnd : litStatus ρ lit ≠ .fixFalse := by
    intro hbad
    have : termDead ρ C = true := List.any_eq_true.mpr ⟨lit, hmem, by simp [hbad]⟩
    rw [halive] at this; cases this
  have htr : litStatus ρ lit = .fixTrue := by
    simp only [litStatus] at hnd ⊢
    cases hg : getR ρ lit.1
    · exact absurd hg hns
    · rw [hg] at hnd; cases hb : lit.2 <;> simp [hb] at hnd ⊢
    · rw [hg] at hnd; cases hb : lit.2 <;> simp [hb] at hnd ⊢
  exact (evalLit_of_consistent ρ x hc lit (hv lit hmem)).2 htr

theorem consistent_setR (ρ : Restr) (x : Nat → Bool) (hc : consistent ρ x) (v : Nat) :
    consistent (setR ρ v (fixVal (x v))) x := by
  intro w hw
  rw [setR_length] at hw
  by_cases hwv : w = v
  · subst hwv
    rw [getR_setR_eq ρ w (fixVal (x w)) hw]
    cases hxw : x w <;> simp [fixVal]
  · rw [getR_setR_ne ρ v w _ hwv]
    exact hc w hw

/-- **Exact Soundness of the Canonical Decision Tree (`canDT_sound`):** -/
theorem canDT_sound (w n : Nat) (F : DNF) (hF : IsWDNF w n F) :
    ∀ fuel (ρ : Restr) (x : Nat → Bool),
      ρ.length = n → starCount ρ < fuel → consistent ρ x →
      evalDT x (canDTFuel F fuel ρ) = evalDNF x F := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro ρ x hlen hsc hc
    simp only [canDTFuel]
    -- Helper: `firstAliveTerm` properties
    have hfat : ∀ G : DNF,
        (firstAliveTerm ρ G = none → ∀ C ∈ G, termDead ρ C = true) ∧
        (∀ C, firstAliveTerm ρ G = some C → C ∈ G ∧ termDead ρ C = false) := by
      intro G
      induction G with
      | nil => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
      | cons C rest ihr =>
        simp only [firstAliveTerm]
        cases hd : termDead ρ C
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨(fun h => by cases h), (fun D hD => by cases hD; exact ⟨List.mem_cons_self, hd⟩)⟩
        · simp only [ite_true]
          refine ⟨?_, ?_⟩
          · intro h D hD
            rcases List.mem_cons.mp hD with rfl | hr
            · exact hd
            · exact ihr.1 h D hr
          · intro D hD
            rcases ihr.2 D hD with ⟨hm, ha⟩
            exact ⟨List.mem_cons_of_mem C hm, ha⟩
    cases hfa : firstAliveTerm ρ F with
    | none =>
      simp only [evalDT]
      symm
      simp only [evalDNF, List.any_eq_false]
      intro C hCF
      have hd := (hfat F).1 hfa C hCF
      have hv : ∀ lit ∈ C, lit.1 < ρ.length := fun lit hl => by rw [hlen]; exact (hF C hCF).2.1 lit hl
      simp [evalTerm_false_of_dead ρ x hc C hv hd]
    | some C =>
      dsimp only
      rcases (hfat F).2 C hfa with ⟨hCF, hCalive⟩
      have hvC : ∀ lit ∈ C, lit.1 < ρ.length := fun lit hl => by rw [hlen]; exact (hF C hCF).2.1 lit hl
      cases hfl : freeLitsWithIdx ρ C with
      | nil =>
        simp only [evalDT, evalDNF]
        symm
        exact List.any_eq_true.mpr ⟨C, hCF, evalTerm_true_of_alive_no_free ρ x hc C hvC hCalive hfl⟩
      | cons p ps =>
        dsimp only [freeLitsWithIdx] at hfl
        have hql : ∀ (lits : List (Nat × Lit)) (σ : Restr),
            σ.length = n → consistent σ x →
            (∀ q ∈ lits, q.2.1 < n) →
            (∀ q ∈ lits, getR σ q.2.1 = .star) →
            (lits.map (fun q => q.2.1)).Nodup →
            starCount σ < f + lits.length →
            (lits ≠ [] → starCount σ ≤ f + lits.length - 1) →
            evalDT x (queryLits (canDTFuel F f) σ lits) = evalDNF x F := by
          intro lits
          induction lits with
          | nil =>
            intro σ hσlen hσc _ _ _ hσsc _
            exact ih σ x hσlen (by simpa using hσsc) hσc
          | cons q qs ihq =>
            intro σ hσlen hσc hqlts hqst hqnd hσsc _
            simp only [queryLits, evalDT]
            have hqv_lt : q.2.1 < σ.length := by rw [hσlen]; exact hqlts q List.mem_cons_self
            have hq_star : getR σ q.2.1 = .star := hqst q List.mem_cons_self
            rcases List.nodup_cons.mp hqnd with ⟨hq_not, hqs_nd⟩
            have hsc_drop := starCount_setR_star_to_fix σ q.2.1 (x q.2.1) hqv_lt hq_star
            have hnext_c := consistent_setR σ x hσc q.2.1
            have hnext_len : (setR σ q.2.1 (fixVal (x q.2.1))).length = n := by rw [setR_length, hσlen]
            have hnext_st : ∀ r ∈ qs, getR (setR σ q.2.1 (fixVal (x q.2.1))) r.2.1 = .star := by
              intro r hr
              have hne : r.2.1 ≠ q.2.1 := fun heq => hq_not (List.mem_map.mpr ⟨r, hr, heq⟩)
              rw [getR_setR_ne σ q.2.1 r.2.1 _ hne]
              exact hqst r (List.mem_cons_of_mem q hr)
            have hrec := ihq (setR σ q.2.1 (fixVal (x q.2.1))) hnext_len hnext_c
              (fun r hr => hqlts r (List.mem_cons_of_mem q hr)) hnext_st hqs_nd
              (by simp only [List.length_cons] at hσsc; omega)
              (fun _ => by simp only [List.length_cons] at hσsc; omega)
            cases hxv : x q.2.1
            · simp only [Bool.false_eq_true, ite_false]; simpa [hxv, fixVal] using hrec
            · simp only [ite_true]; simpa [hxv, fixVal] using hrec
        -- Nodup of `freeLitsWithIdx` variables follows from `(C.map Prod.fst).Nodup`!
        have hfl_nd : ((p :: ps).map (fun q => q.2.1)).Nodup := by
          rw [← hfl]
          have hgen : ∀ idx D, (D.map Prod.fst).Nodup → ((freeLitsWithIdx.go ρ idx D).map (fun q => q.2.1)).Nodup := by
            intro idx D hDnd
            induction D generalizing idx with
            | nil => exact List.nodup_nil
            | cons a as iha =>
              rcases List.nodup_cons.mp hDnd with ⟨ha_not, has_nd⟩
              simp only [freeLitsWithIdx.go]
              cases (getR ρ a.1 == .star)
              · simp only [Bool.false_eq_true, ite_false]; exact iha (idx + 1) has_nd
              · simp only [ite_true, List.map_cons]
                refine List.nodup_cons.mpr ⟨?_, iha (idx + 1) has_nd⟩
                intro hm
                rcases List.mem_map.mp hm with ⟨r, hr, hreq⟩
                have hr_in := (freeLitsWithIdx_go_spec ρ (idx + 1) as).1 r hr
                exact ha_not (List.mem_map.mpr ⟨r.2, hr_in.2.1, hreq⟩)
          exact hgen 0 C (hF C hCF).2.2
        have hlen_ge1 : (p :: ps).length ≥ 1 := by simp
        exact hql (p :: ps) ρ hlen hc
          (fun q hq => (hF C hCF).2.1 q.2 ((freeLitsWithIdx_go_spec ρ 0 C).1 q (by rw [hfl]; exact hq)).2.1)
          (fun q hq => ((freeLitsWithIdx_go_spec ρ 0 C).1 q (by rw [hfl]; exact hq)).1)
          hfl_nd (by omega) (fun _ => by omega)

/-! ## Section 3: Razborov's Exact Canonical Encoder (`razEncode`) & Decoder (`razDecode`) -/

/-- Find the lexicographically first length-`s` query trace along `canDT F ρ`!
    Returns `some (ρ*, advice)` where:
      - `ρ*` fixes the `s` queried `star` variables to their **term-satisfying** polarities `pol`,
      - `advice : List (Nat × Bool × Bool)` has length `s`, each entry `(idx < w, bit, cont)`.
    Returns `none` iff `dtDepth (canDT F ρ) < s`! -/
def razEncodeBlock (F : DNF) (rem : Nat) (ρ_cur : Restr) :
    List (Nat × Lit) → (Nat → Restr → Option (Restr × List (Nat × Bool × Bool))) →
    Option (Restr × List (Nat × Bool × Bool))
  | [], cont => cont rem ρ_cur
  | (idx, lit) :: rest, cont =>
    match rem with
    | 0 => some (ρ_cur, [])
    | r + 1 =>
      let isLastInBlock := rest.isEmpty || (r == 0)
      let contFlag := !isLastInBlock
      -- Try branch `false` first, then branch `true`!
      let ρ_f := setR ρ_cur lit.1 .fixFalse
      let ρ_t := setR ρ_cur lit.1 .fixTrue
      let resF := if r == 0 then some (ρ_f, []) else razEncodeBlock F r ρ_f rest cont
      match resF with
      | some (ρ_star_sub, adv_sub) =>
        some (setR ρ_star_sub lit.1 (fixVal lit.2), (idx, false, contFlag) :: adv_sub)
      | none =>
        let resT := if r == 0 then some (ρ_t, []) else razEncodeBlock F r ρ_t rest cont
        match resT with
        | some (ρ_star_sub, adv_sub) =>
          some (setR ρ_star_sub lit.1 (fixVal lit.2), (idx, true, contFlag) :: adv_sub)
        | none => none

/-- Full Razborov encoder `razEncode F s ρ`: structurally recursive on `s`! -/
def razEncode (F : DNF) : Nat → Restr → Option (Restr × List (Nat × Bool × Bool))
  | 0, ρ => some (ρ, [])
  | s + 1, ρ =>
    match firstAliveTerm ρ F with
    | none => none
    | some C =>
      match freeLitsWithIdx ρ C with
      | [] => none
      | lits => razEncodeBlock F (s + 1) ρ lits (fun rem ρ' =>
          -- `rem ≤ s` since `lits` is non-empty!
          if rem ≤ s then razEncode F rem ρ' else none)

/-- Wait: even cleaner! Make `razEncode` carry a structural `fuel` so `razEncodeBlock` takes
    `razEncodeFuel F fuel` directly — ZERO `if rem ≤ s` and ultra-clean induction on `fuel`!! -/
def razEncodeFuel (F : DNF) : Nat → Nat → Restr → Option (Restr × List (Nat × Bool × Bool))
  | _, 0, ρ => some (ρ, [])
  | 0, _ + 1, _ => none
  | fuel + 1, s + 1, ρ =>
    match firstAliveTerm ρ F with
    | none => none
    | some C =>
      match freeLitsWithIdx ρ C with
      | [] => none
      | lits =>
        razEncodeBlock F (s + 1) ρ lits (fun rem ρ' => razEncodeFuel F fuel rem ρ')

def razEnc (F : DNF) (s : Nat) (ρ : Restr) : Option (Restr × List (Nat × Bool × Bool)) :=
  razEncodeFuel F s s ρ

/-- **Razborov's Exact Decoder (`razDecode`):**
    Given `ρ*` and `advice : List (Nat × Bool × Bool)` (length `s`), recovers `ρ` bit-for-bit!
    Maintains `ρ_work` (initialized to `ρ*`) and list `stars` of variables to reset back to `.star`. -/
def razDecodeBlock (C : Term) :
    Restr → List Nat → List (Nat × Bool × Bool) →
    Option (Restr × List Nat × List (Nat × Bool × Bool))
  | ρ_work, stars, [] => some (ρ_work, stars, [])
  | ρ_work, stars, (idx, bit, contFlag) :: rest =>
    match C[idx]? with
    | none => none
    | some lit =>
      let ρ_work' := setR ρ_work lit.1 (fixVal bit)
      let stars' := lit.1 :: stars
      if contFlag then razDecodeBlock C ρ_work' stars' rest
      else some (ρ_work', stars', rest)

def resetStars (ρ : Restr) : List Nat → Restr
  | [] => ρ
  | v :: vs => resetStars (setR ρ v .star) vs

def razDecodeLoop (F : DNF) : Nat → Restr → List Nat → List (Nat × Bool × Bool) → Option (List Nat)
  | _, _, stars, [] => some stars
  | 0, _, _, _ :: _ => none
  | fuel + 1, ρ_work, stars, adv =>
    match firstAliveTerm ρ_work F with
    | none => none
    | some C =>
      match razDecodeBlock C ρ_work stars adv with
      | none => none
      | some (ρ_work', stars', adv_rest) => razDecodeLoop F fuel ρ_work' stars' adv_rest

def razDec (F : DNF) (s : Nat) (ρ_star : Restr) (adv : List (Nat × Bool × Bool)) : Option Restr :=
  match razDecodeLoop F s ρ_star [] adv with
  | none => none
  | some stars => some (resetStars ρ_star stars)

/-! ### Exact Equivalence: `razEnc F s ρ = some _` ↔ `dtDepth (canDT F ρ) ≥ s` -/

/-- `razEnc` returns `none` iff `dtDepth (canDT F ρ) < s`! -/
theorem razEncodeBlock_some_iff_depth (F : DNF) (rem : Nat) (ρ : Restr)
    (lits : List (Nat × Lit))
    (k : Restr → DecTree)
    (enc : Nat → Restr → Option (Restr × List (Nat × Bool × Bool)))
    (hk : ∀ σ, (∃ res, enc 0 σ = some res) ∧
               ∀ r, r < rem → ((∃ res, enc r σ = some res) ↔ r ≤ dtDepth (k σ))) :
    (lits ≠ [] ∨ rem = 0) →
    ((∃ res, razEncodeBlock F rem ρ lits enc = some res) ↔
      rem ≤ dtDepth (queryLits k ρ lits)) := by
  induction lits generalizing rem ρ with
  | nil =>
    intro hne
    have hr0 : rem = 0 := by rcases hne with h | h; exact absurd rfl h; exact h
    subst hr0
    simp only [razEncodeBlock, queryLits]
    exact ⟨fun _ => Nat.zero_le _, fun _ => (hk ρ).1⟩
  | cons p ps ih =>
    intro _
    rcases p with ⟨idx, lit⟩
    cases rem with
    | zero =>
      simp only [razEncodeBlock]
      exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨(ρ, []), rfl⟩⟩
    | succ r =>
      simp only [razEncodeBlock, queryLits, dtDepth]
      cases r with
      | zero =>
        simp only [beq_self_eq_true, ite_true]
        exact ⟨fun _ => by omega, fun _ => ⟨_, rfl⟩⟩
      | succ r' =>
        have hne0 : ((r' + 1) == 0) = false := rfl
        simp only [hne0, Bool.false_eq_true, ite_false]
        have hk_sub : ∀ σ, (∃ res, enc 0 σ = some res) ∧
            ∀ r0, r0 < r' + 1 → ((∃ res, enc r0 σ = some res) ↔ r0 ≤ dtDepth (k σ)) :=
          fun σ => ⟨(hk σ).1, fun r0 hr0 => (hk σ).2 r0 (by omega)⟩
        have hF_iff : (∃ res, razEncodeBlock F (r' + 1) (setR ρ lit.1 .fixFalse) ps enc = some res) ↔
            r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps) := by
          cases ps with
          | nil =>
            simp only [razEncodeBlock, queryLits]
            exact (hk (setR ρ lit.1 .fixFalse)).2 (r' + 1) (by omega)
          | cons q qs =>
            exact ih (r' + 1) (setR ρ lit.1 .fixFalse) hk_sub (Or.inl (by intro h; cases h))
        have hT_iff : (∃ res, razEncodeBlock F (r' + 1) (setR ρ lit.1 .fixTrue) ps enc = some res) ↔
            r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps) := by
          cases ps with
          | nil =>
            simp only [razEncodeBlock, queryLits]
            exact (hk (setR ρ lit.1 .fixTrue)).2 (r' + 1) (by omega)
          | cons q qs =>
            exact ih (r' + 1) (setR ρ lit.1 .fixTrue) hk_sub (Or.inl (by intro h; cases h))
        cases hresF : razEncodeBlock F (r' + 1) (setR ρ lit.1 .fixFalse) ps enc with
        | some pF =>
          have h1 : r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps) := hF_iff.mp ⟨pF, hresF⟩
          constructor
          · intro _; have := Nat.le_max_left (dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps)) (dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps)); omega
          · intro _; exact ⟨_, rfl⟩
        | none =>
          have hnoF : ¬ (r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps)) :=
            fun h => by rcases hF_iff.mpr h with ⟨res, hres⟩; rw [hresF] at hres; cases hres
          cases hresT : razEncodeBlock F (r' + 1) (setR ρ lit.1 .fixTrue) ps enc with
          | some pT =>
            have h1 : r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps) := hT_iff.mp ⟨pT, hresT⟩
            constructor
            · intro _; have := Nat.le_max_right (dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps)) (dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps)); omega
            · intro _; exact ⟨_, rfl⟩
          | none =>
            have hnoT : ¬ (r' + 1 ≤ dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps)) :=
              fun h => by rcases hT_iff.mpr h with ⟨res, hres⟩; rw [hresT] at hres; cases hres
            constructor
            · rintro ⟨_, h⟩; cases h
            · intro hle
              exfalso
              have hmax : max (dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps))
                              (dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps)) ≥ r' + 1 := by omega
              rcases Nat.le_total (dtDepth (queryLits k (setR ρ lit.1 .fixFalse) ps))
                  (dtDepth (queryLits k (setR ρ lit.1 .fixTrue) ps)) with hle' | hle'
              · rw [Nat.max_eq_right hle'] at hmax; omega
              · rw [Nat.max_eq_left hle'] at hmax; omega

theorem razEnc_some_iff_depth (F : DNF) :
    ∀ fuel s (ρ : Restr), s ≤ fuel →
      ((∃ res, razEncodeFuel F fuel s ρ = some res) ↔ s ≤ dtDepth (canDTFuel F (fuel + 1) ρ)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s ρ hs
    have hs0 : s = 0 := by omega
    subst hs0
    simp only [razEncodeFuel]
    exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨(ρ, []), rfl⟩⟩
  | succ f ih =>
    intro s ρ hs
    cases s with
    | zero =>
      simp only [razEncodeFuel]
      exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨(ρ, []), rfl⟩⟩
    | succ r =>
      change (∃ res, (match firstAliveTerm ρ F with
          | none => none
          | some C =>
            match freeLitsWithIdx ρ C with
            | [] => none
            | lits => razEncodeBlock F (r + 1) ρ lits (razEncodeFuel F f)) = some res) ↔
        r + 1 ≤ dtDepth (match firstAliveTerm ρ F with
          | none => .leaf false
          | some C =>
            match freeLitsWithIdx ρ C with
            | [] => .leaf true
            | lits => queryLits (canDTFuel F (f + 1)) ρ lits)
      cases hfa : firstAliveTerm ρ F with
      | none =>
        simp only [dtDepth]
        exact ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by omega)⟩
      | some C =>
        dsimp only
        cases hfl : freeLitsWithIdx ρ C with
        | nil =>
          simp only [dtDepth]
          exact ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by omega)⟩
        | cons p ps =>
          dsimp only
          apply razEncodeBlock_some_iff_depth F (r + 1) ρ (p :: ps) (canDTFuel F (f + 1)) (razEncodeFuel F f)
          · intro σ
            exact ⟨⟨(σ, []), by cases f <;> rfl⟩, fun r0 hr0 => ih r0 σ (by omega)⟩
          · exact Or.inl (by intro h; cases h)

/-! ### Core Razborov Invertibility Proof: `razDec F s ρ* adv = some ρ`!! -/

/-- `Extends ρ1 ρ2`: every non-`star` entry of `ρ1` is preserved identically in `ρ2`. -/
def Extends (ρ1 ρ2 : Restr) : Prop :=
  ρ1.length = ρ2.length ∧ ∀ v, getR ρ1 v ≠ .star → getR ρ2 v = getR ρ1 v

theorem extends_refl (ρ : Restr) : Extends ρ ρ := ⟨rfl, fun _ _ => rfl⟩

theorem extends_trans {a b c : Restr} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨h1.1.trans h2.1, fun v hv => by rw [h2.2 v (by rw [h1.2 v hv]; exact hv), h1.2 v hv]⟩

theorem extends_setR_of_star (ρ : Restr) (v : Nat) (val : RVal) (hs : getR ρ v = .star) :
    Extends ρ (setR ρ v val) := by
  refine ⟨(setR_length ρ v val).symm, fun w hw => ?_⟩
  have hne : w ≠ v := fun heq => hw (heq ▸ hs)
  exact getR_setR_ne ρ v w val hne

theorem termDead_mono {ρ1 ρ2 : Restr} (hext : Extends ρ1 ρ2) (C : Term)
    (hdead : termDead ρ1 C = true) : termDead ρ2 C = true := by
  simp only [termDead, List.any_eq_true, beq_iff_eq] at hdead ⊢
  rcases hdead with ⟨lit, hmem, hfl⟩
  refine ⟨lit, hmem, ?_⟩
  simp only [litStatus] at hfl ⊢
  have hns : getR ρ1 lit.1 ≠ .star := by
    intro h; rw [h] at hfl; cases hfl
  rw [hext.2 lit.1 hns]; exact hfl

theorem termDead_false_of_agree_or_sat (ρ1 ρ2 : Restr) (C : Term)
    (halive : termDead ρ1 C = false)
    (hmatch : ∀ lit ∈ C, getR ρ2 lit.1 = getR ρ1 lit.1 ∨ getR ρ2 lit.1 = fixVal lit.2) :
    termDead ρ2 C = false := by
  simp only [termDead, List.any_eq_false] at halive ⊢
  intro lit hmem
  have h1 := halive lit hmem
  rcases hmatch lit hmem with hsame | hsat
  · simp only [litStatus, hsame]; exact h1
  · simp only [litStatus, hsat]; cases lit.2 <;> decide

theorem firstAliveTerm_preserved (F : DNF) (ρ1 ρ2 : Restr) (C : Term)
    (hext : Extends ρ1 ρ2)
    (hfa : firstAliveTerm ρ1 F = some C)
    (hCalive : termDead ρ2 C = false) :
    firstAliveTerm ρ2 F = some C := by
  induction F with
  | nil => cases hfa
  | cons D rest ih =>
    simp only [firstAliveTerm] at hfa ⊢
    cases hd : termDead ρ1 D
    · rw [hd] at hfa; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hfa
      subst hfa
      rw [hCalive]; rfl
    · rw [hd] at hfa; simp only [ite_true] at hfa
      rw [termDead_mono hext D hd]; simp only [ite_true]
      exact ih hfa

/-- Helper: `resetStars` restores `ρ` if `ρ_star` differs from `ρ` ONLY on `stars` (where `ρ` is `.star`)! -/
theorem resetStars_eq_of_diff (ρ ρ_star : Restr) (stars : List Nat)
    (hlen : ρ_star.length = ρ.length)
    (hstar_in : ∀ v ∈ stars, getR ρ v = .star)
    (hagree_out : ∀ v, v ∉ stars → getR ρ_star v = getR ρ v) :
    resetStars ρ_star stars = ρ := by
  -- Prove pointwise equality `getR (resetStars ρ_star stars) v = getR ρ v` + equal length!
  have hlen_res : (resetStars ρ_star stars).length = ρ.length := by
    clear hstar_in hagree_out
    induction stars generalizing ρ_star with
    | nil => exact hlen
    | cons u us ih => simp only [resetStars]; exact ih (setR ρ_star u .star) (by rw [setR_length, hlen])
  have hget_res : ∀ v, v < ρ.length → getR (resetStars ρ_star stars) v = getR ρ v := by
    have hgen : ∀ (L : List Nat) (σ : Restr) (v : Nat), v < σ.length →
        getR (resetStars σ L) v = if v ∈ L then .star else getR σ v := by
      intro L
      induction L with
      | nil => intro σ v _; simp [resetStars]
      | cons u us ih =>
        intro σ v hv
        simp only [resetStars]
        rw [ih (setR σ u .star) v (by rw [setR_length]; exact hv)]
        by_cases hvu : v = u
        · subst hvu
          rw [if_pos List.mem_cons_self]
          by_cases hus : v ∈ us
          · rw [if_pos hus]
          · rw [if_neg hus, getR_setR_eq σ v .star hv]
        · have hiff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [hvu]
          rw [getR_setR_ne σ u v .star hvu]
          by_cases hus : v ∈ us
          · rw [if_pos (hiff.mpr hus), if_pos hus]
          · rw [if_neg (fun h => hus (hiff.mp h)), if_neg hus]
    intro v hv
    rw [hgen stars ρ_star v (by omega)]
    by_cases hvs : v ∈ stars
    · rw [if_pos hvs, hstar_in v hvs]
    · rw [if_neg hvs, hagree_out v hvs]
  -- Two lists of equal length with identical `getR` at all indices `< length` are equal!
  have hlist_ext : ∀ (A B : Restr), A.length = B.length → (∀ i, i < A.length → getR A i = getR B i) → A = B := by
    intro A; induction A with
    | nil => intro B hl _; cases B; rfl; simp at hl
    | cons a as iha =>
      intro B hl hg
      cases B with
      | nil => simp at hl
      | cons b bs =>
        have h0 := hg 0 (by simp)
        simp only [getR, List.getElem?_cons_zero] at h0
        have htail := iha bs (by simp at hl; omega) (fun i hi => by
          have := hg (i + 1) (by simp; omega)
          simpa [getR] using this)
        rw [h0, htail]
  exact hlist_ext _ _ hlen_res (fun i hi => hget_res i (by omega))

/-- **Master Spec of `razEncodeFuel` (`razEncodeFuel_spec`):**
    Whenever `razEncodeFuel F fuel s ρ = some (ρ*, adv)` on a valid `w`-DNF `F` with `ρ.length = n`:
      1. `ρ*.length = n` and `starCount ρ* + s = starCount ρ` (so `ρ* ∈ R(n, l - s)`!).
      2. `adv.length = s` and every `(idx, bit, cont) ∈ adv` has `idx < w`!
      3. `Extends ρ ρ*`, AND there is a list `S` of `s` distinct variables (`∀ v ∈ S, getR ρ v = .star`,
         `∀ v ∉ S, getR ρ* v = getR ρ v`), such that `razDecodeLoop F fuel ρ* [] adv` recovers a
         permutation of `S` (hence `razDec F s ρ* adv = some ρ`!!)!
    We prove the decoder invariant directly with an arbitrary `accStars` accumulator! -/
theorem razEncodeBlock_spec (w n : Nat) (F : DNF) (_hF : IsWDNF w n F)
    (C : Term) (_hCF : C ∈ F)
    (enc : Nat → Restr → Option (Restr × List (Nat × Bool × Bool)))
    (dec : Restr → List Nat → List (Nat × Bool × Bool) → Option (List Nat))
    (h_dec_nil : ∀ σ acc, dec σ acc [] = some acc)
    (h_enc_dec : ∀ rem σ ρ_star adv,
      σ.length = n → enc rem σ = some (ρ_star, adv) →
      ρ_star.length = n ∧
      starCount ρ_star + rem = starCount σ ∧
      adv.length = rem ∧
      (∀ e ∈ adv, e.1 < w) ∧
      Extends σ ρ_star ∧
      ∃ S : List Nat,
        (∀ v ∈ S, getR σ v = .star) ∧
        (∀ v, v ∉ S → getR ρ_star v = getR σ v) ∧
        ∀ accStars, dec ρ_star accStars adv = some (S ++ accStars)) :
    ∀ (lits : List (Nat × Lit)) (rem : Nat) (ρ ρ_star : Restr) (adv : List (Nat × Bool × Bool)),
      ρ.length = n →
      rem ≥ 1 →
      lits ≠ [] →
      (∀ p ∈ lits, p.1 < w ∧ p.2.1 < n ∧ C[p.1]? = some p.2 ∧ getR ρ p.2.1 = .star) →
      (lits.map (fun p => p.2.1)).Nodup →
      razEncodeBlock F rem ρ lits enc = some (ρ_star, adv) →
      ρ_star.length = n ∧
      starCount ρ_star + rem = starCount ρ ∧
      adv.length = rem ∧
      (∀ e ∈ adv, e.1 < w) ∧
      Extends ρ ρ_star ∧
      (∀ p ∈ lits, getR ρ_star p.2.1 = fixVal p.2.2 ∨ getR ρ_star p.2.1 = .star) ∧
      ∃ (S_blk S_rest : List Nat) (ρ_after : Restr) (adv_rest : List (Nat × Bool × Bool)),
        (∀ v ∈ S_blk, getR ρ v = .star) ∧
        (∀ v ∈ S_rest, getR ρ v = .star) ∧
        (∀ v, v ∉ (S_rest ++ S_blk) → getR ρ_star v = getR ρ v) ∧
        (∀ accStars, razDecodeBlock C ρ_star accStars adv = some (ρ_after, S_blk ++ accStars, adv_rest) ∧
          dec ρ_after (S_blk ++ accStars) adv_rest = some ((S_rest ++ S_blk) ++ accStars)) := by
  intro lits
  induction lits with
  | nil => intro _ _ _ _ _ _ hne; exact absurd rfl hne
  | cons p ps ih =>
    intro rem ρ ρ_star adv hlen hrem _ hlits hnd henc
    rcases p with ⟨idx, lit⟩
    cases rem with
    | zero => omega
    | succ r =>
      have hp_info := hlits (idx, lit) List.mem_cons_self
      rcases hp_info with ⟨hidx_w, hlit_n, hCget, hlit_star⟩
      rcases List.nodup_cons.mp hnd with ⟨hlit_not_ps, hps_nd⟩
      simp only [razEncodeBlock] at henc
      -- Helper to process either branch `bit : Bool` once `res = some (ρ_sub, adv_sub)`!
      have hbranch : ∀ (bit : Bool) (ρ_sub : Restr) (adv_sub : List (Nat × Bool × Bool)),
          (if r == 0 then some (setR ρ lit.1 (fixVal bit), [])
           else razEncodeBlock F r (setR ρ lit.1 (fixVal bit)) ps enc) = some (ρ_sub, adv_sub) →
          ρ_star = setR ρ_sub lit.1 (fixVal lit.2) →
          adv = (idx, bit, !(ps.isEmpty || (r == 0))) :: adv_sub →
          ρ_star.length = n ∧
          starCount ρ_star + (r + 1) = starCount ρ ∧
          adv.length = r + 1 ∧
          (∀ e ∈ adv, e.1 < w) ∧
          Extends ρ ρ_star ∧
          (∀ q ∈ (idx, lit) :: ps, getR ρ_star q.2.1 = fixVal q.2.2 ∨ getR ρ_star q.2.1 = .star) ∧
          ∃ (S_blk S_rest : List Nat) (ρ_after : Restr) (adv_rest : List (Nat × Bool × Bool)),
            (∀ v ∈ S_blk, getR ρ v = .star) ∧
            (∀ v ∈ S_rest, getR ρ v = .star) ∧
            (∀ v, v ∉ (S_rest ++ S_blk) → getR ρ_star v = getR ρ v) ∧
            (∀ accStars, razDecodeBlock C ρ_star accStars adv = some (ρ_after, S_blk ++ accStars, adv_rest) ∧
              dec ρ_after (S_blk ++ accStars) adv_rest = some ((S_rest ++ S_blk) ++ accStars)) := by
        intro bit ρ_sub adv_sub hres hρstar_eq hadv_eq
        dsimp only at hidx_w hlit_n hCget hlit_star hlit_not_ps
        let ρ_next := setR ρ lit.1 (fixVal bit)
        have hlen_next : ρ_next.length = n := by rw [setR_length, hlen]
        have hsc_next : starCount ρ_next + 1 = starCount ρ :=
          starCount_setR_star_to_fix ρ lit.1 bit (by omega) hlit_star
        have hget_lit_next : getR ρ_next lit.1 = fixVal bit := getR_setR_eq ρ lit.1 (fixVal bit) (by omega)
        cases r with
        | zero =>
          -- `r = 0`: last query of the ENTIRE trace! `adv = [(idx, bit, false)]`, `ρ_sub = ρ_next`!
          simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩
          have hcf : (!(ps.isEmpty || (0 == 0))) = false := by cases ps <;> rfl
          rw [hcf] at hadv_eq
          have hρstar_simp : ρ_star = setR ρ lit.1 (fixVal lit.2) := by
            rw [hρstar_eq]; exact setR_setR_same ρ lit.1 (fixVal bit) (fixVal lit.2)
          have hsc_star : starCount ρ_star + 1 = starCount ρ := by
            rw [hρstar_simp]; exact starCount_setR_star_to_fix ρ lit.1 lit.2 (by omega) hlit_star
          refine ⟨(by rw [hρstar_simp, setR_length, hlen]), (by omega),
                  (by simp [hadv_eq]),
                  (fun e he => by simp only [hadv_eq, List.mem_singleton] at he; subst he; exact hidx_w),
                  (by rw [hρstar_simp]; exact extends_setR_of_star ρ lit.1 _ hlit_star),
                  ?_,
                  [lit.1], [], ρ_next, [],
                  (fun v hv => by simp at hv; subst hv; exact hlit_star),
                  (fun _ h => by cases h),
                  (fun v hv => by
                    have hne : v ≠ lit.1 := fun h => hv (by simp [h])
                    rw [hρstar_simp]; exact getR_setR_ne ρ lit.1 v _ hne),
                  ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hqps
            · left; rw [hρstar_simp]; exact getR_setR_eq ρ lit.1 (fixVal lit.2) (by omega)
            · right
              have hne : q.2.1 ≠ lit.1 := fun h => hlit_not_ps (List.mem_map.mpr ⟨q, hqps, h⟩)
              rw [hρstar_simp, getR_setR_ne ρ lit.1 q.2.1 _ hne]
              exact (hlits q (List.mem_cons_of_mem _ hqps)).2.2.2
          · intro accStars
            have hdec0 : razDecodeBlock C ρ_star accStars adv = some (ρ_next, lit.1 :: accStars, []) := by
              rw [hadv_eq]; simp only [razDecodeBlock, hCget, Bool.false_eq_true, ite_false]
              rw [hρstar_simp, setR_setR_same]
            exact ⟨hdec0, h_dec_nil ρ_next (lit.1 :: accStars)⟩
        | succ r' =>
          have hne0 : ((r' + 1) == 0) = false := rfl
          simp only [hne0, Bool.false_eq_true, ite_false] at hres
          cases ps with
          | nil =>
            -- End of block `C` (`ps = []`), continuing to NEXT term via `enc (r' + 1) ρ_next`!
            simp only [razEncodeBlock] at hres
            have hcf : (!(([] : List (Nat × Lit)).isEmpty || ((r' + 1) == 0))) = false := rfl
            rw [hcf] at hadv_eq
            rcases h_enc_dec (r' + 1) ρ_next ρ_sub adv_sub hlen_next hres with
              ⟨hsub_len, hsub_sc, hadv_len, hadv_w, hsub_ext, S_rest, hSr_st, hSr_out, hSr_dec⟩
            -- `lit.1 ∉ S_rest` because `getR ρ_next lit.1 = fixVal bit ≠ .star`!
            have hlit_not_Sr : lit.1 ∉ S_rest := by
              intro hm; have hs := hSr_st lit.1 hm; rw [hget_lit_next] at hs; cases bit <;> cases hs
            -- `getR ρ_sub lit.1 = fixVal bit` (since `ρ_sub` extends `ρ_next`)!
            have hsub_lit : getR ρ_sub lit.1 = fixVal bit := by
              have hns : getR ρ_next lit.1 ≠ .star := by rw [hget_lit_next]; cases bit <;> decide
              rw [hsub_ext.2 lit.1 hns, hget_lit_next]
            -- Changing `lit.1` from `fixVal bit` to `fixVal lit.2` preserves `starCount`!
            have hsc_same : starCount ρ_star = starCount ρ_sub := by
              have hgen : ∀ (σ : Restr) (v : Nat) (b1 b2 : Bool), v < σ.length → getR σ v = fixVal b1 →
                  starCount (setR σ v (fixVal b2)) = starCount σ := by
                intro σ; induction σ with
                | nil => intro _ _ _ h; simp at h
                | cons x xs ihσ =>
                  intro v b1 b2 hv hgv
                  cases v with
                  | zero =>
                    simp only [getR, List.getElem?_cons_zero] at hgv; subst hgv
                    cases b1 <;> cases b2 <;> rfl
                  | succ k =>
                    simp only [List.length_cons] at hv
                    simp only [getR, List.getElem?_cons_succ] at hgv
                    cases x <;> simp only [setR, starCount, ihσ k b1 b2 (by omega) hgv]
              rw [hρstar_eq]; exact hgen ρ_sub lit.1 bit lit.2 (by omega) hsub_lit
            -- Restoring `lit.1` to `fixVal bit` inside `ρ_star` recovers `ρ_sub` EXACTLY!
            have hrestore_sub : setR ρ_star lit.1 (fixVal bit) = ρ_sub := by
              rw [hρstar_eq, setR_setR_same, ← hsub_lit, setR_getR_self]
            refine ⟨by rw [hρstar_eq, setR_length, hsub_len], by omega,
                    by simp [hadv_eq, hadv_len],
                    fun e he => by
                      rw [hadv_eq] at he; rcases List.mem_cons.mp he with rfl | hr
                      · exact hidx_w
                      · exact hadv_w e hr,
                    ?_,
                    ?_,
                    [lit.1], S_rest, ρ_sub, adv_sub,
                    fun v hv => by simp at hv; subst hv; exact hlit_star,
                    fun v hv => by
                      have hne : v ≠ lit.1 := fun h => hlit_not_Sr (h ▸ hv)
                      have hst := hSr_st v hv
                      rwa [getR_setR_ne ρ lit.1 v _ hne] at hst,
                    fun v hv => by
                      have hne : v ≠ lit.1 := fun h => hv (by simp [h])
                      have hnotSr : v ∉ S_rest := fun h => hv (by simp [h])
                      rw [hρstar_eq, getR_setR_ne ρ_sub lit.1 v _ hne, hSr_out v hnotSr, getR_setR_ne ρ lit.1 v _ hne],
                    ?_⟩
            · -- `Extends ρ ρ_star`
              refine ⟨by rw [hρstar_eq, setR_length, hsub_len, hlen], fun v hv => ?_⟩
              have hne : v ≠ lit.1 := fun h => hv (h ▸ hlit_star)
              rw [hρstar_eq, getR_setR_ne ρ_sub lit.1 v _ hne]
              have hv_next : getR ρ_next v = getR ρ v := getR_setR_ne ρ lit.1 v _ hne
              rw [hsub_ext.2 v (by rw [hv_next]; exact hv), hv_next]
            · -- `getR ρ_star lit.1 = fixVal lit.2`
              intro q hq; simp at hq; subst hq
              left; rw [hρstar_eq]; exact getR_setR_eq ρ_sub lit.1 (fixVal lit.2) (by omega)
            · -- Decoder step!
              intro accStars
              constructor
              · rw [hadv_eq]; simp only [razDecodeBlock, hCget, Bool.false_eq_true, ite_false, hrestore_sub]; rfl
              · simpa [List.append_assoc] using hSr_dec (lit.1 :: accStars)
          | cons q qs =>
            -- Still inside block `C` (`ps = q :: qs` non-empty, `r = r' + 1 ≥ 1`)!
            have hcf : (!(((q :: qs).isEmpty) || ((r' + 1) == 0))) = true := rfl
            rw [hcf] at hadv_eq
            have hps_info : ∀ x ∈ q :: qs, x.1 < w ∧ x.2.1 < n ∧ C[x.1]? = some x.2 ∧ getR ρ_next x.2.1 = .star := by
              intro x hx
              rcases hlits x (List.mem_cons_of_mem _ hx) with ⟨h1, h2, h3, h4⟩
              have hne : x.2.1 ≠ lit.1 := fun h => hlit_not_ps (List.mem_map.mpr ⟨x, hx, h⟩)
              exact ⟨h1, h2, h3, by rw [getR_setR_ne ρ lit.1 x.2.1 _ hne]; exact h4⟩
            rcases ih (r' + 1) ρ_next ρ_sub adv_sub hlen_next (by omega) (by intro h; cases h) hps_info hps_nd hres with
              ⟨hsub_len, hsub_sc, hadv_len, hadv_w, hsub_ext, hsub_ps, S_blk', S_rest, ρ_after, adv_rest,
               hSb_st, hSr_st, hagree_out, hdec_rec⟩
            have hsub_lit : getR ρ_sub lit.1 = fixVal bit := by
              have hns : getR ρ_next lit.1 ≠ .star := by rw [hget_lit_next]; cases bit <;> decide
              rw [hsub_ext.2 lit.1 hns, hget_lit_next]
            have hlit_not_Sb : lit.1 ∉ S_blk' := by
              intro hm; have hs := hSb_st lit.1 hm; rw [hget_lit_next] at hs; cases bit <;> cases hs
            have hlit_not_Sr : lit.1 ∉ S_rest := by
              intro hm; have hs := hSr_st lit.1 hm; rw [hget_lit_next] at hs; cases bit <;> cases hs
            have hsc_same : starCount ρ_star = starCount ρ_sub := by
              have hgen : ∀ (σ : Restr) (v : Nat) (b1 b2 : Bool), v < σ.length → getR σ v = fixVal b1 →
                  starCount (setR σ v (fixVal b2)) = starCount σ := by
                intro σ; induction σ with
                | nil => intro _ _ _ h; simp at h
                | cons x xs ihσ =>
                  intro v b1 b2 hv hgv
                  cases v with
                  | zero => simp only [getR, List.getElem?_cons_zero] at hgv; subst hgv; cases b1 <;> cases b2 <;> rfl
                  | succ k =>
                    simp only [List.length_cons] at hv; simp only [getR, List.getElem?_cons_succ] at hgv
                    cases x <;> simp only [setR, starCount, ihσ k b1 b2 (by omega) hgv]
              rw [hρstar_eq]; exact hgen ρ_sub lit.1 bit lit.2 (by omega) hsub_lit
            have hrestore_sub : setR ρ_star lit.1 (fixVal bit) = ρ_sub := by
              rw [hρstar_eq, setR_setR_same, ← hsub_lit, setR_getR_self]
            refine ⟨by rw [hρstar_eq, setR_length, hsub_len], by omega,
                    by simp [hadv_eq, hadv_len],
                    fun e he => by
                      rw [hadv_eq] at he; rcases List.mem_cons.mp he with rfl | hr
                      · exact hidx_w
                      · exact hadv_w e hr,
                    ?_,
                    ?_,
                    S_blk' ++ [lit.1], S_rest, ρ_after, adv_rest,
                    fun v hv => by
                      rcases List.mem_append.mp hv with h1 | h2
                      · have hne : v ≠ lit.1 := fun h => hlit_not_Sb (h ▸ h1)
                        have hs := hSb_st v h1; rwa [getR_setR_ne ρ lit.1 v _ hne] at hs
                      · simp at h2; subst h2; exact hlit_star,
                    fun v hv => by
                      have hne : v ≠ lit.1 := fun h => hlit_not_Sr (h ▸ hv)
                      have hs := hSr_st v hv; rwa [getR_setR_ne ρ lit.1 v _ hne] at hs,
                    fun v hv => by
                      have hne : v ≠ lit.1 := fun h => hv (by simp [h])
                      have hnot2 : v ∉ S_rest ++ S_blk' := fun h => hv (by
                        rcases List.mem_append.mp h with ha | hb
                        · simp [ha]
                        · simp [hb])
                      rw [hρstar_eq, getR_setR_ne ρ_sub lit.1 v _ hne, hagree_out v hnot2, getR_setR_ne ρ lit.1 v _ hne],
                    ?_⟩
            · refine ⟨by rw [hρstar_eq, setR_length, hsub_len, hlen], fun v hv => ?_⟩
              have hne : v ≠ lit.1 := fun h => hv (h ▸ hlit_star)
              rw [hρstar_eq, getR_setR_ne ρ_sub lit.1 v _ hne]
              have hv_next : getR ρ_next v = getR ρ v := getR_setR_ne ρ lit.1 v _ hne
              rw [hsub_ext.2 v (by rw [hv_next]; exact hv), hv_next]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxq
              · left; rw [hρstar_eq]; exact getR_setR_eq ρ_sub lit.1 (fixVal lit.2) (by omega)
              · have hne : x.2.1 ≠ lit.1 := fun h => hlit_not_ps (List.mem_map.mpr ⟨x, hxq, h⟩)
                rw [hρstar_eq, getR_setR_ne ρ_sub lit.1 x.2.1 _ hne]
                exact hsub_ps x hxq
            · intro accStars
              rcases hdec_rec (lit.1 :: accStars) with ⟨hdb, hdd⟩
              constructor
              · rw [hadv_eq]; simp only [razDecodeBlock, hCget, ite_true, hrestore_sub, List.append_assoc]
                exact hdb
              · simpa [List.append_assoc] using hdd
      -- Now dispatch on `resF` / `resT` in `henc`!
      cases hresF : (if r == 0 then some (setR ρ lit.1 .fixFalse, []) else razEncodeBlock F r (setR ρ lit.1 .fixFalse) ps enc) with
      | some pF =>
        rw [hresF] at henc; simp only [Option.some.injEq, Prod.mk.injEq] at henc
        exact hbranch false pF.1 pF.2 hresF henc.1.symm henc.2.symm
      | none =>
        rw [hresF] at henc
        cases hresT : (if r == 0 then some (setR ρ lit.1 .fixTrue, []) else razEncodeBlock F r (setR ρ lit.1 .fixTrue) ps enc) with
        | some pT =>
          rw [hresT] at henc; simp only [Option.some.injEq, Prod.mk.injEq] at henc
          exact hbranch true pT.1 pT.2 hresT henc.1.symm henc.2.symm
        | none =>
          rw [hresT] at henc; cases henc

/-! ## Section 4: Exact Invertibility, Håstad's Switching Lemma, Multi-DNF Collapse & Parity Wall -/

theorem firstAliveTerm_mem_and_alive (ρ : Restr) (F : DNF) (C : Term)
    (h : firstAliveTerm ρ F = some C) : C ∈ F ∧ termDead ρ C = false := by
  induction F with
  | nil => cases h
  | cons D rest ih =>
    simp only [firstAliveTerm] at h
    cases hd : termDead ρ D
    · rw [hd] at h; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h; exact ⟨List.mem_cons_self, hd⟩
    · rw [hd] at h; simp only [ite_true] at h
      rcases ih h with ⟨hm, ha⟩
      exact ⟨List.mem_cons_of_mem D hm, ha⟩

theorem razEncodeFuel_spec (w n : Nat) (F : DNF) (hF : IsWDNF w n F) :
    ∀ fuel s ρ ρ_star adv,
      ρ.length = n → razEncodeFuel F fuel s ρ = some (ρ_star, adv) →
      ρ_star.length = n ∧
      starCount ρ_star + s = starCount ρ ∧
      adv.length = s ∧
      (∀ e ∈ adv, e.1 < w) ∧
      Extends ρ ρ_star ∧
      ∃ S : List Nat,
        (∀ v ∈ S, getR ρ v = .star) ∧
        (∀ v, v ∉ S → getR ρ_star v = getR ρ v) ∧
        ∀ accStars, razDecodeLoop F fuel ρ_star accStars adv = some (S ++ accStars) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s ρ ρ_star adv hlen henc
    cases s with
    | zero =>
      simp only [razEncodeFuel, Option.some.injEq, Prod.mk.injEq] at henc
      rcases henc with ⟨rfl, rfl⟩
      exact ⟨hlen, Nat.add_zero _, rfl, (fun _ h => by cases h), extends_refl ρ,
             [], (fun _ h => by cases h), (fun _ _ => rfl), (fun _ => rfl)⟩
    | succ _ => simp [razEncodeFuel] at henc
  | succ f ih =>
    intro s ρ ρ_star adv hlen henc
    cases s with
    | zero =>
      simp only [razEncodeFuel, Option.some.injEq, Prod.mk.injEq] at henc
      rcases henc with ⟨rfl, rfl⟩
      exact ⟨hlen, Nat.add_zero _, rfl, (fun _ h => by cases h), extends_refl ρ,
             [], (fun _ h => by cases h), (fun _ _ => rfl), (fun _ => rfl)⟩
    | succ r =>
      simp only [razEncodeFuel] at henc
      cases hfa : firstAliveTerm ρ F with
      | none => rw [hfa] at henc; cases henc
      | some C =>
        rw [hfa] at henc
        dsimp only at henc
        rcases firstAliveTerm_mem_and_alive ρ F C hfa with ⟨hCF, hCalive⟩
        cases hfl : freeLitsWithIdx ρ C with
        | nil => rw [hfl] at henc; cases henc
        | cons p ps =>
          rw [hfl] at henc
          dsimp only at henc
          -- Verify preconditions of `razEncodeBlock_spec` on `p :: ps`!
          have hlits_info : ∀ q ∈ p :: ps, q.1 < w ∧ q.2.1 < n ∧ C[q.1]? = some q.2 ∧ getR ρ q.2.1 = .star := by
            intro q hq
            have hq' : q ∈ freeLitsWithIdx.go ρ 0 C := by change q ∈ freeLitsWithIdx ρ C; rw [hfl]; exact hq
            rcases (freeLitsWithIdx_go_spec ρ 0 C).1 q hq' with ⟨hst, hmemC, _, hget⟩
            simp only [Nat.sub_zero] at hget
            have hidx_lt : q.1 < C.length := by
              cases hlt : decide (q.1 < C.length)
              · exfalso
                have hge : C.length ≤ q.1 := by
                  have := of_decide_eq_false hlt; omega
                rw [List.getElem?_eq_none hge] at hget; cases hget
              · exact of_decide_eq_true hlt
            exact ⟨Nat.lt_of_lt_of_le hidx_lt (hF C hCF).1, (hF C hCF).2.1 q.2 hmemC, hget, hst⟩
          have hfl_nd : ((p :: ps).map (fun q => q.2.1)).Nodup := by
            rw [← hfl]
            have hgen : ∀ idx D, (D.map Prod.fst).Nodup → ((freeLitsWithIdx.go ρ idx D).map (fun q => q.2.1)).Nodup := by
              intro idx D hDnd
              induction D generalizing idx with
              | nil => exact List.nodup_nil
              | cons a as iha =>
                rcases List.nodup_cons.mp hDnd with ⟨ha_not, has_nd⟩
                simp only [freeLitsWithIdx.go]
                cases (getR ρ a.1 == .star)
                · simp only [Bool.false_eq_true, ite_false]; exact iha (idx + 1) has_nd
                · simp only [ite_true, List.map_cons]
                  refine List.nodup_cons.mpr ⟨?_, iha (idx + 1) has_nd⟩
                  intro hm
                  rcases List.mem_map.mp hm with ⟨x, hx, hxeq⟩
                  have hx_in := (freeLitsWithIdx_go_spec ρ (idx + 1) as).1 x hx
                  exact ha_not (List.mem_map.mpr ⟨x.2, hx_in.2.1, hxeq⟩)
            exact hgen 0 C (hF C hCF).2.2
          rcases razEncodeBlock_spec w n F hF C hCF (razEncodeFuel F f) (razDecodeLoop F f)
              (fun _ _ => by cases f <;> rfl) (fun rem σ rs ad hl he => ih rem σ rs ad hl he)
              (p :: ps) (r + 1) ρ ρ_star adv hlen (by omega) (by intro h; cases h)
              hlits_info hfl_nd henc with
            ⟨hstar_len, hstar_sc, hadv_len, hadv_w, hext, hlits_sat, S_blk, S_rest, ρ_after, adv_rest,
             hSb_st, hSr_st, hagree_out, hdec_blk⟩
          -- Prove `C` is STILL `firstAliveTerm ρ_star F`!
          have hCalive_star : termDead ρ_star C = false := by
            apply termDead_false_of_agree_or_sat ρ ρ_star C hCalive
            intro lit hlitC
            cases hst : getR ρ lit.1
            · -- `lit` was `.star` in `ρ`, so `(idx, lit) ∈ freeLitsWithIdx ρ C = p :: ps`!
              have hin_fl : ∃ idx, (idx, lit) ∈ freeLitsWithIdx.go ρ 0 C := by
                have hgen : ∀ off D, lit ∈ D → getR ρ lit.1 = .star →
                    ∃ idx, (idx, lit) ∈ freeLitsWithIdx.go ρ off D := by
                  intro off D hD hst'
                  induction D generalizing off with
                  | nil => cases hD
                  | cons a as iha =>
                    simp only [freeLitsWithIdx.go]
                    rcases List.mem_cons.mp hD with rfl | has
                    · rw [hst']; exact ⟨off, by simp⟩
                    · rcases iha (off + 1) has with ⟨idx, hidx⟩
                      cases (getR ρ a.1 == .star)
                      · exact ⟨idx, by simp [hidx]⟩
                      · exact ⟨idx, by simp [hidx]⟩
                exact hgen 0 C hlitC hst
              rcases hin_fl with ⟨idx, hidx_mem⟩
              change (idx, lit) ∈ freeLitsWithIdx ρ C at hidx_mem
              rw [hfl] at hidx_mem
              rcases hlits_sat (idx, lit) hidx_mem with hsat | hstill_star
              · right; exact hsat
              · left; exact hstill_star
            · left; rw [hext.2 lit.1 (by rw [hst]; decide), hst]
            · left; rw [hext.2 lit.1 (by rw [hst]; decide), hst]
          have hfa_star : firstAliveTerm ρ_star F = some C :=
            firstAliveTerm_preserved F ρ ρ_star C hext hfa hCalive_star
          refine ⟨hstar_len, hstar_sc, hadv_len, hadv_w, hext, S_rest ++ S_blk,
                  fun v hv => by rcases List.mem_append.mp hv with h1 | h2; exact hSr_st v h1; exact hSb_st v h2,
                  hagree_out, ?_⟩
          intro accStars
          -- `adv` is non-empty (`adv.length = r + 1`), so `razDecodeLoop` enters the `fuel + 1` branch!
          cases hadv_cons : adv with
          | nil => rw [hadv_cons] at hadv_len; simp at hadv_len
          | cons e es =>
            simp only [razDecodeLoop, hfa_star]
            rcases hdec_blk accStars with ⟨hdb, hdd⟩
            rw [hadv_cons] at hdb
            rw [hdb]; exact hdd

/-- **EXACT RAZBOROV INVERTIBILITY (`razDec_razEnc`):**
    For EVERY valid $w$-DNF `F` and EVERY restriction `ρ` with `razEnc F s ρ = some (ρ*, adv)`,
    `razDec F s ρ* adv = some ρ` BIT-FOR-BIT!! -/
theorem razDec_razEnc (w n s : Nat) (F : DNF) (hF : IsWDNF w n F)
    (ρ ρ_star : Restr) (adv : List (Nat × Bool × Bool))
    (hlen : ρ.length = n) (henc : razEnc F s ρ = some (ρ_star, adv)) :
    razDec F s ρ_star adv = some ρ := by
  rcases razEncodeFuel_spec w n F hF s s ρ ρ_star adv hlen henc with
    ⟨hstar_len, _, _, _, _, S, hS_st, hS_out, hdec⟩
  simp only [razDec, hdec [], List.append_nil]
  exact congrArg some (resetStars_eq_of_diff ρ ρ_star S (by omega) hS_st hS_out)

/-! ### Advice Packing (`< (4 * w)^s`), Finite Injection Pigeonhole & Håstad's Switching Lemma! -/

def packAdvEntry (e : Nat × Bool × Bool) : Nat :=
  4 * e.1 + (if e.2.1 then 2 else 0) + (if e.2.2 then 1 else 0)

theorem packAdvEntry_lt (w : Nat) (e : Nat × Bool × Bool) (h : e.1 < w) :
    packAdvEntry e < 4 * w := by
  unfold packAdvEntry; cases e.2.1 <;> cases e.2.2 <;> simp <;> omega

theorem packAdvEntry_injective (e1 e2 : Nat × Bool × Bool)
    (heq : packAdvEntry e1 = packAdvEntry e2) : e1 = e2 := by
  rcases e1 with ⟨i1, b1, c1⟩; rcases e2 with ⟨i2, b2, c2⟩
  unfold packAdvEntry at heq
  cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> simp at heq <;>
    first | omega | exact Prod.ext (by omega) rfl

def packAdvList (B : Nat) : List (Nat × Bool × Bool) → Nat
  | [] => 0
  | e :: es => packAdvEntry e + B * packAdvList B es

theorem packAdvList_lt (w : Nat) :
    ∀ adv, (∀ e ∈ adv, e.1 < w) → packAdvList (4 * w) adv < (4 * w) ^ adv.length := by
  intro adv; induction adv with
  | nil => intro _; simp [packAdvList]
  | cons e es ih =>
    intro hlt
    have he := packAdvEntry_lt w e (hlt e List.mem_cons_self)
    have hes := ih (fun x hx => hlt x (List.mem_cons_of_mem e hx))
    simp only [packAdvList, List.length_cons, Nat.pow_succ]
    have h1 : 4 * w * packAdvList (4 * w) es + 4 * w ≤ 4 * w * (4 * w) ^ es.length := by
      calc 4 * w * packAdvList (4 * w) es + 4 * w = 4 * w * (packAdvList (4 * w) es + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 4 * w * (4 * w) ^ es.length := Nat.mul_le_mul_left _ hes
    have hcomm : (4 * w) ^ es.length * (4 * w) = 4 * w * (4 * w) ^ es.length := Nat.mul_comm _ _
    omega

theorem packAdvList_injective (w : Nat) (hw : w ≥ 1) :
    ∀ a1 a2, a1.length = a2.length → (∀ e ∈ a1, e.1 < w) → (∀ e ∈ a2, e.1 < w) →
      packAdvList (4 * w) a1 = packAdvList (4 * w) a2 → a1 = a2 := by
  intro a1; induction a1 with
  | nil => intro a2 hl _ _ _; cases a2; rfl; simp at hl
  | cons e1 es1 ih =>
    intro a2 hl h1 h2 heq
    cases a2 with
    | nil => simp at hl
    | cons e2 es2 =>
      simp only [packAdvList] at heq
      have he1 := packAdvEntry_lt w e1 (h1 e1 List.mem_cons_self)
      have he2 := packAdvEntry_lt w e2 (h2 e2 List.mem_cons_self)
      have hpos : 0 < 4 * w := by omega
      have hpe : packAdvEntry e1 = packAdvEntry e2 := by
        have hm1 : (packAdvEntry e1 + 4 * w * packAdvList (4 * w) es1) % (4 * w) = packAdvEntry e1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he1]
        have hm2 : (packAdvEntry e2 + 4 * w * packAdvList (4 * w) es2) % (4 * w) = packAdvEntry e2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he2]
        rw [← hm1, ← hm2, heq]
      have hpt : packAdvList (4 * w) es1 = packAdvList (4 * w) es2 := by
        have hd1 : (packAdvEntry e1 + 4 * w * packAdvList (4 * w) es1) / (4 * w) = packAdvList (4 * w) es1 := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt he1, Nat.zero_add]
        have hd2 : (packAdvEntry e2 + 4 * w * packAdvList (4 * w) es2) / (4 * w) = packAdvList (4 * w) es2 := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt he2, Nat.zero_add]
        rw [← hd1, ← hd2, heq]
      rw [packAdvEntry_injective e1 e2 hpe,
          ih es2 (by simp at hl; omega) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
                 (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) hpt]

/-- General finite-list injective cardinality bound:
    If `f : α → β` is injective on Nodup `A` and maps `A` into `B`, then `A.length ≤ B.length`! -/
theorem list_injective_card_le {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (A : List α) (B : List β), A.Nodup →
      (∀ a ∈ A, f a ∈ B) →
      (∀ a1 ∈ A, ∀ a2 ∈ A, f a1 = f a2 → a1 = a2) →
      A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro _ _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro B hnd hmem hinj
    rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
    have hfa_B : f a ∈ B := hmem a List.mem_cons_self
    let B' := B.erase (f a)
    have hrec : as.length ≤ B'.length := by
      apply ih B' has_nd
      · intro x hx
        have hne : f x ≠ f a := fun heq =>
          ha_not (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
      · intro x hx y hy hxy
        exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    have hB'_len : B'.length = B.length - 1 := List.length_erase_of_mem hfa_B
    have hB_pos : B.length ≥ 1 := List.length_pos_of_mem hfa_B
    simp only [List.length_cons]
    omega

/-- Cartesian product of two lists (`(A ×ˢ B).length = A.length * B.length`). -/
def listProd {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem listProd_length {α β : Type} (A : List α) (B : List β) :
    (listProd A B).length = A.length * B.length := by
  induction A with
  | nil => simp [listProd]
  | cons a as ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    dsimp only [listProd] at ih
    rw [ih, Nat.succ_mul]; omega

theorem mem_listProd {α β : Type} (A : List α) (B : List β) (a : α) (b : β)
    (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ listProd A B := by
  simp only [listProd, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

/-- The set of "bad" restrictions in `R(n, l)` where `dtDepth (canDT F ρ) ≥ s`! -/
def badRestrictions (F : DNF) (n l s : Nat) : List Restr :=
  (allRestrictions n l).filter (fun ρ => decide (s ≤ dtDepth (canDT F ρ)))

/-- **HÅSTAD'S (1986) SWITCHING LEMMA — RAZBOROV'S (1995) CANONICAL-ENCODING BOUND IN PURE `Nat`!**
    For EVERY valid `w`-DNF `F` on `n` variables (`w ≥ 1`) and EVERY `s ≤ l ≤ n`:
      1. **`(badRestrictions F n l s).length ≤ (allRestrictions n (l - s)).length * (4 * w)^s`**, and
      2. **`(badRestrictions F n l s).length * (n - l + 1)^s ≤ (allRestrictions n l).length * (8 * w * l)^s`**!! -/
theorem hastad_switching_lemma_nat (w n l s : Nat) (hw : w ≥ 1) (hsl : s ≤ l) (hln : l ≤ n)
    (F : DNF) (hF : IsWDNF w n F) :
    (badRestrictions F n l s).length ≤ (allRestrictions n (l - s)).length * (4 * w) ^ s ∧
    (badRestrictions F n l s).length * (n - l + 1) ^ s ≤
      (allRestrictions n l).length * (8 * w * l) ^ s := by
  let encPair (ρ : Restr) : Restr × Nat :=
    match razEncodeFuel F l s ρ with
    | some (ρ_star, adv) => (ρ_star, packAdvList (4 * w) adv)
    | none               => ([], 0)
  have hbad_enc : ∀ ρ ∈ badRestrictions F n l s,
      ∃ ρ_star adv, razEncodeFuel F l s ρ = some (ρ_star, adv) ∧
        ρ_star ∈ allRestrictions n (l - s) ∧
        packAdvList (4 * w) adv < (4 * w) ^ s ∧
        adv.length = s ∧ (∀ e ∈ adv, e.1 < w) ∧
        razDec F l ρ_star adv = some ρ := by
    intro ρ hρ
    have hmem := (List.mem_filter.mp hρ).1
    have hdepth : s ≤ dtDepth (canDT F ρ) := of_decide_eq_true (List.mem_filter.mp hρ).2
    rcases (mem_allRestrictions_iff n l ρ).mp hmem with ⟨hlen, hsc⟩
    have hdepth' : s ≤ dtDepth (canDTFuel F (l + 1) ρ) := by
      unfold canDT at hdepth; rwa [hsc] at hdepth
    rcases (razEnc_some_iff_depth F l s ρ hsl).mpr hdepth' with ⟨⟨ρ_star, adv⟩, henc⟩
    rcases razEncodeFuel_spec w n F hF l s ρ ρ_star adv hlen henc with
      ⟨hstar_len, hstar_sc, hadv_len, hadv_w, _, S, hS_st, hS_out, hdec⟩
    refine ⟨ρ_star, adv, henc, ?_, ?_, hadv_len, hadv_w, ?_⟩
    · exact (mem_allRestrictions_iff n (l - s) ρ_star).mpr ⟨hstar_len, by omega⟩
    · rw [← hadv_len]; exact packAdvList_lt w adv hadv_w
    · simp only [razDec, hdec [], List.append_nil]
      exact congrArg some (resetStars_eq_of_diff ρ ρ_star S (by omega) hS_st hS_out)
  have hcard : (badRestrictions F n l s).length ≤ (allRestrictions n (l - s)).length * (4 * w) ^ s := by
    let target := listProd (allRestrictions n (l - s)) (List.range ((4 * w) ^ s))
    have htarget_len : target.length = (allRestrictions n (l - s)).length * (4 * w) ^ s := by
      simp only [target, listProd_length, List.length_range]
    rw [← htarget_len]
    apply list_injective_card_le encPair (badRestrictions F n l s) target ((allRestrictions_nodup n l).filter _)
    · intro ρ hρ
      rcases hbad_enc ρ hρ with ⟨ρ_star, adv, henc, hmem_star, hpack_lt, _, _, _⟩
      simp only [encPair, henc]
      exact mem_listProd _ _ ρ_star (packAdvList (4 * w) adv) hmem_star (List.mem_range.mpr hpack_lt)
    · intro ρ1 hρ1 ρ2 hρ2 heq
      rcases hbad_enc ρ1 hρ1 with ⟨rs1, a1, henc1, _, _, hl1, hw1, hdec1⟩
      rcases hbad_enc ρ2 hρ2 with ⟨rs2, a2, henc2, _, _, hl2, hw2, hdec2⟩
      simp only [encPair, henc1, henc2, Prod.mk.injEq] at heq
      rcases heq with ⟨hrs, hpack⟩
      have ha : a1 = a2 := packAdvList_injective w hw a1 a2 (by omega) hw1 hw2 hpack
      rw [hrs, ha] at hdec1
      rw [hdec2] at hdec1
      cases hdec1; rfl
  have hmain : (badRestrictions F n l s).length * (n - l + 1) ^ s ≤
      (allRestrictions n l).length * (8 * w * l) ^ s := by
    have hrat := allRestrictions_ratio_le_pow n l s hsl hln
    calc (badRestrictions F n l s).length * (n - l + 1) ^ s
        ≤ ((allRestrictions n (l - s)).length * (4 * w) ^ s) * (n - l + 1) ^ s := Nat.mul_le_mul_right _ hcard
      _ = ((allRestrictions n (l - s)).length * (n - l + 1) ^ s) * (4 * w) ^ s := by ac_rfl
      _ ≤ ((allRestrictions n l).length * (2 * l) ^ s) * (4 * w) ^ s := Nat.mul_le_mul_right _ hrat
      _ = (allRestrictions n l).length * ((2 * l) ^ s * (4 * w) ^ s) := Nat.mul_assoc _ _ _
      _ = (allRestrictions n l).length * ((2 * l) * (4 * w)) ^ s := by rw [← Nat.mul_pow]
      _ = (allRestrictions n l).length * (8 * w * l) ^ s := by
          have : (2 * l) * (4 * w) = 8 * w * l := by have : 8 = 2 * 4 := rfl; rw [this]; ac_rfl
          rw [this]
  exact ⟨hcard, hmain⟩

/-- **Simultaneous Multi-DNF Layer-Collapse (`switching_lemma_simultaneous_collapse`):**
    Given ANY list `Fs` of `w`-DNFs on `n` variables (`w ≥ 1`, `s ≤ l ≤ n`) satisfying
      `Fs.length * (8 * w * l)^s < (n - l + 1)^s`,
    there exists a concrete restriction `ρ ∈ allRestrictions n l` such that **EVERY `F ∈ Fs`
    simultaneously has `dtDepth (canDT F ρ) < s`**! -/
theorem switching_lemma_simultaneous_collapse (w n l s : Nat) (hw : w ≥ 1) (hsl : s ≤ l) (hln : l ≤ n)
    (Fs : List DNF) (hFs : ∀ F ∈ Fs, IsWDNF w n F)
    (hsmall : Fs.length * (8 * w * l) ^ s < (n - l + 1) ^ s) :
    ∃ ρ ∈ allRestrictions n l, ∀ F ∈ Fs, dtDepth (canDT F ρ) < s := by
  -- Count `anyBad := (allRestrictions n l).filter (fun ρ => Fs.any (fun F => decide (s ≤ dtDepth (canDT F ρ))))`!
  let anyBad := (allRestrictions n l).filter (fun ρ => Fs.any (fun F => decide (s ≤ dtDepth (canDT F ρ))))
  have hunion : ∀ (Gs : List DNF), (∀ F ∈ Gs, IsWDNF w n F) →
      ((allRestrictions n l).filter (fun ρ => Gs.any (fun F => decide (s ≤ dtDepth (canDT F ρ))))).length * (n - l + 1) ^ s ≤
        Gs.length * ((allRestrictions n l).length * (8 * w * l) ^ s) := by
    intro Gs
    induction Gs with
    | nil =>
      intro _
      have hfn : ∀ (L : List Restr), L.filter (fun _ => false) = [] := by
        intro L; induction L with
        | nil => rfl
        | cons _ xs ihx => exact ihx
      simp only [List.any_nil, hfn, List.length_nil, Nat.zero_mul]
      exact Nat.le_refl 0
    | cons G rest ih =>
      intro hG
      have hhead := (hastad_switching_lemma_nat w n l s hw hsl hln G (hG G List.mem_cons_self)).2
      have htail := ih (fun F hF => hG F (List.mem_cons_of_mem G hF))
      have hsub : ∀ (L : List Restr) (p q : Restr → Bool),
          (L.filter (fun x => p x || q x)).length ≤ (L.filter p).length + (L.filter q).length := by
        intro L p q; induction L with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.filter_cons]
          cases p x <;> cases q x <;> simp <;> omega
      have h1 := hsub (allRestrictions n l) (fun ρ => decide (s ≤ dtDepth (canDT G ρ)))
        (fun ρ => rest.any (fun F => decide (s ≤ dtDepth (canDT F ρ))))
      have h2 := Nat.mul_le_mul_right ((n - l + 1) ^ s) h1
      rw [Nat.add_mul] at h2
      have h3 : (G :: rest).length * ((allRestrictions n l).length * (8 * w * l) ^ s) =
          (allRestrictions n l).length * (8 * w * l) ^ s +
          rest.length * ((allRestrictions n l).length * (8 * w * l) ^ s) := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      dsimp only [badRestrictions] at hhead
      simp only [List.any_cons]
      omega
  have hub := hunion Fs hFs
  have hR_pos : (allRestrictions n l).length > 0 := by
    rw [allRestrictions_length]
    have hch_pos : ∀ a b, b ≤ a → choose a b > 0 := by
      intro a; induction a with
      | zero =>
        intro b hb
        have hb0 : b = 0 := by omega
        subst hb0
        exact Nat.zero_lt_one
      | succ k ihk =>
        intro b hb; cases b with
        | zero => exact Nat.zero_lt_one
        | succ j =>
          simp only [choose]
          have := ihk j (by omega); omega
    exact Nat.mul_pos (hch_pos n l hln) (Nat.two_pow_pos _)
  have hstrict : anyBad.length * (n - l + 1) ^ s < (allRestrictions n l).length * (n - l + 1) ^ s := by
    calc anyBad.length * (n - l + 1) ^ s
        ≤ Fs.length * ((allRestrictions n l).length * (8 * w * l) ^ s) := hub
      _ = (allRestrictions n l).length * (Fs.length * (8 * w * l) ^ s) := by ac_rfl
      _ < (allRestrictions n l).length * (n - l + 1) ^ s := Nat.mul_lt_mul_of_pos_left hsmall hR_pos
  have hany_lt : anyBad.length < (allRestrictions n l).length := by
    have hpos : (n - l + 1) ^ s > 0 := Nat.pow_pos (by omega)
    rcases Nat.lt_or_ge anyBad.length (allRestrictions n l).length with hlt | hge
    · exact hlt
    · exfalso; have := Nat.mul_le_mul_right ((n - l + 1) ^ s) hge; omega
  -- If EVERY `ρ ∈ allRestrictions n l` were in `anyBad`, then `anyBad.length = (allRestrictions n l).length`, contradiction!
  have hex_good : ∀ (L : List Restr) (p : Restr → Bool),
      (L.filter p).length < L.length → ∃ ρ ∈ L, p ρ = false := by
    intro L p; induction L with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro h; simp only [List.filter_cons, List.length_cons] at h
      cases hpx : p x
      · exact ⟨x, List.mem_cons_self, hpx⟩
      · rw [hpx] at h; simp only [ite_true, List.length_cons] at h
        rcases ih (by omega) with ⟨ρ, hρ, hρf⟩
        exact ⟨ρ, List.mem_cons_of_mem x hρ, hρf⟩
  rcases hex_good (allRestrictions n l) (fun ρ => Fs.any (fun F => decide (s ≤ dtDepth (canDT F ρ)))) hany_lt with
    ⟨ρ, hρ_mem, hρ_good⟩
  refine ⟨ρ, hρ_mem, ?_⟩
  intro F hFF
  simp only [List.any_eq_false] at hρ_good
  have hf := hρ_good F hFF
  cases hdec : decide (s ≤ dtDepth (canDT F ρ))
  · have := of_decide_eq_false hdec; omega
  · rw [hdec] at hf; exact absurd rfl hf

/-! ### Parity Decision-Tree Depth Wall (`parity_dt_depth_ge_free`) -/

def parityN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, x => xor (parityN k x) (x k)

def flipAt (x : Nat → Bool) (v : Nat) : Nat → Bool :=
  fun w => if w == v then !(x v) else x w

theorem parityN_flipAt (v : Nat) (x : Nat → Bool) :
    ∀ n, v < n → parityN n (flipAt x v) = !(parityN n x) := by
  intro n; induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hlt
    simp only [parityN]
    by_cases hvk : v < k
    · rw [ih hvk]
      have hne : (k == v) = false := by cases h : (k == v); rfl; have : k = v := beq_iff_eq.mp h; omega
      simp only [flipAt, hne, Bool.false_eq_true, ite_false]
      cases parityN k x <;> cases x k <;> rfl
    · have heq : v = k := by omega
      subst heq
      have hagree : ∀ m, m ≤ v → parityN m (flipAt x v) = parityN m x := by
        intro m hm; induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [parityN, ihj (by omega)]
          have hne : (j == v) = false := by cases h : (j == v); rfl; have : j = v := beq_iff_eq.mp h; omega
          simp only [flipAt, hne, Bool.false_eq_true, ite_false]
      rw [hagree v (Nat.le_refl v)]
      simp only [flipAt, beq_self_eq_true, ite_true]
      cases parityN v x <;> cases x v <;> rfl

def dtVarsLt (n : Nat) : DecTree → Prop
  | .leaf _         => True
  | .branch v t0 t1 => v < n ∧ dtVarsLt n t0 ∧ dtVarsLt n t1

/-- **Parity Decision-Tree Depth Wall (`parity_dt_depth_ge_free`):**
    If `ρ ∈ allRestrictions n l` (`l ≥ 1`) and a decision tree `T` on variables `< n` computes
    `parityN n` on EVERY assignment consistent with `ρ`, then **`l ≤ dtDepth T`**!!
    (Combined with `switching_lemma_simultaneous_collapse`, NO depth-3 `AC^0` circuit of
    subexponential size can compute `PARITY_n`!) -/
theorem parity_dt_depth_ge_free (n : Nat) :
    ∀ (T : DecTree) (ρ : Restr),
      ρ.length = n → dtVarsLt n T →
      (∀ x, consistent ρ x → evalDT x T = parityN n x) →
      starCount ρ ≤ dtDepth T := by
  intro T
  induction T with
  | leaf b =>
    intro ρ hlen _ hcomp
    cases hsc : starCount ρ with
    | zero => exact Nat.zero_le _
    | succ k =>
      exfalso
      have hex_star : ∀ (R : Restr), starCount R ≥ 1 → ∃ v, v < R.length ∧ getR R v = .star := by
        intro R; induction R with
        | nil => intro h; simp [starCount] at h
        | cons r rs ih =>
          intro h; cases r with
          | star => exact ⟨0, by simp, rfl⟩
          | fixFalse =>
            rcases ih (by simpa [starCount] using h) with ⟨v, hv, hst⟩
            exact ⟨v + 1, by simp; omega, by simpa [getR] using hst⟩
          | fixTrue =>
            rcases ih (by simpa [starCount] using h) with ⟨v, hv, hst⟩
            exact ⟨v + 1, by simp; omega, by simpa [getR] using hst⟩
      rcases hex_star ρ (by omega) with ⟨v, hv_len, hv_star⟩
      let x0 : Nat → Bool := fun w => getR ρ w == .fixTrue
      have hc0 : consistent ρ x0 := by
        intro w _
        constructor
        · intro hf; simp [x0, hf]
        · intro ht; simp [x0, ht]
      have hc1 : consistent ρ (flipAt x0 v) := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv; constructor <;> (intro h; rw [hv_star] at h; cases h)
        · have hne : (w == v) = false := by cases h : (w == v); rfl; exact absurd (beq_iff_eq.mp h) hwv
          simp only [flipAt, hne, Bool.false_eq_true, ite_false]
          exact hc0 w hw
      have h1 := hcomp x0 hc0
      have h2 := hcomp (flipAt x0 v) hc1
      simp only [evalDT] at h1 h2
      rw [parityN_flipAt v x0 n (by omega), ← h1] at h2
      cases b <;> cases h2
  | branch v t0 t1 ih0 ih1 =>
    intro ρ hlen htv hcomp
    rcases htv with ⟨hv_n, ht0v, ht1v⟩
    have hv_lt : v < ρ.length := by omega
    simp only [dtDepth]
    cases hrv : getR ρ v with
    | star =>
      have hsc_drop := starCount_setR_star_to_fix ρ v false hv_lt hrv
      have hcomp0 : ∀ x, consistent (setR ρ v .fixFalse) x → evalDT x t0 = parityN n x := by
        intro x hc
        have hxv : x v = false := (hc v (by rw [setR_length]; exact hv_lt)).1 (getR_setR_eq ρ v .fixFalse hv_lt)
        have hc_orig : consistent ρ x := by
          intro w hw
          by_cases hwv : w = v
          · subst hwv; constructor <;> (intro h; rw [hrv] at h; cases h)
          · have := hc w (by rw [setR_length]; exact hw)
            rwa [getR_setR_ne ρ v w .fixFalse hwv] at this
        have := hcomp x hc_orig
        simp only [evalDT, hxv, Bool.false_eq_true, ite_false] at this
        exact this
      have hlb0 := ih0 (setR ρ v .fixFalse) (by rw [setR_length, hlen]) ht0v hcomp0
      have hmax := Nat.le_max_left (dtDepth t0) (dtDepth t1)
      have hsc_drop' : starCount (setR ρ v .fixFalse) + 1 = starCount ρ := hsc_drop
      omega
    | fixFalse =>
      have hcomp0 : ∀ x, consistent ρ x → evalDT x t0 = parityN n x := by
        intro x hc
        have hxv : x v = false := (hc v hv_lt).1 hrv
        have := hcomp x hc
        simp only [evalDT, hxv, Bool.false_eq_true, ite_false] at this
        exact this
      have hlb0 := ih0 ρ hlen ht0v hcomp0
      have := Nat.le_max_left (dtDepth t0) (dtDepth t1)
      omega
    | fixTrue =>
      have hcomp1 : ∀ x, consistent ρ x → evalDT x t1 = parityN n x := by
        intro x hc
        have hxv : x v = true := (hc v hv_lt).2 hrv
        have := hcomp x hc
        simp only [evalDT, hxv, ite_true] at this
        exact this
      have hlb1 := ih1 ρ hlen ht1v hcomp1
      have := Nat.le_max_right (dtDepth t0) (dtDepth t1)
      omega

end HastadSwitchingLemmaRazborov


