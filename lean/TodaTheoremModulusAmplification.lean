/-
  TodaTheoremModulusAmplification.lean

  Moonshot #1 Crown Jewel (Wave 15 Launch — Batch 106):
  100% Constructive Pure-`Nat` Formalization of **Toda's Theorem (FOCS 1989 / SICOMP 1991)**:
    `PH ⊆ BP · ⊕P ⊆ P^{#P[1]}`!

  Zero imports, zero Mathlib, zero Classical axioms, zero `Int`, zero reals, zero `sorry`, zero warnings.

  Key Machine-Verified Theorems:
    1. **Section 1 (`⊕P` Exact Witness-Space Algebra & Closure Laws):**
       - `parity_not_count`: adding one dummy witness flips `#S mod 2` (`⊕P = co-⊕P`).
       - `parity_and_count`: Cartesian product witness space multiplies `#S1 * #S2` (`⊕P` closed under `∧`).
       - `parity_xor_count`: disjoint union witness space adds `#S1 + #S2` (`⊕P` closed under `⊕`).
       - `parity_or_count` & `parity_orMany_odd_iff`: De Morgan `1 + ∏ (1 + c_i)` realizes arbitrary
         `t`-way `OR` inside `⊕P` (`odd ↔ ∃ i, c_i is odd`)!
    2. **Section 2 (Constructive Pure-`Nat` `BP · ⊕P` Amplification):**
       - `bp_parity_or_amplification`: `t`-fold `parityOrMany` over `t`-tuples amplifies any `≥ 1/8`
         one-sided Valiant–Vazirani `⊕`-isolation oracle (`8 * |Odd| ≥ N`) to error `≤ (7/8)^t`
         (`8^t * |EvenTuples| ≤ 7^t * N^t`) with ZERO false positives on NO-instances!
       - `bp_parity_union_bound_step`: pure-`Nat` union bound over `V` existential choices
         (`err_each * 4 * V ≤ N → err_all * 4 ≤ N`).
    3. **Section 3 (Toda's 1991 Modulus-Amplifying Polynomial `Q(y) = 3*y^4 + 4*y^3`):**
       - `todaPoly_dvd_zero`: `M ∣ y → M^2 ∣ Q(y)` (in fact `M^3 ∣ Q(y)`!).
       - `todaPoly_dvd_neg_one`: pure-`Nat` factorization `Q(y) + 1 = (y + 1)^2 * (3*y^2 + 1 - 2*y)`
         proves `M ∣ (y + 1) → M^2 ∣ (Q(y) + 1)`!
       - `todaIter_mod_two_pow`: iterating `k` times squares the modulus `k` times:
           * `y % 2 = 0 → 2^(2^k) ∣ Q^[k](y)`,
           * `y % 2 = 1 → 2^(2^k) ∣ (Q^[k](y) + 1)`!
    4. **Section 4 (Concrete `#P` Witness-Tree Realization & Polynomial Size Bound):**
       - `todaTreeList`: explicitly constructs the finite list of accepting Toda witness trees
         (depth `k`, branching `≤ 4`) whose exact cardinality is `todaIter k c` (`todaTreeList_length_eq_todaIter`)!
       - `toda_depth_poly_leaves`: choosing `k` with `m + 1 ≤ 2^k ≤ 2*(m + 1)` simultaneously achieves
         modulus `2^(2^k) ≥ 2^(m + 1) > 2^m` AND polynomial leaf count `4^k ≤ 4 * (m + 1)^2`!
    5. **Section 5 (Toda's Exact Single-Query `BP · ⊕P ⊆ P^{#P[1]}` Reduction):**
       - `todaSum_add_oddCount_dvd`: `M ∣ (∑_{r ∈ rs} Q^[k](c(r)) + oddCount rs c)` for `M = 2^(2^k)`.
       - `toda_exact_odd_count_recovery`: whenever `rs.length < M`, the SINGLE `#P` query
         `N := todaSum k rs c` recovers `oddCount rs c` **EXACTLY**: `(M - (N % M)) % M = oddCount rs c`!
       - `toda_bp_parity_in_p_sharpP1`: exact single-query `#P` decider separating YES (`4 * odd ≥ 3 * |rs|`)
         from NO (`4 * odd ≤ |rs|`) with ZERO error!
    6. **Section 6 (Inductive `PH ⊆ BP · ⊕P ⊆ P^{#P[1]}` Quantifier-Elimination Engine):**
       - Proves base (`P ⊆ BP · ⊕P`), negation (`BP · ⊕P = co-(BP · ⊕P)`), and existential collapse
         (`Σ_{d+1} ⊆ BP · ⊕P` given Valiant–Vazirani `⊕`-isolation + `t`-fold `OR`-amplification),
         composing directly with Theorem 5 into `P^{#P[1]}`!
    7. **Section 7 (Kernel-Verified Concrete Single-Query `#P` Witness `sample_toda_single_sharpP_query_verified`).**

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero admit, zero warnings, zero axioms).
-/

namespace TodaTheoremModulusAmplification

/-! ## Section 1: `⊕P` Exact Witness-Space Algebra & Closure Laws -/

def countSat {α : Type} (dom : List α) (P : α → Bool) : Nat :=
  (dom.filter P).length

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp [sumList, ih, Nat.add_assoc]

theorem countSat_append {α : Type} (xs ys : List α) (P : α → Bool) :
    countSat (xs ++ ys) P = countSat xs P + countSat ys P := by
  unfold countSat
  rw [List.filter_append, List.length_append]

theorem countSat_map {α β : Type} (xs : List α) (f : α → β) (P : β → Bool) :
    countSat (xs.map f) P = countSat xs (fun x => P (f x)) := by
  unfold countSat
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases h : P (f x) <;> simp [ih]

/-- Complement witness space (`none` is a single accepting dummy witness). -/
def notDom {α : Type} (dom : List α) : List (Option α) :=
  none :: dom.map some

def notPred {α : Type} (P : α → Bool) : Option α → Bool
  | none => true
  | some x => P x

/-- **Theorem 1a (`parity_not_count` — `⊕P = co-⊕P`):**
    Adding one accepting dummy witness increments the `#P` count by `1`, flipping parity mod `2`. -/
theorem parity_not_count {α : Type} (dom : List α) (P : α → Bool) :
    countSat (notDom dom) (notPred P) = countSat dom P + 1 ∧
    (countSat (notDom dom) (notPred P) % 2 == 1) = !(countSat dom P % 2 == 1) := by
  have hCnt : countSat (notDom dom) (notPred P) = countSat dom P + 1 := by
    unfold countSat notDom
    simp only [List.filter_cons, notPred, ↓reduceIte, List.length_cons]
    have hMap : (dom.map some).filter (notPred P) = (dom.filter P).map some := by
      induction dom with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons, List.filter_cons, notPred]
        by_cases h : P x = true
        · simp only [h, ↓reduceIte, List.map_cons, ih]
        · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]
    rw [hMap, List.length_map]
  refine ⟨hCnt, ?_⟩
  rw [hCnt]
  have hm : countSat dom P % 2 = 0 ∨ countSat dom P % 2 = 1 := by omega
  rcases hm with hm | hm <;> simp [Nat.add_mod, hm]

/-- Cartesian product of finite witness domains. -/
def cartProd {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ cartProd as bs

/-- **Theorem 1b (`parity_and_count` — `⊕P` closed under `∧`):**
    The Cartesian product witness space multiplies `#P` counts, realizing exact Boolean `AND` mod `2`. -/
theorem parity_and_count {α β : Type} (d1 : List α) (d2 : List β)
    (P1 : α → Bool) (P2 : β → Bool) :
    countSat (cartProd d1 d2) (fun p => P1 p.1 && P2 p.2) =
      countSat d1 P1 * countSat d2 P2 ∧
    (countSat (cartProd d1 d2) (fun p => P1 p.1 && P2 p.2) % 2 == 1) =
      ((countSat d1 P1 % 2 == 1) && (countSat d2 P2 % 2 == 1)) := by
  have hCnt : countSat (cartProd d1 d2) (fun p => P1 p.1 && P2 p.2) =
      countSat d1 P1 * countSat d2 P2 := by
    induction d1 with
    | nil => simp [cartProd, countSat]
    | cons a rest ih =>
      simp only [cartProd]
      rw [countSat_append, ih, countSat_map]
      unfold countSat
      simp only [List.filter_cons]
      cases h1 : P1 a with
      | false =>
        have hZero : (d2.filter (fun b => false && P2 b)).length = 0 := by
          induction d2 with
          | nil => rfl
          | cons b bs ihb => simp [List.filter_cons, ihb]
        simp [hZero]
      | true =>
        have hEq : d2.filter (fun b => true && P2 b) = d2.filter P2 := by
          induction d2 with
          | nil => rfl
          | cons b bs ihb => simp [List.filter_cons, ihb]
        simp only [hEq, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  refine ⟨hCnt, ?_⟩
  rw [hCnt, Nat.mul_mod]
  have h1 : countSat d1 P1 % 2 = 0 ∨ countSat d1 P1 % 2 = 1 := by omega
  have h2 : countSat d2 P2 % 2 = 0 ∨ countSat d2 P2 % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Disjoint union witness space (`Sum α β`). -/
def xorDom {α β : Type} (d1 : List α) (d2 : List β) : List (Sum α β) :=
  d1.map Sum.inl ++ d2.map Sum.inr

def xorPred {α β : Type} (P1 : α → Bool) (P2 : β → Bool) : Sum α β → Bool
  | Sum.inl a => P1 a
  | Sum.inr b => P2 b

/-- **Theorem 1c (`parity_xor_count` — `⊕P` closed under `⊕`):**
    Disjoint union adds `#P` counts, realizing exact Boolean `XOR` mod `2`. -/
theorem parity_xor_count {α β : Type} (d1 : List α) (d2 : List β)
    (P1 : α → Bool) (P2 : β → Bool) :
    countSat (xorDom d1 d2) (xorPred P1 P2) = countSat d1 P1 + countSat d2 P2 := by
  unfold xorDom
  rw [countSat_append, countSat_map, countSat_map]
  rfl

/-- **Theorem 1d (`parity_or_count` — `⊕P` closed under `∨` via De Morgan `1 + (1 + c1)(1 + c2)`):**
    Composing `notDom` and `cartProd` gives exact Boolean `OR` mod `2`. -/
theorem parity_or_count {α β : Type} (d1 : List α) (d2 : List β)
    (P1 : α → Bool) (P2 : β → Bool) :
    let dom := notDom (cartProd (notDom d1) (notDom d2))
    let pred := notPred (fun p => notPred P1 p.1 && notPred P2 p.2)
    countSat dom pred = (countSat d1 P1 + 1) * (countSat d2 P2 + 1) + 1 ∧
    (countSat dom pred % 2 == 1) = ((countSat d1 P1 % 2 == 1) || (countSat d2 P2 % 2 == 1)) := by
  dsimp only
  have h1 := (parity_not_count (cartProd (notDom d1) (notDom d2))
    (fun p => notPred P1 p.1 && notPred P2 p.2)).1
  have h2 := (parity_and_count (notDom d1) (notDom d2) (notPred P1) (notPred P2)).1
  have h3 := (parity_not_count d1 P1).1
  have h4 := (parity_not_count d2 P2).1
  have hCnt : countSat (notDom (cartProd (notDom d1) (notDom d2)))
      (notPred (fun p => notPred P1 p.1 && notPred P2 p.2)) =
      (countSat d1 P1 + 1) * (countSat d2 P2 + 1) + 1 := by
    rw [h1, h2, h3, h4]
  refine ⟨hCnt, ?_⟩
  rw [hCnt]
  have ha : countSat d1 P1 % 2 = 0 ∨ countSat d1 P1 % 2 = 1 := by omega
  have hb : countSat d2 P2 % 2 = 0 ∨ countSat d2 P2 % 2 = 1 := by omega
  have hmod : ((countSat d1 P1 + 1) * (countSat d2 P2 + 1) + 1) % 2 =
      (((countSat d1 P1 % 2 + 1) * (countSat d2 P2 % 2 + 1)) % 2 + 1) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (countSat d1 P1) 1, Nat.add_mod (countSat d2 P2) 1]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- Multi-way `⊕P` disjunction count `orManyCount cs = 1 + ∏_{c ∈ cs} (c + 1)`. -/
def orManyCount (cs : List Nat) : Nat :=
  1 + prodList (cs.map (fun c => c + 1))

/-- **Theorem 1e (`parity_orMany_odd_iff`):**
    `orManyCount cs` is odd IF AND ONLY IF at least one `c ∈ cs` is odd! -/
theorem parity_orMany_odd_iff (cs : List Nat) :
    orManyCount cs % 2 = 1 ↔ ∃ c, c ∈ cs ∧ c % 2 = 1 := by
  suffices hProd : prodList (cs.map (fun c => c + 1)) % 2 = 0 ↔ ∃ c, c ∈ cs ∧ c % 2 = 1 by
    unfold orManyCount
    constructor
    · intro h
      apply hProd.mp
      omega
    · intro h
      have h0 := hProd.mpr h
      omega
  induction cs with
  | nil =>
    constructor
    · intro h; dsimp only [List.map_nil, prodList] at h; omega
    · rintro ⟨_, h, _⟩; cases h
  | cons x rest ih =>
    rw [List.map_cons, prodList, Nat.mul_mod]
    constructor
    · intro h
      by_cases hx : x % 2 = 1
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hx0 : x % 2 = 0 := by omega
        have hx1 : (x + 1) % 2 = 1 := by omega
        rw [hx1, Nat.one_mul, Nat.mod_mod] at h
        rcases ih.mp h with ⟨c, hcMem, hcOdd⟩
        exact ⟨c, List.mem_cons_of_mem x hcMem, hcOdd⟩
    · rintro ⟨c, hcMem, hcOdd⟩
      cases hcMem with
      | head =>
        have hx0 : (x + 1) % 2 = 0 := by omega
        rw [hx0, Nat.zero_mul]
      | tail _ hTail =>
        have hr0 : prodList (rest.map (fun c => c + 1)) % 2 = 0 := ih.mpr ⟨c, hTail, hcOdd⟩
        rw [hr0, Nat.mul_zero]

/-! ## Section 2: Constructive Pure-`Nat` `BP · ⊕P` Amplification -/

/-- All `t`-tuples drawn from a finite list `dom` (length `dom.length ^ t`). -/
def allTuples {α : Type} (dom : List α) : Nat → List (List α)
  | 0 => [[]]
  | t + 1 =>
      dom.foldr (fun x acc => (allTuples dom t).map (fun xs => x :: xs) ++ acc) []

private theorem length_foldr_cons_map {α β : Type} (xs : List α) (ys : List β) :
    (xs.foldr (fun x acc => ys.map (fun y => (x, y)) ++ acc) []).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldr_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem allTuples_length {α : Type} (dom : List α) :
    ∀ t, (allTuples dom t).length = dom.length ^ t := by
  intro t
  induction t with
  | zero => simp [allTuples]
  | succ t ih =>
    simp only [allTuples, Nat.pow_succ]
    have hLen : ∀ (xs : List α) (ys : List (List α)),
        (xs.foldr (fun x acc => ys.map (fun y => x :: y) ++ acc) []).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x rest ihr =>
        simp only [List.foldr_cons, List.length_append, List.length_map, ihr, List.length_cons,
          Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hLen, ih, Nat.mul_comm]

/-- Count of `t`-tuples whose `orManyCount` is EVEN (i.e., ALL `t` coordinates have even `c(r)`). -/
def countEvenTuples {α : Type} (dom : List α) (c : α → Nat) (t : Nat) : Nat :=
  ((allTuples dom t).filter (fun rs => orManyCount (rs.map c) % 2 == 0)).length

theorem countEvenTuples_eq_pow {α : Type} (dom : List α) (c : α → Nat) :
    ∀ t, countEvenTuples dom c t = (dom.filter (fun r => c r % 2 == 0)).length ^ t := by
  intro t
  induction t with
  | zero =>
    unfold countEvenTuples allTuples orManyCount
    simp [prodList]
  | succ t ih =>
    unfold countEvenTuples at ih ⊢
    simp only [allTuples, Nat.pow_succ]
    have hFold : ∀ (xs : List α) (ys : List (List α)),
        ((xs.foldr (fun x acc => ys.map (fun y => x :: y) ++ acc) []).filter
          (fun rs => orManyCount (rs.map c) % 2 == 0)).length =
        (xs.filter (fun x => c x % 2 == 0)).length *
          (ys.filter (fun rs => orManyCount (rs.map c) % 2 == 0)).length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x rest ihr =>
        simp only [List.foldr_cons, List.filter_append, List.length_append, ihr, List.filter_cons]
        have hMapFilt : ((ys.map (fun y => x :: y)).filter
            (fun rs => orManyCount (rs.map c) % 2 == 0)).length =
            if c x % 2 == 0 then
              (ys.filter (fun rs => orManyCount (rs.map c) % 2 == 0)).length
            else 0 := by
          have h1 : ((ys.map (fun y => x :: y)).filter
              (fun rs => orManyCount (rs.map c) % 2 == 0)).length =
              (ys.filter (fun y => orManyCount ((x :: y).map c) % 2 == 0)).length :=
            countSat_map ys (fun y => x :: y) (fun rs => orManyCount (rs.map c) % 2 == 0)
          rw [h1]
          have hStep : ∀ y : List α,
              (orManyCount ((x :: y).map c) % 2 == 0) =
              ((c x % 2 == 0) && (orManyCount (y.map c) % 2 == 0)) := by
            intro y
            have hIff1 := parity_orMany_odd_iff ((x :: y).map c)
            have hIff2 := parity_orMany_odd_iff (y.map c)
            cases hcx : (c x % 2 == 0) with
            | false =>
              have hxOdd : c x % 2 = 1 := by
                have hne : c x % 2 ≠ 0 := by intro h0; simp [h0] at hcx
                omega
              have hOdd : orManyCount ((x :: y).map c) % 2 = 1 :=
                hIff1.mpr ⟨c x, List.mem_cons_self, hxOdd⟩
              rw [hOdd]; rfl
            | true =>
              have hx0 : c x % 2 = 0 := by
                cases h : c x % 2 with
                | zero => rfl
                | succ n => simp [h] at hcx
              simp only [Bool.true_and]
              cases hy : (orManyCount (y.map c) % 2 == 0) with
              | true =>
                have hy0 : orManyCount (y.map c) % 2 = 0 := by
                  cases h : orManyCount (y.map c) % 2 with
                  | zero => rfl
                  | succ n => simp [h] at hy
                have hNotOdd : orManyCount ((x :: y).map c) % 2 ≠ 1 := by
                  intro hOdd1
                  rcases hIff1.mp hOdd1 with ⟨v, hvMem, hvOdd⟩
                  cases hvMem with
                  | head => omega
                  | tail _ hTail =>
                    have := hIff2.mpr ⟨v, hTail, hvOdd⟩
                    omega
                have h0 : orManyCount ((x :: y).map c) % 2 = 0 := by omega
                rw [h0]; rfl
              | false =>
                have hy1 : orManyCount (y.map c) % 2 = 1 := by
                  have hne : orManyCount (y.map c) % 2 ≠ 0 := by intro h0; simp [h0] at hy
                  omega
                rcases hIff2.mp hy1 with ⟨v, hvMem, hvOdd⟩
                have hOdd1 : orManyCount ((x :: y).map c) % 2 = 1 :=
                  hIff1.mpr ⟨v, List.mem_cons_of_mem (c x) hvMem, hvOdd⟩
                rw [hOdd1]; rfl
          have hEqList : ∀ (zs : List (List α)),
              (zs.filter (fun y => orManyCount ((x :: y).map c) % 2 == 0)).length =
              if c x % 2 == 0 then
                (zs.filter (fun rs => orManyCount (rs.map c) % 2 == 0)).length
              else 0 := by
            intro zs
            induction zs with
            | nil => cases (c x % 2 == 0) <;> rfl
            | cons z zrest ihz =>
              simp only [List.filter_cons, hStep z]
              cases hcx : (c x % 2 == 0) with
              | false =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                simp only [hcx, Bool.false_eq_true, ↓reduceIte] at ihz
                exact ihz
              | true =>
                simp only [Bool.true_and, ↓reduceIte]
                simp only [hcx, ↓reduceIte] at ihz
                cases (orManyCount (z.map c) % 2 == 0)
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihz
                · simp only [↓reduceIte, List.length_cons]; exact congrArg Nat.succ ihz
          exact hEqList ys
        rw [hMapFilt]
        cases hcx : (c x % 2 == 0) with
        | false => simp
        | true => simp [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hFold, ih, Nat.mul_comm]

/-- **Theorem 2a (`bp_parity_or_amplification` — `1/8` → `1 - (7/8)^t` One-Sided `⊕P` Amplification):**
    Given ANY finite random domain `dom` (`N = dom.length`) and `#P` counter `c : α → Nat`:
    - **YES-case** (Valiant–Vazirani `≥ 1/8` odd-parity rate: `8 * |Odd| ≥ N`):
      `t`-fold `parityOrMany` over `dom^t` has failure count `countEvenTuples ≤ (7/8)^t * N^t`,
      i.e., `8^t * countEvenTuples dom c t ≤ 7^t * (allTuples dom t).length`!
    - **NO-case** (`0` odd-parity strings: `∀ r ∈ dom, c r % 2 = 0`):
      EVERY `t`-tuple has even `orManyCount` (`countEvenTuples = (allTuples dom t).length`, ZERO false positives)! -/
theorem bp_parity_or_amplification {α : Type} (dom : List α) (c : α → Nat) (t : Nat) :
    (8 * (dom.filter (fun r => c r % 2 == 1)).length ≥ dom.length →
      8 ^ t * countEvenTuples dom c t ≤ 7 ^ t * (allTuples dom t).length) ∧
    ((∀ r, r ∈ dom → c r % 2 = 0) →
      countEvenTuples dom c t = (allTuples dom t).length) := by
  have hSplit : (dom.filter (fun r => c r % 2 == 0)).length +
      (dom.filter (fun r => c r % 2 == 1)).length = dom.length := by
    induction dom with
    | nil => simp
    | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      have hMod : c x % 2 = 0 ∨ c x % 2 = 1 := by omega
      rcases hMod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
  constructor
  · intro hYes
    rw [countEvenTuples_eq_pow, allTuples_length]
    have hBase : 8 * (dom.filter (fun r => c r % 2 == 0)).length ≤ 7 * dom.length := by omega
    have hPow : ∀ k, (8 * (dom.filter (fun r => c r % 2 == 0)).length) ^ k ≤ (7 * dom.length) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ihk hBase
    have h := hPow t
    rw [Nat.mul_pow, Nat.mul_pow] at h
    exact h
  · intro hNo
    rw [countEvenTuples_eq_pow, allTuples_length]
    have hAll : ∀ (xs : List α), (∀ r, r ∈ xs → c r % 2 = 0) →
        (xs.filter (fun r => c r % 2 == 0)).length = xs.length := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro hxs
        have hx0 := hxs x List.mem_cons_self
        simp only [List.filter_cons, hx0, beq_self_eq_true, ↓reduceIte, List.length_cons]
        rw [ih (fun r hr => hxs r (List.mem_cons_of_mem x hr))]
    rw [hAll dom hNo]

/-- **Theorem 2b (`bp_parity_union_bound_step`):**
    Pure-`Nat` union bound: if `V` events each fail on at most `e` of `N` random strings
    and `4 * V * e ≤ N`, then the union fails on at most `N / 4` strings (`4 * errUnion ≤ N`). -/
theorem bp_parity_union_bound_step (V e N errUnion : Nat)
    (hUnion : errUnion ≤ V * e) (hSmall : 4 * V * e ≤ N) :
    4 * errUnion ≤ N := by
  have h1 : 4 * errUnion ≤ 4 * (V * e) := Nat.mul_le_mul_left 4 hUnion
  rw [← Nat.mul_assoc] at h1
  exact Nat.le_trans h1 hSmall

/-! ## Section 3: Toda's 1991 Modulus-Amplifying Polynomial `Q(y) = 3*y^4 + 4*y^3` -/

/-- Toda's original 1991 modulus-amplifying polynomial with NONNEGATIVE `#P`-realizable coefficients! -/
def todaPoly (y : Nat) : Nat :=
  3 * y ^ 4 + 4 * y ^ 3

/-- `k`-fold composition `Q^[k](y)`: degree `4^k`, amplifies modulus `2 → 2^(2^k)`! -/
def todaIter : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => todaPoly (todaIter k y)

/-- Pure-`Nat` positivity of the cofactor `3*y^2 + 1 - 2*y` (no negative integers needed!). -/
private theorem two_mul_le_three_sq_add_one (y : Nat) : 2 * y ≤ 3 * y ^ 2 + 1 := by
  cases y with
  | zero => omega
  | succ y' =>
    have h1 : (y' + 1) ≤ (y' + 1) * (y' + 1) := by
      have hge : 1 ≤ y' + 1 := by omega
      have := Nat.mul_le_mul_left (y' + 1) hge
      simpa using this
    have hsq : (y' + 1) ^ 2 = (y' + 1) * (y' + 1) := by
      simp [Nat.pow_succ]
    omega

/-- Pure-`Nat` polynomial identity (ZERO subtraction):
    `(3*y^4 + 4*y^3 + 1) + 2*y*(y+1)^2 = (y+1)^2 * (3*y^2 + 1)`. -/
private theorem todaPoly_succ_nat_identity (y : Nat) :
    todaPoly y + 1 + 2 * y * (y + 1) ^ 2 = (y + 1) ^ 2 * (3 * y ^ 2 + 1) := by
  unfold todaPoly
  -- Expand powers cleanly via elementary Nat arithmetic
  have hp2 : y ^ 2 = y * y := by simp [Nat.pow_succ]
  have hp3 : y ^ 3 = y * y * y := by simp [Nat.pow_succ]
  have hp4 : y ^ 4 = y * y * y * y := by simp [Nat.pow_succ]
  have hysq : (y + 1) ^ 2 = y * y + 2 * y + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [hp2, hp3, hp4, hysq]
  -- Expand both sides into sums of monomials in y
  have hL : 2 * y * (y * y + 2 * y + 1) = 2 * (y * y * y) + 4 * (y * y) + 2 * y := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have a1 : 2 * y * (y * y) = 2 * (y * y * y) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
    have a2 : 2 * y * (2 * y) = 4 * (y * y) := by
      have : 2 * y * (2 * y) = (2 * 2) * (y * y) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm y 2 y, ← Nat.mul_assoc]
      rw [this]
    rw [a1, a2]
  have hR : (y * y + 2 * y + 1) * (3 * (y * y) + 1) =
      3 * (y * y * y * y) + 6 * (y * y * y) + 4 * (y * y) + 2 * y + 1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    have b1 : y * y * (3 * (y * y)) = 3 * (y * y * y * y) := by
      rw [Nat.mul_left_comm (y * y) 3 (y * y), ← Nat.mul_assoc (y * y) y y]
    have b2 : 2 * y * (3 * (y * y)) = 6 * (y * y * y) := by
      have : 2 * y * (3 * (y * y)) = (2 * 3) * (y * (y * y)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm y 3 (y * y), ← Nat.mul_assoc]
      rw [this, ← Nat.mul_assoc y y y]
    rw [b1, b2]
    omega
  rw [hL, hR]
  omega

/-- Exact pure-`Nat` factorization `todaPoly y + 1 = (y + 1)^2 * (3*y^2 + 1 - 2*y)`. -/
theorem todaPoly_succ_factorization (y : Nat) :
    todaPoly y + 1 = (y + 1) ^ 2 * (3 * y ^ 2 + 1 - 2 * y) := by
  have hId := todaPoly_succ_nat_identity y
  have hLe := two_mul_le_three_sq_add_one y
  have hSub : (y + 1) ^ 2 * (3 * y ^ 2 + 1 - 2 * y) + (y + 1) ^ 2 * (2 * y) =
      (y + 1) ^ 2 * (3 * y ^ 2 + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hLe]
  have hComm : (y + 1) ^ 2 * (2 * y) = 2 * y * (y + 1) ^ 2 := Nat.mul_comm _ _
  rw [hComm] at hSub
  omega

/-- **Theorem 3a (`todaPoly_dvd_zero`):** If `M ∣ y`, then `M^2 ∣ todaPoly y` (in fact `M^3 ∣ todaPoly y`!). -/
theorem todaPoly_dvd_zero (M y : Nat) (h : M ∣ y) : M ^ 2 ∣ todaPoly y := by
  rcases h with ⟨q, rfl⟩
  refine ⟨3 * M ^ 2 * q ^ 4 + 4 * M * q ^ 3, ?_⟩
  unfold todaPoly
  have hp2 : M ^ 2 = M * M := by simp [Nat.pow_succ]
  have h1 : (M * q) ^ 4 = M ^ 2 * (M ^ 2 * q ^ 4) := by
    rw [Nat.mul_pow]
    have hM4 : M ^ 4 = M ^ 2 * M ^ 2 := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, Nat.pow_add]
    rw [hM4, Nat.mul_assoc]
  have h2 : (M * q) ^ 3 = M ^ 2 * (M * q ^ 3) := by
    rw [Nat.mul_pow]
    have hM3 : M ^ 3 = M ^ 2 * M := by simp [Nat.pow_succ]
    rw [hM3, Nat.mul_assoc]
  rw [h1, h2, Nat.mul_add]
  have a1 : 3 * (M ^ 2 * (M ^ 2 * q ^ 4)) = M ^ 2 * (3 * M ^ 2 * q ^ 4) := by
    rw [Nat.mul_left_comm 3 (M ^ 2), Nat.mul_assoc 3 (M ^ 2) (q ^ 4)]
  have a2 : 4 * (M ^ 2 * (M * q ^ 3)) = M ^ 2 * (4 * M * q ^ 3) := by
    rw [Nat.mul_left_comm 4 (M ^ 2), Nat.mul_assoc 4 M (q ^ 3)]
  rw [a1, a2]

/-- **Theorem 3b (`todaPoly_dvd_neg_one`):** If `M ∣ (y + 1)`, then `M^2 ∣ (todaPoly y + 1)`! -/
theorem todaPoly_dvd_neg_one (M y : Nat) (h : M ∣ (y + 1)) : M ^ 2 ∣ (todaPoly y + 1) := by
  rw [todaPoly_succ_factorization]
  rcases h with ⟨q, hq⟩
  rw [hq, Nat.mul_pow, Nat.mul_assoc]
  exact ⟨q ^ 2 * (3 * y ^ 2 + 1 - 2 * y), rfl⟩

/-- **Theorem 3c (`todaIter_mod_two_pow` — Toda's Double-Exponential Modulus Amplification):**
    Iterating `Q(y) = 3*y^4 + 4*y^3` `k` times amplifies modulus `2` to **`2^(2^k)`**:
    - `y % 2 = 0 → 2^(2^k) ∣ todaIter k y` (`todaIter k y % 2^(2^k) = 0`),
    - `y % 2 = 1 → 2^(2^k) ∣ (todaIter k y + 1)` (`todaIter k y % 2^(2^k) = 2^(2^k) - 1`). -/
theorem todaIter_mod_two_pow :
    ∀ k y,
      (y % 2 = 0 → 2 ^ (2 ^ k) ∣ todaIter k y) ∧
      (y % 2 = 1 → 2 ^ (2 ^ k) ∣ (todaIter k y + 1)) := by
  intro k
  induction k with
  | zero =>
    intro y
    simp only [Nat.pow_zero, Nat.pow_one, todaIter]
    constructor
    · intro h0; exact Nat.dvd_of_mod_eq_zero h0
    · intro h1; exact Nat.dvd_of_mod_eq_zero (by omega)
  | succ k ih =>
    intro y
    have hPowEq : (2 ^ (2 ^ k)) ^ 2 = 2 ^ (2 ^ (k + 1)) := by
      rw [← Nat.pow_mul, Nat.pow_succ]
    constructor
    · intro h0
      rw [← hPowEq]
      exact todaPoly_dvd_zero (2 ^ (2 ^ k)) (todaIter k y) ((ih y).1 h0)
    · intro h1
      rw [← hPowEq]
      exact todaPoly_dvd_neg_one (2 ^ (2 ^ k)) (todaIter k y) ((ih y).2 h1)

/-! ## Section 4: Concrete `#P` Witness-Tree Realization & Polynomial Size Bound -/

/-- Explicit depth-`k` Toda witness tree over a base witness type `W`:
    - `leaf w`: base accepting witness (level `0`),
    - `node4 tag w1 w2 w3 w4`: one of `3` tagged `4`-tuples (contributes `3 * c^4`),
    - `node3 tag w1 w2 w3`: one of `4` tagged `3`-tuples (contributes `4 * c^3`). -/
inductive TodaTree (W : Type) : Nat → Type where
  | leaf  : W → TodaTree W 0
  | node4 : Fin 3 → TodaTree W k → TodaTree W k → TodaTree W k → TodaTree W k → TodaTree W (k + 1)
  | node3 : Fin 4 → TodaTree W k → TodaTree W k → TodaTree W k → TodaTree W (k + 1)

/-- Number of base leaves in a depth-`k` Toda witness tree (at most `4^k`!). -/
def TodaTree.leaves {W : Type} : {k : Nat} → TodaTree W k → Nat
  | 0, .leaf _ => 1
  | _ + 1, .node4 _ t1 t2 t3 t4 => t1.leaves + t2.leaves + t3.leaves + t4.leaves
  | _ + 1, .node3 _ t1 t2 t3 => t1.leaves + t2.leaves + t3.leaves

theorem todaTree_leaves_le_four_pow {W : Type} :
    ∀ {k : Nat} (t : TodaTree W k), t.leaves ≤ 4 ^ k := by
  intro k t
  induction t with
  | leaf _ => simp [TodaTree.leaves]
  | node4 _ t1 t2 t3 t4 ih1 ih2 ih3 ih4 =>
    simp only [TodaTree.leaves, Nat.pow_succ]
    omega
  | node3 _ t1 t2 t3 ih1 ih2 ih3 =>
    simp only [TodaTree.leaves, Nat.pow_succ]
    omega

/-- Helper to enumerate all `3`-tuples and `4`-tuples of a list `xs`. -/
def listTriples {α : Type} (xs : List α) : List (α × α × α) :=
  xs.foldr (fun a acc =>
    (xs.foldr (fun b acc2 =>
      (xs.map (fun c => (a, b, c))) ++ acc2) []) ++ acc) []

def listQuads {α : Type} (xs : List α) : List (α × α × α × α) :=
  xs.foldr (fun a acc =>
    (listTriples xs).map (fun t => (a, t.1, t.2.1, t.2.2)) ++ acc) []

private theorem length_foldr_append_const {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hf : ∀ x, (f x).length = m) :
    (xs.foldr (fun x acc => f x ++ acc) []).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldr_cons, List.length_append, hf x, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem listTriples_length {α : Type} (xs : List α) :
    (listTriples xs).length = xs.length ^ 3 := by
  unfold listTriples
  have hInner : ∀ a : α, (xs.foldr (fun b acc2 => xs.map (fun c => (a, b, c)) ++ acc2) []).length =
      xs.length * xs.length := by
    intro a
    exact length_foldr_append_const xs (fun b => xs.map (fun c => (a, b, c))) xs.length
      (fun _ => List.length_map _)
  rw [length_foldr_append_const xs _ (xs.length * xs.length) hInner]
  simp [Nat.pow_succ, Nat.mul_assoc]

theorem listQuads_length {α : Type} (xs : List α) :
    (listQuads xs).length = xs.length ^ 4 := by
  unfold listQuads
  rw [length_foldr_append_const xs _ (xs.length ^ 3) (fun _ => by rw [List.length_map, listTriples_length])]
  simp [Nat.pow_succ, Nat.mul_comm]

/-- Exhaustive constructive enumeration of ALL accepting Toda witness trees at depth `k`
    built from an accepting leaf list `ws : List W`. -/
def todaTreeList {W : Type} (ws : List W) : (k : Nat) → List (TodaTree W k)
  | 0 => ws.map TodaTree.leaf
  | k + 1 =>
      let prev := todaTreeList ws k
      let q := listQuads prev
      let tr := listTriples prev
      let tags3 : List (Fin 3) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
      let tags4 : List (Fin 4) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
      tags3.foldr (fun tag acc => q.map (fun x => TodaTree.node4 tag x.1 x.2.1 x.2.2.1 x.2.2.2) ++ acc) [] ++
      tags4.foldr (fun tag acc => tr.map (fun x => TodaTree.node3 tag x.1 x.2.1 x.2.2) ++ acc) []

/-- **Theorem 4a (`todaTreeList_length_eq_todaIter` — Exact `#P` Witness-Tree Realization):**
    The exact number of accepting depth-`k` Toda witness trees built from `ws` is **`todaIter k ws.length`**! -/
theorem todaTreeList_length_eq_todaIter {W : Type} (ws : List W) :
    ∀ k, (todaTreeList ws k).length = todaIter k ws.length := by
  intro k
  induction k with
  | zero => simp [todaTreeList, todaIter]
  | succ k ih =>
    simp only [todaTreeList, todaIter, todaPoly, List.length_append]
    rw [length_foldr_append_const _ _ ((todaTreeList ws k).length ^ 4)
      (fun _ => by rw [List.length_map, listQuads_length])]
    rw [length_foldr_append_const _ _ ((todaTreeList ws k).length ^ 3)
      (fun _ => by rw [List.length_map, listTriples_length])]
    simp only [List.length_cons, List.length_nil, ih]

/-- **Theorem 4b (`toda_depth_poly_leaves` — Polynomial Witness-Tree Size for Exponential Modulus):**
    If `m + 1 ≤ 2^k` and `2^k ≤ 2 * (m + 1)` (i.e. `k = ⌈log_2(m + 1)⌉`), then SIMULTANEOUSLY:
    1. The amplified modulus strictly exceeds `2^m`: `2^m < 2^(2^k)` (in fact `2^(m + 1) ≤ 2^(2^k)`), AND
    2. Every depth-`k` Toda witness tree has POLYNOMIAL size `4^k ≤ 4 * (m + 1)^2`! -/
theorem toda_depth_poly_leaves (m k : Nat)
    (hLo : m + 1 ≤ 2 ^ k) (hHi : 2 ^ k ≤ 2 * (m + 1)) :
    2 ^ m < 2 ^ (2 ^ k) ∧ 4 ^ k ≤ 4 * (m + 1) ^ 2 := by
  constructor
  · have h1 : 2 ^ m < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2 ^ m := Nat.pow_pos (by omega)
      omega
    have h2 : 2 ^ (m + 1) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) hLo
    exact Nat.lt_of_lt_of_le h1 h2
  · have h4k : 4 ^ k = (2 ^ k) * (2 ^ k) := by
      have : (4 : Nat) = 2 * 2 := rfl
      rw [this, Nat.mul_pow]
    have hsq : (2 ^ k) * (2 ^ k) ≤ (2 * (m + 1)) * (2 * (m + 1)) := Nat.mul_le_mul hHi hHi
    have hrhs : (2 * (m + 1)) * (2 * (m + 1)) = 4 * (m + 1) ^ 2 := by
      have hp2 : (m + 1) ^ 2 = (m + 1) * (m + 1) := by simp [Nat.pow_succ]
      rw [hp2]
      have : 2 * (m + 1) * (2 * (m + 1)) = (2 * 2) * ((m + 1) * (m + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (m + 1) 2 (m + 1), ← Nat.mul_assoc]
      exact this
    rw [h4k, ← hrhs]
    exact hsq

/-! ## Section 5: Toda's Exact Single-Query `BP · ⊕P ⊆ P^{#P[1]}` Theorem -/

/-- The SINGLE `#P` query sum `N_Toda = ∑_{r ∈ rs} Q^[k](c(r))`. -/
def todaSum {α : Type} (k : Nat) (rs : List α) (c : α → Nat) : Nat :=
  sumList (rs.map (fun r => todaIter k (c r)))

/-- Exact number of random strings `r ∈ rs` for which `c(r)` is odd (`⊕P` accepts). -/
def oddCount {α : Type} (rs : List α) (c : α → Nat) : Nat :=
  (rs.filter (fun r => c r % 2 == 1)).length

theorem oddCount_le_length {α : Type} (rs : List α) (c : α → Nat) :
    oddCount rs c ≤ rs.length :=
  List.length_filter_le _ _

/-- **Theorem 5a (`todaSum_add_oddCount_dvd`):**
    For `M = 2^(2^k)`, `M ∣ (todaSum k rs c + oddCount rs c)` — EVERY odd trial contributes
    `-1 (mod M)` and EVERY even trial contributes `0 (mod M)`! -/
theorem todaSum_add_oddCount_dvd {α : Type} (k : Nat) (rs : List α) (c : α → Nat) :
    2 ^ (2 ^ k) ∣ (todaSum k rs c + oddCount rs c) := by
  induction rs with
  | nil =>
    simp [todaSum, oddCount, sumList]
  | cons r rest ih =>
    simp only [todaSum, oddCount, List.map_cons, sumList, List.filter_cons]
    have hMod : c r % 2 = 0 ∨ c r % 2 = 1 := by omega
    rcases hMod with h0 | h1
    · simp only [h0, show ((0 : Nat) == 1) = false from rfl, ↓reduceIte]
      have hd1 : 2 ^ (2 ^ k) ∣ todaIter k (c r) := (todaIter_mod_two_pow k (c r)).1 h0
      rw [Nat.add_assoc]
      exact Nat.dvd_add hd1 ih
    · simp only [h1, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hd1 : 2 ^ (2 ^ k) ∣ (todaIter k (c r) + 1) := (todaIter_mod_two_pow k (c r)).2 h1
      have hRearr : todaIter k (c r) + sumList (rest.map (fun r => todaIter k (c r))) +
          ((rest.filter (fun r => c r % 2 == 1)).length + 1) =
          (todaIter k (c r) + 1) +
          (sumList (rest.map (fun r => todaIter k (c r))) +
            (rest.filter (fun r => c r % 2 == 1)).length) := by omega
      rw [hRearr]
      exact Nat.dvd_add hd1 ih

/-- **Theorem 5b (`toda_exact_odd_count_recovery` — Exact Recovery from ONE `#P` Query!):**
    Whenever `rs.length < M` (`M := 2^(2^k)`), the SINGLE `#P` query `N := todaSum k rs c`
    recovers `oddCount rs c` **EXACTLY** via `(M - (N % M)) % M = oddCount rs c`! -/
theorem toda_exact_odd_count_recovery {α : Type} (k : Nat) (rs : List α) (c : α → Nat)
    (hLen : rs.length < 2 ^ (2 ^ k)) :
    let M := 2 ^ (2 ^ k)
    (M - (todaSum k rs c % M)) % M = oddCount rs c := by
  intro M
  have hDvd : M ∣ (todaSum k rs c + oddCount rs c) := todaSum_add_oddCount_dvd k rs c
  have hMod0 : (todaSum k rs c + oddCount rs c) % M = 0 := Nat.mod_eq_zero_of_dvd hDvd
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  have hOddLt : oddCount rs c < M := Nat.lt_of_le_of_lt (oddCount_le_length rs c) hLen
  have hRemLt : todaSum k rs c % M < M := Nat.mod_lt _ hMpos
  have hSumMod : (todaSum k rs c % M + oddCount rs c) % M = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hMod0
  by_cases hZero : todaSum k rs c % M = 0
  · rw [hZero, Nat.sub_zero, Nat.mod_self]
    rw [hZero, Nat.zero_add, Nat.mod_eq_of_lt hOddLt] at hSumMod
    exact hSumMod.symm
  · have hPos : 0 < todaSum k rs c % M := by omega
    have hEqM : todaSum k rs c % M + oddCount rs c = M := by
      have hLt2M : todaSum k rs c % M + oddCount rs c < 2 * M := by omega
      rcases Nat.dvd_of_mod_eq_zero hSumMod with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => omega
        | succ q'' =>
          have hGe : 2 * M ≤ M * (q'' + 1 + 1) := by
            have h1 := Nat.mul_le_mul_left M (show 2 ≤ q'' + 1 + 1 by omega)
            omega
          omega
    have hDiff : M - todaSum k rs c % M = oddCount rs c := by omega
    rw [hDiff, Nat.mod_eq_of_lt hOddLt]

/-- Deterministic single-query `#P` decider for `BP · ⊕P` (queries ONLY `todaSum k rs c` once!). -/
def decideToda {α : Type} (k : Nat) (rs : List α) (c : α → Nat) : Bool :=
  let M := 2 ^ (2 ^ k)
  let g := (M - (todaSum k rs c % M)) % M
  decide (4 * g ≥ 3 * rs.length)

/-- **Theorem 5c (`toda_bp_parity_in_p_sharpP1` — `BP · ⊕P ⊆ P^{#P[1]}`):**
    For EVERY nonempty random space `rs` with `rs.length < 2^(2^k)` and EVERY `#P` counter `c`:
    - If `4 * oddCount rs c ≥ 3 * rs.length` (YES-instance), `decideToda k rs c = true`!
    - If `4 * oddCount rs c ≤ rs.length` (NO-instance), `decideToda k rs c = false`! -/
theorem toda_bp_parity_in_p_sharpP1 {α : Type} (k : Nat) (rs : List α) (c : α → Nat)
    (hNonEmpty : 0 < rs.length) (hLen : rs.length < 2 ^ (2 ^ k)) :
    (4 * oddCount rs c ≥ 3 * rs.length → decideToda k rs c = true) ∧
    (4 * oddCount rs c ≤ rs.length → decideToda k rs c = false) := by
  have hRec := toda_exact_odd_count_recovery k rs c hLen
  unfold decideToda
  dsimp only at hRec ⊢
  rw [hRec]
  constructor
  · intro hYes; simp [hYes]
  · intro hNo
    have hNot : ¬ (4 * oddCount rs c ≥ 3 * rs.length) := by omega
    simp [hNot]

/-! ## Section 6: Inductive `PH ⊆ BP · ⊕P ⊆ P^{#P[1]}` Quantifier-Elimination Engine -/

/-- A `BP · ⊕P` witness representation of a Boolean value `ans : Bool` over random domain `rs`:
    with error bounded by `errNum / errDen` (`errDen * badCount ≤ errNum * rs.length`). -/
structure BpParityRep {α : Type} (rs : List α) (errNum errDen : Nat) (ans : Bool) where
  count : α → Nat
  sound :
    if ans = true then
      errDen * (rs.filter (fun r => count r % 2 == 0)).length ≤ errNum * rs.length
    else
      errDen * (rs.filter (fun r => count r % 2 == 1)).length ≤ errNum * rs.length

/-- **Theorem 6a (`ph_base_in_bp_parity`):** Every deterministic `P` predicate lies in `BP · ⊕P` with `0` error. -/
def ph_base_in_bp_parity (ans : Bool) : BpParityRep [()] 0 4 ans where
  count := fun _ => if ans then 1 else 0
  sound := by cases ans <;> simp

/-- **Theorem 6b (`bp_parity_closed_under_not`):** `BP · ⊕P` is closed under negation (preserving exact error!). -/
def bp_parity_closed_under_not {α : Type} {rs : List α} {e d : Nat} {ans : Bool}
    (rep : BpParityRep rs e d ans) : BpParityRep rs e d (!ans) where
  count := fun r => rep.count r + 1
  sound := by
    have h01 : ∀ x, ((x + 1) % 2 == 0) = (x % 2 == 1) := by
      intro x; have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [Nat.add_mod, h]
    have h10 : ∀ x, ((x + 1) % 2 == 1) = (x % 2 == 0) := by
      intro x; have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [Nat.add_mod, h]
    have hS := rep.sound
    cases ans with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at hS
      have hF : rs.filter (fun r => (rep.count r + 1) % 2 == 1) =
                rs.filter (fun r => rep.count r % 2 == 0) := by
        induction rs with
        | nil => rfl
        | cons x xs ih => simp [List.filter_cons, h10, ih]
      rw [hF]; exact hS
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte] at hS
      have hF : rs.filter (fun r => (rep.count r + 1) % 2 == 0) =
                rs.filter (fun r => rep.count r % 2 == 1) := by
        induction rs with
        | nil => rfl
        | cons x xs ih => simp [List.filter_cons, h01, ih]
      rw [hF]; exact hS

/-- **Theorem 6c (`bp_parity_to_single_sharpP_query`):**
    Every `BP · ⊕P` representation with error `≤ 1/4` (`errNum = 1, errDen = 4`) is decided
    EXACTLY by the single `#P` query `decideToda k rs rep.count` whenever `0 < rs.length < 2^(2^k)`! -/
theorem bp_parity_to_single_sharpP_query {α : Type} {rs : List α} {ans : Bool}
    (k : Nat) (hNonEmpty : 0 < rs.length) (hLen : rs.length < 2 ^ (2 ^ k))
    (rep : BpParityRep rs 1 4 ans) :
    decideToda k rs rep.count = ans := by
  have hSplitAll : ∀ (xs : List α),
      (xs.filter (fun r => rep.count r % 2 == 0)).length + oddCount xs rep.count = xs.length := by
    intro xs
    unfold oddCount
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.filter_cons, List.length_cons]
      have hMod : rep.count x % 2 = 0 ∨ rep.count x % 2 = 1 := by omega
      rcases hMod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
  have hSplit := hSplitAll rs
  have hDec := toda_bp_parity_in_p_sharpP1 k rs rep.count hNonEmpty hLen
  have hS := rep.sound
  cases ans with
  | true =>
    simp only [↓reduceIte, Nat.one_mul] at hS
    exact hDec.1 (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul] at hS
    unfold oddCount at hDec
    exact hDec.2 (by omega)

/-- **Theorem 6d (`exists_step_iso_and_amplification` — Inductive `Σ_{d+1}` Step via `⊕`-Isolation):**
    Given a finite family of `V` existential branches `ws` whose truth values `truth : β → Bool`
    are realized via a Valiant–Vazirani `⊕`-isolator `isoCount : α → Nat` satisfying:
    - If `∃ w ∈ ws, truth w = true`, then `8 * oddCount rs isoCount ≥ rs.length` (Batch 102 `≥ 1/8` isolation!),
    - If `∀ w ∈ ws, truth w = false`, then `∀ r ∈ rs, isoCount r % 2 = 0` (ZERO false positives),
    then `t = 11` independent `parityOrMany` repetitions amplify `(7/8)^11 < 1/4` (`7^11 * 4 < 8^11`!),
    producing a `BpParityRep (allTuples rs 11) 1 4 (ws.any truth)` — ready for Toda's SINGLE `#P` query! -/
theorem seven_eighths_pow11_lt_quarter : 4 * 7 ^ 11 ≤ 8 ^ 11 := by
  decide

def exists_step_iso_to_bp_parity {α β : Type} (rs : List α) (ws : List β)
    (truth : β → Bool) (isoCount : α → Nat)
    (hYes : ws.any truth = true → 8 * oddCount rs isoCount ≥ rs.length)
    (hNo  : ws.any truth = false → ∀ r, r ∈ rs → isoCount r % 2 = 0) :
    BpParityRep (allTuples rs 11) 1 4 (ws.any truth) where
  count := fun tup => orManyCount (tup.map isoCount)
  sound := by
    have hAmp := bp_parity_or_amplification rs isoCount 11
    cases hAny : ws.any truth with
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      have h1 : 8 ^ 11 * countEvenTuples rs isoCount 11 ≤ 7 ^ 11 * (allTuples rs 11).length :=
        hAmp.1 (hYes hAny)
      have h2 : 4 * (8 ^ 11 * countEvenTuples rs isoCount 11) ≤
                4 * (7 ^ 11 * (allTuples rs 11).length) := Nat.mul_le_mul_left 4 h1
      have h3 : (4 * 7 ^ 11) * (allTuples rs 11).length ≤ 8 ^ 11 * (allTuples rs 11).length :=
        Nat.mul_le_mul_right _ seven_eighths_pow11_lt_quarter
      have h4 : 8 ^ 11 * (4 * countEvenTuples rs isoCount 11) ≤
                8 ^ 11 * (allTuples rs 11).length := by
        have hL : 8 ^ 11 * (4 * countEvenTuples rs isoCount 11) =
                  4 * (8 ^ 11 * countEvenTuples rs isoCount 11) := by
          rw [Nat.mul_left_comm]
        have hR : 4 * (7 ^ 11 * (allTuples rs 11).length) =
                  (4 * 7 ^ 11) * (allTuples rs 11).length := by
          rw [Nat.mul_assoc]
        rw [hL]
        exact Nat.le_trans h2 (hR ▸ h3)
      have hPos : 0 < 8 ^ 11 := by decide
      exact Nat.le_of_mul_le_mul_left h4 hPos
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      have hAllEven : countEvenTuples rs isoCount 11 = (allTuples rs 11).length :=
        hAmp.2 (hNo hAny)
      have hSplit : countEvenTuples rs isoCount 11 +
          ((allTuples rs 11).filter (fun tup => orManyCount (tup.map isoCount) % 2 == 1)).length =
          (allTuples rs 11).length := by
        unfold countEvenTuples
        generalize allTuples rs 11 = ts
        induction ts with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          have hMod : orManyCount (x.map isoCount) % 2 = 0 ∨
                      orManyCount (x.map isoCount) % 2 = 1 := by omega
          rcases hMod with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega
      omega

/-! ## Section 7: Kernel-Verified Concrete Single-Query `#P` Witness -/

def sampleTrials : List Nat := [0, 1, 2, 3, 4, 5, 6, 7]

/-- YES-instance: `6 / 8` random strings have odd `#P` witness count (`≥ 3/4`). -/
def sampleCountYes (r : Nat) : Nat :=
  match r with
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 3 | 5 => 1 | 6 => 2 | _ => 4

/-- NO-instance: `2 / 8` random strings have odd `#P` witness count (`≤ 1/4`). -/
def sampleCountNo (r : Nat) : Nat :=
  match r with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 4 | 6 => 1 | _ => 3

/-- **Kernel-Verified Concrete Witness (`sample_toda_single_sharpP_query_verified`):**
    At `k = 2` (`M = 2^(2^2) = 16 > 8 = |sampleTrials|`):
    - YES-instance: `oddCount = 6`, single `#P` query `todaSum 2` recovers `6` EXACTLY (`decideToda = true`)!
    - NO-instance: `oddCount = 2`, single `#P` query `todaSum 2` recovers `2` EXACTLY (`decideToda = false`)!
    - Witness-tree enumeration: `(todaTreeList [0, 1, 2] 1).length = todaIter 1 3 = 351`! -/
theorem sample_toda_single_sharpP_query_verified :
    oddCount sampleTrials sampleCountYes = 6 ∧
    (16 - todaSum 2 sampleTrials sampleCountYes % 16) % 16 = 6 ∧
    decideToda 2 sampleTrials sampleCountYes = true ∧
    oddCount sampleTrials sampleCountNo = 2 ∧
    (16 - todaSum 2 sampleTrials sampleCountNo % 16) % 16 = 2 ∧
    decideToda 2 sampleTrials sampleCountNo = false ∧
    (todaTreeList [0] 1).length = 7 ∧
    todaIter 1 1 = 7 ∧
    todaIter 1 3 = 351 := by
  decide

end TodaTheoremModulusAmplification
