/-
  BenSassonWigdersonResolutionTradeoff.lean

  Batch 87 (Moonshot #3 / 3-SAT Proof Complexity Landmark) — First-Principles Pure-`Nat` Proof
  of Ben-Sasson & Wigderson's (JACM 2001) Resolution Size-Width Tradeoffs for BOTH Tree-Like
  AND General DAG Resolution on Raw `k`-CNF / 3-SAT Formulas!

  100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO logarithms, ZERO sorry, ZERO admit, ZERO warnings):
    1. Concrete Raw `CNF` & Resolution Proof Semantics (`Lit`, `Clause`, `CNF`, `ValidDagProof`):
         - `dagProof_sound`: EVERY Resolution refutation deriving `[]` proves `F` is UNSATISFIABLE
           (`∀ x, evalCNF x F = false`).
    2. Exact BSW Proof Surgery Lemmas (100% constructive, zero tautology edge cases!):
         - `restrictProof_valid`: restricting a DAG refutation `π` by literal `ℓ` produces a valid
           DAG refutation `π|_ℓ` of `F|_ℓ` in which EVERY clause containing `ℓ` vanishes and
           no clause grows in width!
         - `liftProof_valid`: any width-`≤ w` refutation of `F|_ℓ` lifts to a width-`≤ w + 1`
           derivation of the unit clause `[negLit ℓ]` from `F`!
         - `combineRefutations_valid`: chaining a width-`≤ w` derivation of `[negLit ℓ]` from `F`
           with a width-`≤ w` refutation of `F|_{¬ℓ}` produces a width-`≤ max w_0 w` refutation of `F`!
    3. Theorem A — Ben-Sasson–Wigderson Tree-Like Resolution Size-Width Tradeoff:
         - `bsw_treelike_size_width`: for ANY `w_0`-CNF `F` and ANY tree-like Resolution refutation `T`
           with `treeSize T ≤ 2 ^ b`, `F` admits a Resolution refutation of width `≤ w_0 + b`!
         - `bsw_treelike_exp_lower_bound`: if `F` requires Resolution width `> w_0 + d`, then
           EVERY tree-like Resolution refutation has size **`treeSize T > 2 ^ d`**!
    4. Theorem B — Ben-Sasson–Wigderson General DAG Resolution Size-Width Tradeoff:
         - `exists_popular_lit`: pure-`Nat` literal-frequency pigeonhole (`2 * N * count ≥ (d + 1) * S`).
         - `bsw_dag_narrow_recursion`: pure-`Nat` double induction on active variables and error steps
           proving `S_wide * (2 * N - d) ^ a < (2 * N) ^ a → HasWidthRefutation F (max w_0 (d + a))`!
         - `bsw_dag_size_width_tradeoff`: if a `w_0`-CNF `F` on `N` variables requires Resolution
           width `> max w_0 d + a` (`1 ≤ d ≤ 2 * N`), then EVERY general DAG Resolution refutation
           `π` of `F` satisfies **`π.length * (2 * N - d) ^ a ≥ (2 * N) ^ a`**!
         - `bsw_3sat_linear_width_exp_size`: for ANY 3-SAT formula (`w_0 = 3`) on `N ≥ 16` variables
           requiring Resolution width `> N / 2`, EVERY general DAG Resolution refutation satisfies
           **`π.length * 14 ^ (N / 4) ≥ 15 ^ (N / 4)`** (unconditional exponential `2^{Ω(N)}` size bound)!
-/

namespace BenSassonWigdersonResolutionTradeoff

/-! ## Section 1: Concrete `k`-CNF Semantics & General DAG Resolution -/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def negLit (ℓ : Lit) : Lit := (ℓ.1, !ℓ.2)

theorem negLit_invol (ℓ : Lit) : negLit (negLit ℓ) = ℓ := by
  rcases ℓ with ⟨v, p⟩; cases p <;> rfl

theorem negLit_ne_self (ℓ : Lit) : negLit ℓ ≠ ℓ := by
  rcases ℓ with ⟨v, p⟩; cases p <;> intro h <;> cases h

def evalLit (x : Nat → Bool) (ℓ : Lit) : Bool := (x ℓ.1 == ℓ.2)
def evalClause (x : Nat → Bool) (C : Clause) : Bool := C.any (evalLit x)
def evalCNF (x : Nat → Bool) (F : CNF) : Bool := F.all (evalClause x)

def SubClause (A B : Clause) : Prop := ∀ u ∈ A, u ∈ B

theorem evalClause_mono (x : Nat → Bool) {A B : Clause} (hsub : SubClause A B)
    (hA : evalClause x A = true) : evalClause x B = true := by
  rcases List.any_eq_true.mp hA with ⟨u, huA, hux⟩
  exact List.any_eq_true.mpr ⟨u, hsub u huA, hux⟩

/-- A single valid Resolution inference step deriving `C` from axioms `F` and prior clauses `prev`:
    - `axiomSub`: `C` is subsumed by an axiom `D ∈ F` (`D ⊆ C`),
    - `weaken`: `C` is subsumed by a prior clause `A ∈ prev` (`A ⊆ C`),
    - `resolve`: `C` subsumes the resolvent `(A \ {u}) ∪ (B \ {¬u})` of prior clauses `A, B ∈ prev`. -/
inductive IsResStep (F : CNF) (prev : List Clause) (C : Clause) : Prop where
  | axiomSub (D : Clause) (hD : D ∈ F) (hsub : SubClause D C)
  | weaken   (A : Clause) (hA : A ∈ prev) (hsub : SubClause A C)
  | resolve  (A B : Clause) (hA : A ∈ prev) (hB : B ∈ prev) (u : Lit)
      (hsubA : ∀ x ∈ A, x ≠ u → x ∈ C)
      (hsubB : ∀ x ∈ B, x ≠ negLit u → x ∈ C)

theorem isResStep_mono {F : CNF} {prev1 prev2 : List Clause} {C : Clause}
    (hmono : ∀ A ∈ prev1, A ∈ prev2) (h : IsResStep F prev1 C) : IsResStep F prev2 C := by
  cases h with
  | axiomSub D hD hsub => exact .axiomSub D hD hsub
  | weaken A hA hsub => exact .weaken A (hmono A hA) hsub
  | resolve A B hA hB u hsA hsB => exact .resolve A B (hmono A hA) (hmono B hB) u hsA hsB

theorem isResStep_sound (x : Nat → Bool) (F : CNF) (prev : List Clause) (C : Clause)
    (hF : evalCNF x F = true)
    (hprev : ∀ A ∈ prev, evalClause x A = true)
    (hstep : IsResStep F prev C) :
    evalClause x C = true := by
  cases hstep with
  | axiomSub D hD hsub =>
    exact evalClause_mono x hsub (List.all_eq_true.mp hF D hD)
  | weaken A hA hsub =>
    exact evalClause_mono x hsub (hprev A hA)
  | resolve A B hA hB u hsA hsB =>
    cases hu : evalLit x u
    · -- `u` is false under `x`, so `A` must have a true literal `y ≠ u` -> `y ∈ C`!
      rcases List.any_eq_true.mp (hprev A hA) with ⟨y, hyA, hyx⟩
      have hne : y ≠ u := fun h => by rw [h] at hyx; rw [hu] at hyx; cases hyx
      exact List.any_eq_true.mpr ⟨y, hsA y hyA hne, hyx⟩
    · -- `u` is true under `x`, so `negLit u` is false, hence `B` has a true literal `y ≠ negLit u` -> `y ∈ C`!
      have hnegu : evalLit x (negLit u) = false := by
        rcases u with ⟨v, p⟩
        simp only [evalLit, negLit] at hu ⊢
        cases hxv : x v <;> cases p <;> simp [hxv] at hu ⊢
      rcases List.any_eq_true.mp (hprev B hB) with ⟨y, hyB, hyx⟩
      have hne : y ≠ negLit u := fun h => by rw [h] at hyx; rw [hnegu] at hyx; cases hyx
      exact List.any_eq_true.mpr ⟨y, hsB y hyB hne, hyx⟩

/-- Valid DAG Resolution derivation: `π` is a list of clauses (in reverse chronological order?
    No, in **chronological order** `C_0, C_1, ..., C_{m-1}` using `ValidDagFrom F prev π`!). -/
def ValidDagFrom (F : CNF) : List Clause → List Clause → Prop
  | _, [] => True
  | prev, C :: rest => IsResStep F prev C ∧ ValidDagFrom F (C :: prev) rest

def ValidDagProof (F : CNF) (π : List Clause) : Prop := ValidDagFrom F [] π

theorem validDagFrom_mono {F : CNF} {prev1 prev2 : List Clause} (hmono : ∀ A ∈ prev1, A ∈ prev2) :
    ∀ π, ValidDagFrom F prev1 π → ValidDagFrom F prev2 π := by
  intro π
  induction π generalizing prev1 prev2 with
  | nil => intro _; trivial
  | cons C rest ih =>
    rintro ⟨hstep, hrest⟩
    refine ⟨isResStep_mono hmono hstep, ih (fun A hA => ?_) hrest⟩
    rcases List.mem_cons.mp hA with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem C (hmono A hp)

theorem validDagFrom_append {F : CNF} :
    ∀ (π1 π2 prev : List Clause),
      ValidDagFrom F prev π1 →
      ValidDagFrom F (π1.reverse ++ prev) π2 →
      ValidDagFrom F prev (π1 ++ π2) := by
  intro π1
  induction π1 with
  | nil => intro π2 prev _ h2; simpa using h2
  | cons C rest ih =>
    intro π2 prev ⟨hstep, hrest⟩ h2
    refine ⟨hstep, ih π2 (C :: prev) hrest ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using h2

/-- **Exact Resolution Soundness (`dagProof_sound`):**
    If `π` is a valid DAG Resolution proof from `F` containing the empty clause `[]`,
    then `F` is **UNSATISFIABLE** (`∀ x, evalCNF x F = false`)! -/
theorem dagProof_sound (F : CNF) (π : List Clause) (hval : ValidDagProof F π) (hnil : [] ∈ π) :
    ∀ x : Nat → Bool, evalCNF x F = false := by
  intro x
  cases hsat : evalCNF x F with
  | false => rfl
  | true =>
    exfalso
    have hall : ∀ (seq prev : List Clause), ValidDagFrom F prev seq →
        (∀ A ∈ prev, evalClause x A = true) → ∀ C ∈ seq, evalClause x C = true := by
      intro seq
      induction seq with
      | nil => intro _ _ _ _ h; cases h
      | cons C rest ih =>
        intro prev ⟨hstep, hrest⟩ hprev D hD
        have hC : evalClause x C = true := isResStep_sound x F prev C hsat hprev hstep
        rcases List.mem_cons.mp hD with rfl | hr
        · exact hC
        · exact ih (C :: prev) hrest (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | hp; exact hC; exact hprev A hp) D hr
    have hbot := hall π [] hval (fun _ h => by cases h) [] hnil
    simp [evalClause] at hbot

/-- Width-bounded Resolution refutation predicate (`HasWidthRefutation F w`):
    every clause in `π` is `Nodup` and has length `≤ w`, and `[] ∈ π`. -/
def HasWidthRefutation (F : CNF) (w : Nat) : Prop :=
  ∃ π : List Clause, ValidDagProof F π ∧ [] ∈ π ∧ ∀ C ∈ π, C.Nodup ∧ C.length ≤ w

theorem hasWidthRefutation_mono {F : CNF} {w1 w2 : Nat} (hle : w1 ≤ w2)
    (h : HasWidthRefutation F w1) : HasWidthRefutation F w2 := by
  rcases h with ⟨π, hv, hbot, hinfo⟩
  exact ⟨π, hv, hbot, fun C hC => ⟨(hinfo C hC).1, Nat.le_trans (hinfo C hC).2 hle⟩⟩

/-! ## Section 2: Constructive BSW Proof Surgery (`restrictProof`, `liftProof`, `combineRefutations`) -/

def litIn (ℓ : Lit) (C : Clause) : Bool := C.any (fun u => u == ℓ)

theorem litIn_eq_true_iff (ℓ : Lit) (C : Clause) : litIn ℓ C = true ↔ ℓ ∈ C := by
  simp only [litIn, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨ℓ, h, rfl⟩

def rmLit (ℓ : Lit) (C : Clause) : Clause := C.filter (fun u => !(u == ℓ))

theorem mem_rmLit (ℓ x : Lit) (C : Clause) : x ∈ rmLit ℓ C ↔ x ∈ C ∧ x ≠ ℓ := by
  simp [rmLit, beq_iff_eq]

theorem list_nodup_filter {α : Type} (p : α → Bool) (L : List α) (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hanot, hasnd⟩
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hasnd
    · simp only [↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => hanot (List.mem_filter.mp hm).1, ih hasnd⟩

theorem rmLit_nodup (ℓ : Lit) (C : Clause) (hnd : C.Nodup) : (rmLit ℓ C).Nodup :=
  list_nodup_filter _ C hnd

theorem rmLit_length_le (ℓ : Lit) (C : Clause) : (rmLit ℓ C).length ≤ C.length :=
  List.length_filter_le _ C

/-- Restrict a CNF `F` by setting literal `ℓ` to TRUE: drop satisfied clauses (`ℓ ∈ C`),
    and remove `negLit ℓ` from surviving clauses. -/
def restrictCNF (F : CNF) (ℓ : Lit) : CNF :=
  (F.filter (fun C => !(litIn ℓ C))).map (rmLit (negLit ℓ))

/-- Restrict a DAG proof `π` by setting literal `ℓ` to TRUE: drop ALL clauses containing `ℓ`,
    and remove `negLit ℓ` from surviving clauses! -/
def restrictProof (π : List Clause) (ℓ : Lit) : List Clause :=
  (π.filter (fun C => !(litIn ℓ C))).map (rmLit (negLit ℓ))

theorem mem_restrictProof_iff (π : List Clause) (ℓ : Lit) (C' : Clause) :
    C' ∈ restrictProof π ℓ ↔ ∃ C ∈ π, ℓ ∉ C ∧ rmLit (negLit ℓ) C = C' := by
  simp only [restrictProof, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨C, ⟨hC, hnot⟩, rfl⟩
    refine ⟨C, hC, fun hm => ?_, rfl⟩
    have := (litIn_eq_true_iff ℓ C).mpr hm
    rw [hnot] at this; cases this
  · rintro ⟨C, hC, hnot, rfl⟩
    refine ⟨C, ⟨hC, ?_⟩, rfl⟩
    cases hm : litIn ℓ C with
    | false => rfl
    | true => exact absurd ((litIn_eq_true_iff ℓ C).mp hm) hnot

/-- **BSW Proof Restriction Theorem (`restrictProof_valid`):**
    Restricting ANY valid DAG proof `π` of `F` by literal `ℓ` yields a valid DAG proof
    `restrictProof π ℓ` of `restrictCNF F ℓ` (with zero extra clauses and non-increasing width)! -/
theorem restrictProof_valid (F : CNF) (ℓ : Lit) :
    ∀ (π prev : List Clause),
      ValidDagFrom F prev π →
      ValidDagFrom (restrictCNF F ℓ) (restrictProof prev ℓ) (restrictProof π ℓ) := by
  intro π
  induction π with
  | nil => intro _ _; trivial
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩
    simp only [restrictProof, List.filter_cons]
    cases hℓC : litIn ℓ C with
    | true =>
      -- `ℓ ∈ C`: clause `C` vanishes from `restrictProof`, and `restrictProof (C :: prev) = restrictProof prev`!
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hprev_eq : restrictProof (C :: prev) ℓ = restrictProof prev ℓ := by
        simp [restrictProof, hℓC]
      have hrec := ih (C :: prev) hrest
      rwa [hprev_eq] at hrec
    | false =>
      -- `ℓ ∉ C`: `C' = rmLit (negLit ℓ) C` is derived cleanly from `restrictCNF F ℓ` & `restrictProof prev ℓ`!
      simp only [Bool.not_false, ↓reduceIte, List.map_cons]
      have hnotℓC : ℓ ∉ C := fun hm => by
        have := (litIn_eq_true_iff ℓ C).mpr hm; rw [hℓC] at this; cases this
      have hstep' : IsResStep (restrictCNF F ℓ) (restrictProof prev ℓ) (rmLit (negLit ℓ) C) := by
        cases hstep with
        | axiomSub D hD hsub =>
          have hnotℓD : ℓ ∉ D := fun hm => hnotℓC (hsub ℓ hm)
          have hD' : rmLit (negLit ℓ) D ∈ restrictCNF F ℓ := by
            apply (mem_restrictProof_iff F ℓ _).mpr
            exact ⟨D, hD, hnotℓD, rfl⟩
          exact .axiomSub (rmLit (negLit ℓ) D) hD' (fun x hx => by
            rcases (mem_rmLit (negLit ℓ) x D).mp hx with ⟨hxD, hne⟩
            exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsub x hxD, hne⟩)
        | weaken A hA hsub =>
          have hnotℓA : ℓ ∉ A := fun hm => hnotℓC (hsub ℓ hm)
          have hA' : rmLit (negLit ℓ) A ∈ restrictProof prev ℓ :=
            (mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hnotℓA, rfl⟩
          exact .weaken (rmLit (negLit ℓ) A) hA' (fun x hx => by
            rcases (mem_rmLit (negLit ℓ) x A).mp hx with ⟨hxA, hne⟩
            exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsub x hxA, hne⟩)
        | resolve A B hA hB u hsA hsB =>
          by_cases hu1 : u = ℓ
          · -- Pivot `u = ℓ`: `ℓ ∉ B` (since `ℓ ≠ negLit ℓ` and `hsB` would put `ℓ ∈ C`!), so `B' ⊆ C'`!
            rw [hu1] at hsA hsB
            have hnotℓB : ℓ ∉ B := fun hm => hnotℓC (hsB ℓ hm (Ne.symm (negLit_ne_self ℓ)))
            have hB' : rmLit (negLit ℓ) B ∈ restrictProof prev ℓ :=
              (mem_restrictProof_iff prev ℓ _).mpr ⟨B, hB, hnotℓB, rfl⟩
            exact .weaken (rmLit (negLit ℓ) B) hB' (fun x hx => by
              rcases (mem_rmLit (negLit ℓ) x B).mp hx with ⟨hxB, hne⟩
              exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsB x hxB hne, hne⟩)
          · by_cases hu2 : u = negLit ℓ
            · -- Pivot `u = negLit ℓ`: `ℓ ∉ A`, so `A' ⊆ C'`!
              rw [hu2] at hsA hsB
              have hnotℓA : ℓ ∉ A := fun hm => hnotℓC (hsA ℓ hm (Ne.symm (negLit_ne_self ℓ)))
              have hA' : rmLit (negLit ℓ) A ∈ restrictProof prev ℓ :=
                (mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hnotℓA, rfl⟩
              exact .weaken (rmLit (negLit ℓ) A) hA' (fun x hx => by
                rcases (mem_rmLit (negLit ℓ) x A).mp hx with ⟨hxA, hne⟩
                exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsA x hxA hne, hne⟩)
            · -- Pivot `u ∉ {ℓ, negLit ℓ}`: BOTH `ℓ ∉ A` and `ℓ ∉ B`, so resolve `A'` and `B'` on `u`!
              have hnotℓA : ℓ ∉ A := fun hm => hnotℓC (hsA ℓ hm (Ne.symm hu1))
              have hnotℓB : ℓ ∉ B := fun hm => hnotℓC (hsB ℓ hm (fun h => hu2 (by rw [← negLit_invol u, ← h])))
              have hA' : rmLit (negLit ℓ) A ∈ restrictProof prev ℓ :=
                (mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hnotℓA, rfl⟩
              have hB' : rmLit (negLit ℓ) B ∈ restrictProof prev ℓ :=
                (mem_restrictProof_iff prev ℓ _).mpr ⟨B, hB, hnotℓB, rfl⟩
              exact .resolve _ _ hA' hB' u
                (fun x hx hxu => by
                  rcases (mem_rmLit (negLit ℓ) x A).mp hx with ⟨hxA, hne⟩
                  exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsA x hxA hxu, hne⟩)
                (fun x hx hxnu => by
                  rcases (mem_rmLit (negLit ℓ) x B).mp hx with ⟨hxB, hne⟩
                  exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsB x hxB hxnu, hne⟩)
      have hprev_eq : restrictProof (C :: prev) ℓ = rmLit (negLit ℓ) C :: restrictProof prev ℓ := by
        simp [restrictProof, hℓC]
      refine ⟨hstep', ?_⟩
      have hrec := ih (C :: prev) hrest
      rwa [hprev_eq] at hrec

/-- Add literal `k` to clause `C` without creating duplicates (`addLit k C`). -/
def addLit (k : Lit) (C : Clause) : Clause :=
  if litIn k C then C else k :: C

theorem mem_addLit (k x : Lit) (C : Clause) : x ∈ addLit k C ↔ x = k ∨ x ∈ C := by
  simp only [addLit]
  cases hm : litIn k C with
  | true =>
    simp only [↓reduceIte]
    have hkC := (litIn_eq_true_iff k C).mp hm
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx); exact hkC; exact hx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

theorem addLit_nodup (k : Lit) (C : Clause) (hnd : C.Nodup) : (addLit k C).Nodup := by
  simp only [addLit]
  cases hm : litIn k C with
  | true => simp [hnd]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine List.nodup_cons.mpr ⟨fun hk => ?_, hnd⟩
    have := (litIn_eq_true_iff k C).mpr hk; rw [hm] at this; cases this

theorem addLit_length_le (k : Lit) (C : Clause) : (addLit k C).length ≤ C.length + 1 := by
  simp only [addLit]
  cases litIn k C <;> simp

/-- **BSW Lifting Lemma (`liftProof_valid`):**
    Adding `negLit ℓ` to every clause in a valid DAG proof `π` of `restrictCNF F ℓ`
    produces a valid DAG proof from `F` of width `+ 1`! In particular, if `[] ∈ π`,
    then `[negLit ℓ] ∈ π.map (addLit (negLit ℓ))`! -/
theorem liftProof_valid (F : CNF) (ℓ : Lit) :
    ∀ (π prev : List Clause),
      ValidDagFrom (restrictCNF F ℓ) prev π →
      ValidDagFrom F (prev.map (addLit (negLit ℓ))) (π.map (addLit (negLit ℓ))) := by
  intro π
  induction π with
  | nil => intro _ _; trivial
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩
    simp only [List.map_cons]
    have hstep' : IsResStep F (prev.map (addLit (negLit ℓ))) (addLit (negLit ℓ) C) := by
      cases hstep with
      | axiomSub D' hD' hsub =>
        rcases (mem_restrictProof_iff F ℓ D').mp hD' with ⟨D, hDF, _, rfl⟩
        exact .axiomSub D hDF (fun x hxD => by
          rw [mem_addLit]
          by_cases hxnl : x = negLit ℓ
          · exact Or.inl hxnl
          · exact Or.inr (hsub x ((mem_rmLit (negLit ℓ) x D).mpr ⟨hxD, hxnl⟩)))
      | weaken A hA hsub =>
        exact .weaken (addLit (negLit ℓ) A) (List.mem_map.mpr ⟨A, hA, rfl⟩) (fun x hx => by
          rw [mem_addLit] at hx ⊢
          rcases hx with rfl | hxA
          · exact Or.inl rfl
          · exact Or.inr (hsub x hxA))
      | resolve A B hA hB u hsA hsB =>
        exact .resolve (addLit (negLit ℓ) A) (addLit (negLit ℓ) B)
          (List.mem_map.mpr ⟨A, hA, rfl⟩) (List.mem_map.mpr ⟨B, hB, rfl⟩) u
          (fun x hx hne => by
            rw [mem_addLit] at hx ⊢
            rcases hx with rfl | hxA
            · exact Or.inl rfl
            · exact Or.inr (hsA x hxA hne))
          (fun x hx hne => by
            rw [mem_addLit] at hx ⊢
            rcases hx with rfl | hxB
            · exact Or.inl rfl
            · exact Or.inr (hsB x hxB hne))
    exact ⟨hstep', ih (C :: prev) hrest⟩

/-- **BSW Combination Lemma (`combine_refutations`):**
    If `F` has a width-`≤ w` proof deriving `[negLit ℓ]` (actually if `F|_ℓ` has a width-`≤ w - 1`
    refutation AND `F|_{¬ℓ}` has a width-`≤ w` refutation, where `w ≥ w_0` and every clause in `F`
    is `Nodup` of width `≤ w_0`), then **`F` has a width-`≤ w` refutation**! -/
theorem combine_refutations (F : CNF) (w0 w : Nat) (ℓ : Lit)
    (hF : ∀ C ∈ F, C.Nodup ∧ C.length ≤ w0)
    (hw0 : w0 ≤ w)
    (h1 : HasWidthRefutation (restrictCNF F ℓ) (w - 1))
    (hw1 : w ≥ 1)
    (h2 : HasWidthRefutation (restrictCNF F (negLit ℓ)) w) :
    HasWidthRefutation F w := by
  rcases h1 with ⟨π1, hv1, hbot1, hinfo1⟩
  rcases h2 with ⟨π2, hv2, hbot2, hinfo2⟩
  let π1_lifted := π1.map (addLit (negLit ℓ))
  have hv1_lifted : ValidDagProof F π1_lifted := liftProof_valid F ℓ π1 [] hv1
  have hunit_in : [negLit ℓ] ∈ π1_lifted :=
    List.mem_map.mpr ⟨[], hbot1, rfl⟩
  have hinfo1_lifted : ∀ C ∈ π1_lifted, C.Nodup ∧ C.length ≤ w := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨A, hA, rfl⟩
    rcases hinfo1 A hA with ⟨hAnd, hAlen⟩
    exact ⟨addLit_nodup (negLit ℓ) A hAnd, Nat.le_trans (addLit_length_le _ A) (by omega)⟩
  -- Compile `π2` (proof of `restrictCNF F (negLit ℓ)`) into a proof from `F` using `[negLit ℓ] ∈ prev`!
  -- Every axiom `D' = rmLit ℓ D ∈ restrictCNF F (negLit ℓ)` is replaced by `D :: C :: ...` (resolving `D` with `[negLit ℓ]`)!
  have hcompile : ∀ (seq prev : List Clause),
      ValidDagFrom (restrictCNF F (negLit ℓ)) prev seq →
      (∀ C ∈ seq, C.Nodup ∧ C.length ≤ w) →
      ∀ (prev_ext : List Clause),
        [negLit ℓ] ∈ prev_ext →
        (∀ A ∈ prev, A ∈ prev_ext) →
        ∃ seq_ext : List Clause,
          ValidDagFrom F prev_ext seq_ext ∧
          (∀ C ∈ seq, C ∈ seq_ext) ∧
          (∀ C ∈ seq_ext, C.Nodup ∧ C.length ≤ w) := by
    intro seq
    induction seq with
    | nil =>
      intro _ _ _ _ _ _
      exact ⟨[], trivial, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons C rest ih =>
      intro prev ⟨hstep, hrest⟩ hseq_info prev_ext hunit hprev_sub
      have hCinfo := hseq_info C List.mem_cons_self
      cases hstep with
      | axiomSub D' hD' hsub =>
        rcases (mem_restrictProof_iff F (negLit ℓ) D').mp hD' with ⟨D, hDF, _, rfl⟩
        -- Note `negLit (negLit ℓ) = ℓ`, so `D' = rmLit ℓ D`!
        -- Insert `D` (axiom of `F`, width `≤ w0 ≤ w`), then derive `C` by resolving `D` with `[negLit ℓ]` on pivot `ℓ`!
        have hstepD : IsResStep F prev_ext D := .axiomSub D hDF (fun _ h => h)
        have hstepC : IsResStep F (D :: prev_ext) C :=
          .resolve D [negLit ℓ] List.mem_cons_self (List.mem_cons_of_mem D hunit) ℓ
            (fun x hxD hne => hsub x ((mem_rmLit (negLit (negLit ℓ)) x D).mpr ⟨hxD, by rwa [negLit_invol]⟩))
            (fun x hxU hne => by simp at hxU; exact absurd hxU hne)
        rcases ih (C :: prev) hrest (fun X hX => hseq_info X (List.mem_cons_of_mem C hX))
            (C :: D :: prev_ext) (List.mem_cons_of_mem C (List.mem_cons_of_mem D hunit))
            (fun A hA => by
              rcases List.mem_cons.mp hA with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem C (List.mem_cons_of_mem D (hprev_sub A hp))) with
          ⟨rest_ext, hv_rest, hrest_in, hrest_info⟩
        refine ⟨D :: C :: rest_ext, ⟨hstepD, hstepC, hv_rest⟩, ?_, ?_⟩
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hr
          · exact List.mem_cons_of_mem D List.mem_cons_self
          · exact List.mem_cons_of_mem D (List.mem_cons_of_mem C (hrest_in X hr))
        · intro X hX
          rcases List.mem_cons.mp hX with hXD | hX1
          · rw [hXD]; exact ⟨(hF D hDF).1, Nat.le_trans (hF D hDF).2 hw0⟩
          · rcases List.mem_cons.mp hX1 with hXC | hX2
            · rw [hXC]; exact hCinfo
            · exact hrest_info X hX2
      | weaken A hA hsub =>
        have hstepC : IsResStep F prev_ext C := .weaken A (hprev_sub A hA) hsub
        rcases ih (C :: prev) hrest (fun X hX => hseq_info X (List.mem_cons_of_mem C hX))
            (C :: prev_ext) (List.mem_cons_of_mem C hunit)
            (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem C (hprev_sub X hp)) with
          ⟨rest_ext, hv_rest, hrest_in, hrest_info⟩
        refine ⟨C :: rest_ext, ⟨hstepC, hv_rest⟩, ?_, ?_⟩
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem C (hrest_in X hr)
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hr
          · exact hCinfo
          · exact hrest_info X hr
      | resolve A B hA hB u hsA hsB =>
        have hstepC : IsResStep F prev_ext C :=
          .resolve A B (hprev_sub A hA) (hprev_sub B hB) u hsA hsB
        rcases ih (C :: prev) hrest (fun X hX => hseq_info X (List.mem_cons_of_mem C hX))
            (C :: prev_ext) (List.mem_cons_of_mem C hunit)
            (fun X hX => by
              rcases List.mem_cons.mp hX with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem C (hprev_sub X hp)) with
          ⟨rest_ext, hv_rest, hrest_in, hrest_info⟩
        refine ⟨C :: rest_ext, ⟨hstepC, hv_rest⟩, ?_, ?_⟩
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem C (hrest_in X hr)
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hr
          · exact hCinfo
          · exact hrest_info X hr
  rcases hcompile π2 [] hv2 hinfo2 π1_lifted.reverse
      (by simpa using List.mem_reverse.mpr hunit_in) (fun _ h => by cases h) with
    ⟨π2_ext, hv2_ext, hπ2_in, hπ2_info⟩
  refine ⟨π1_lifted ++ π2_ext,
          validDagFrom_append π1_lifted π2_ext [] hv1_lifted (by simpa using hv2_ext),
          List.mem_append.mpr (Or.inr (hπ2_in [] hbot2)),
          fun C hC => ?_⟩
  rcases List.mem_append.mp hC with h1' | h2'
  · exact hinfo1_lifted C h1'
  · exact hπ2_info C h2'

/-! ## Section 3: Theorem A — Ben-Sasson–Wigderson Tree-Like Resolution Size-Width Tradeoff -/

/-- A concrete tree-like Resolution proof tree! Every internal node resolves its left and right
    child conclusions on pivot literal `u`. -/
inductive TreeRes where
  | axiomNode (C : Clause)
  | weakNode  (C : Clause) (sub : TreeRes)
  | resNode   (C : Clause) (u : Lit) (left right : TreeRes)

def treeConcl : TreeRes → Clause
  | .axiomNode C => C
  | .weakNode C _ => C
  | .resNode C _ _ _ => C

def treeSize : TreeRes → Nat
  | .axiomNode _ => 1
  | .weakNode _ sub => 1 + treeSize sub
  | .resNode _ _ l r => 1 + treeSize l + treeSize r

def ValidTreeRes (F : CNF) : TreeRes → Prop
  | .axiomNode C => ∃ D ∈ F, SubClause D C
  | .weakNode C sub => ValidTreeRes F sub ∧ SubClause (treeConcl sub) C
  | .resNode C u l r =>
    ValidTreeRes F l ∧ ValidTreeRes F r ∧
    (∀ x ∈ treeConcl l, x ≠ u → x ∈ C) ∧
    (∀ x ∈ treeConcl r, x ≠ negLit u → x ∈ C)

/-- Restrict a tree-like proof `T` deriving a clause `C` with `ℓ ∉ C` by setting `ℓ` to TRUE,
    producing a valid tree-like proof of `restrictCNF F ℓ` deriving `rmLit (negLit ℓ) C` of size `≤ treeSize T`! -/
theorem restrictTreeRes_exists (F : CNF) (ℓ : Lit) :
    ∀ (T : TreeRes), ValidTreeRes F T → ℓ ∉ treeConcl T →
      ∃ T' : TreeRes,
        ValidTreeRes (restrictCNF F ℓ) T' ∧
        treeConcl T' = rmLit (negLit ℓ) (treeConcl T) ∧
        treeSize T' ≤ treeSize T := by
  intro T
  induction T with
  | axiomNode C =>
    rintro ⟨D, hDF, hsub⟩ hnotℓ
    have hnotℓD : ℓ ∉ D := fun hm => hnotℓ (hsub ℓ hm)
    have hD' : rmLit (negLit ℓ) D ∈ restrictCNF F ℓ :=
      (mem_restrictProof_iff F ℓ _).mpr ⟨D, hDF, hnotℓD, rfl⟩
    refine ⟨.axiomNode (rmLit (negLit ℓ) C), ⟨rmLit (negLit ℓ) D, hD', ?_⟩, rfl, Nat.le_refl 1⟩
    intro x hx
    rcases (mem_rmLit (negLit ℓ) x D).mp hx with ⟨hxD, hne⟩
    exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsub x hxD, hne⟩
  | weakNode C sub ih =>
    rintro ⟨hvsub, hsub⟩ hnotℓ
    have hnotℓs : ℓ ∉ treeConcl sub := fun hm => hnotℓ (hsub ℓ hm)
    rcases ih hvsub hnotℓs with ⟨sub', hv', hconcl', hsz'⟩
    refine ⟨.weakNode (rmLit (negLit ℓ) C) sub', ⟨hv', ?_⟩, rfl, by simp [treeSize]; omega⟩
    intro x hx
    rw [hconcl'] at hx
    rcases (mem_rmLit (negLit ℓ) x (treeConcl sub)).mp hx with ⟨hxs, hne⟩
    exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsub x hxs, hne⟩
  | resNode C u l r ihl ihr =>
    rintro ⟨hvl, hvr, hsL, hsR⟩ hnotℓ
    by_cases hu1 : u = ℓ
    · rw [hu1] at hsL hsR
      have hnotℓR : ℓ ∉ treeConcl r := fun hm => hnotℓ (hsR ℓ hm (Ne.symm (negLit_ne_self ℓ)))
      rcases ihr hvr hnotℓR with ⟨r', hvr', hcr', hszr'⟩
      refine ⟨.weakNode (rmLit (negLit ℓ) C) r', ⟨hvr', ?_⟩, rfl, by simp [treeSize]; omega⟩
      intro x hx
      rw [hcr'] at hx
      rcases (mem_rmLit (negLit ℓ) x (treeConcl r)).mp hx with ⟨hxr, hne⟩
      exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsR x hxr hne, hne⟩
    · by_cases hu2 : u = negLit ℓ
      · rw [hu2] at hsL hsR
        have hnotℓL : ℓ ∉ treeConcl l := fun hm => hnotℓ (hsL ℓ hm (Ne.symm (negLit_ne_self ℓ)))
        rcases ihl hvl hnotℓL with ⟨l', hvl', hcl', hszl'⟩
        refine ⟨.weakNode (rmLit (negLit ℓ) C) l', ⟨hvl', ?_⟩, rfl, by simp [treeSize]; omega⟩
        intro x hx
        rw [hcl'] at hx
        rcases (mem_rmLit (negLit ℓ) x (treeConcl l)).mp hx with ⟨hxl, hne⟩
        exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsL x hxl hne, hne⟩
      · have hnotℓL : ℓ ∉ treeConcl l := fun hm => hnotℓ (hsL ℓ hm (Ne.symm hu1))
        have hnotℓR : ℓ ∉ treeConcl r := fun hm => hnotℓ (hsR ℓ hm (fun h => hu2 (by rw [← negLit_invol u, ← h])))
        rcases ihl hvl hnotℓL with ⟨l', hvl', hcl', hszl'⟩
        rcases ihr hvr hnotℓR with ⟨r', hvr', hcr', hszr'⟩
        refine ⟨.resNode (rmLit (negLit ℓ) C) u l' r', ⟨hvl', hvr', ?_, ?_⟩, rfl, by simp [treeSize]; omega⟩
        · intro x hx hne
          rw [hcl'] at hx
          rcases (mem_rmLit (negLit ℓ) x (treeConcl l)).mp hx with ⟨hxl, hnenl⟩
          exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsL x hxl hne, hnenl⟩
        · intro x hx hne
          rw [hcr'] at hx
          rcases (mem_rmLit (negLit ℓ) x (treeConcl r)).mp hx with ⟨hxr, hnenl⟩
          exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsR x hxr hne, hnenl⟩

/-- **THEOREM A (`bsw_treelike_size_width` — Ben-Sasson & Wigderson 2001 Tree-Like Tradeoff!):**
    For EVERY `w0`-CNF `F`, EVERY `b : Nat`, and EVERY tree-like Resolution refutation `T` of `F`:
      `treeSize T ≤ 2 ^ b → HasWidthRefutation F (w0 + b)`!
    (Proved by strong induction on `treeSize T`, generalizing `F` and `b`!) -/
theorem bsw_treelike_size_width (w0 : Nat) :
    ∀ (sz : Nat) (F : CNF) (b : Nat) (T : TreeRes),
      treeSize T ≤ sz →
      (∀ C ∈ F, C.Nodup ∧ C.length ≤ w0) →
      ValidTreeRes F T →
      treeConcl T = [] →
      treeSize T ≤ 2 ^ b →
      HasWidthRefutation F (w0 + b) := by
  intro sz
  induction sz with
  | zero =>
    intro F b T hsz _ _ _ _
    cases T <;> simp [treeSize] at hsz
  | succ s ih =>
    intro F b T hsz hF hval hconcl hpow
    cases T with
    | axiomNode C =>
      simp only [treeConcl] at hconcl; subst hconcl
      rcases hval with ⟨D, hDF, hsub⟩
      have hD0 : D = [] := by
        cases D with | nil => rfl | cons a _ => cases hsub a List.mem_cons_self
      subst hD0
      refine ⟨[[]], ⟨.axiomSub [] hDF (fun _ h => h), trivial⟩, List.mem_cons_self, fun X hX => ?_⟩
      simp at hX; subst hX; exact ⟨List.nodup_nil, Nat.zero_le _⟩
    | weakNode C sub =>
      simp only [treeConcl] at hconcl; subst hconcl
      rcases hval with ⟨hvsub, hsub⟩
      have hsub0 : treeConcl sub = [] := by
        cases hc : treeConcl sub with
        | nil => rfl
        | cons a _ =>
          have := hsub a (by rw [hc]; exact List.mem_cons_self); cases this
      simp only [treeSize] at hsz hpow
      exact ih F b sub (by omega) hF hvsub hsub0 (by omega)
    | resNode C u l r =>
      simp only [treeConcl] at hconcl; subst hconcl
      rcases hval with ⟨hvl, hvr, hsL, hsR⟩
      simp only [treeSize] at hsz hpow
      have hl_pos : treeSize l ≥ 1 := by cases l <;> simp [treeSize] <;> omega
      have hr_pos : treeSize r ≥ 1 := by cases r <;> simp [treeSize] <;> omega
      cases b with
      | zero => simp at hpow; omega
      | succ k =>
        rw [Nat.pow_succ] at hpow
        have hF_restr : ∀ (ℓ : Lit), ∀ X ∈ restrictCNF F ℓ, X.Nodup ∧ X.length ≤ w0 := by
          intro ℓ X hX
          rcases (mem_restrictProof_iff F ℓ X).mp hX with ⟨D, hDF, _, rfl⟩
          exact ⟨rmLit_nodup _ D (hF D hDF).1, Nat.le_trans (rmLit_length_le _ D) (hF D hDF).2⟩
        -- Note `treeConcl l ⊆ [u]` and `treeConcl r ⊆ [negLit u]`!
        -- So restricting `l` by `negLit u` yields a refutation of `F|_{negLit u}` (since `negLit u ∉ treeConcl l`!),
        -- and restricting `r` by `u` yields a refutation of `F|_u` (since `u ∉ treeConcl r`!)!
        have hnot_nu_l : negLit u ∉ treeConcl l := fun hm =>
          absurd (hsL (negLit u) hm (negLit_ne_self u)) (by simp)
        have hnot_u_r : u ∉ treeConcl r := fun hm =>
          absurd (hsR u hm (Ne.symm (negLit_ne_self u))) (by simp)
        rcases restrictTreeRes_exists F (negLit u) l hvl hnot_nu_l with ⟨l', hvl', hcl', hszl'⟩
        rcases restrictTreeRes_exists F u r hvr hnot_u_r with ⟨r', hvr', hcr', hszr'⟩
        have hcl0 : treeConcl l' = [] := by
          rw [hcl', negLit_invol]
          cases hrm : rmLit u (treeConcl l) with
          | nil => rfl
          | cons a _ =>
            have ha : a ∈ rmLit u (treeConcl l) := by rw [hrm]; exact List.mem_cons_self
            rcases (mem_rmLit u a (treeConcl l)).mp ha with ⟨hal, hne⟩
            cases hsL a hal hne
        have hcr0 : treeConcl r' = [] := by
          rw [hcr']
          cases hrm : rmLit (negLit u) (treeConcl r) with
          | nil => rfl
          | cons a _ =>
            have ha : a ∈ rmLit (negLit u) (treeConcl r) := by rw [hrm]; exact List.mem_cons_self
            rcases (mem_rmLit (negLit u) a (treeConcl r)).mp ha with ⟨har, hne⟩
            cases hsR a har hne
        -- Either `treeSize l ≤ 2 ^ k` OR `treeSize r ≤ 2 ^ k`!
        rcases Nat.lt_or_ge (2 ^ k) (treeSize l) with hlt | hle
        · -- `treeSize r ≤ 2 ^ k` and `treeSize l ≤ 2 ^ (k + 1)`!
          have hr_small : treeSize r' ≤ 2 ^ k := by omega
          have hl_small : treeSize l' ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          have hwR : HasWidthRefutation (restrictCNF F u) (w0 + k) :=
            ih (restrictCNF F u) k r' (by omega) (hF_restr u) hvr' hcr0 hr_small
          have hwL : HasWidthRefutation (restrictCNF F (negLit u)) (w0 + (k + 1)) :=
            ih (restrictCNF F (negLit u)) (k + 1) l' (by omega) (hF_restr (negLit u)) hvl' hcl0 hl_small
          have hsub_eq : w0 + (k + 1) - 1 = w0 + k := by omega
          exact combine_refutations F w0 (w0 + (k + 1)) u hF (by omega) (by rwa [hsub_eq]) (by omega) hwL
        · -- `treeSize l ≤ 2 ^ k` and `treeSize r ≤ 2 ^ (k + 1)`!
          have hl_small : treeSize l' ≤ 2 ^ k := by omega
          have hr_small : treeSize r' ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          have hwL : HasWidthRefutation (restrictCNF F (negLit u)) (w0 + k) :=
            ih (restrictCNF F (negLit u)) k l' (by omega) (hF_restr (negLit u)) hvl' hcl0 hl_small
          have hwR : HasWidthRefutation (restrictCNF F u) (w0 + (k + 1)) :=
            ih (restrictCNF F u) (k + 1) r' (by omega) (hF_restr u) hvr' hcr0 hr_small
          have hsub_eq : w0 + (k + 1) - 1 = w0 + k := by omega
          have hcomb := combine_refutations F w0 (w0 + (k + 1)) (negLit u) hF (by omega)
            (by rwa [hsub_eq]) (by omega) (by rwa [negLit_invol])
          exact hcomb

/-- **Corollary (`bsw_treelike_exp_lower_bound`):**
    If a `w0`-CNF `F` has NO Resolution refutation of width `≤ w0 + d`, then EVERY tree-like
    Resolution refutation `T` of `F` has size **`treeSize T > 2 ^ d`**! -/
theorem bsw_treelike_exp_lower_bound (F : CNF) (w0 d : Nat)
    (hF : ∀ C ∈ F, C.Nodup ∧ C.length ≤ w0)
    (hhard : ¬ HasWidthRefutation F (w0 + d))
    (T : TreeRes) (hval : ValidTreeRes F T) (hbot : treeConcl T = []) :
    treeSize T > 2 ^ d := by
  rcases Nat.lt_or_ge (2 ^ d) (treeSize T) with hgt | hle
  · exact hgt
  · exfalso
    exact hhard (bsw_treelike_size_width w0 (treeSize T) F d T (Nat.le_refl _) hF hval hbot hle)

/-! ## Section 4: Theorem B — Ben-Sasson–Wigderson General DAG Resolution Size-Width Tradeoff! -/

def allLits (V : List Nat) : List Lit :=
  V.map (fun v => (v, false)) ++ V.map (fun v => (v, true))

theorem allLits_length (V : List Nat) : (allLits V).length = 2 * V.length := by
  simp only [allLits, List.length_append, List.length_map]; omega

theorem mem_allLits_iff (V : List Nat) (ℓ : Lit) : ℓ ∈ allLits V ↔ ℓ.1 ∈ V := by
  rcases ℓ with ⟨v, p⟩
  simp only [allLits, List.mem_append, List.mem_map]
  cases p
  · constructor
    · rintro (⟨w, hw, h⟩ | ⟨w, _, h⟩)
      · cases h; exact hw
      · cases h
    · intro hv; left; exact ⟨v, hv, rfl⟩
  · constructor
    · rintro (⟨w, _, h⟩ | ⟨w, hw, h⟩)
      · cases h
      · cases h; exact hw
    · intro hv; right; exact ⟨v, hv, rfl⟩

def countLit (π : List Clause) (ℓ : Lit) : Nat :=
  (π.filter (fun C => litIn ℓ C)).length

def sumClauseLens : List Clause → Nat
  | [] => 0
  | C :: rest => C.length + sumClauseLens rest

def sumLitCounts (π : List Clause) : List Lit → Nat
  | [] => 0
  | ℓ :: rest => countLit π ℓ + sumLitCounts π rest

/-- Double-counting identity: for `Nodup` clauses over `L` (`L.Nodup`), `∑_{ℓ ∈ L} countLit π ℓ ≥ sumClauseLens π`! -/
theorem sumLitCounts_ge_sumClauseLens (L : List Lit) (_hLnd : L.Nodup) :
    ∀ (π : List Clause),
      (∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u ∈ L) →
      sumLitCounts π L ≥ sumClauseLens π := by
  intro π
  induction π with
  | nil =>
    intro _
    simp only [sumClauseLens]
    exact Nat.zero_le _
  | cons C rest ih =>
    intro hinfo
    rcases hinfo C List.mem_cons_self with ⟨hCnd, hCsub⟩
    have hrec := ih (fun D hD => hinfo D (List.mem_cons_of_mem C hD))
    -- Show `sumLitCounts (C :: rest) L = (L.filter (fun ℓ => litIn ℓ C)).length + sumLitCounts rest L`!
    have hstep : ∀ (Ls : List Lit),
        sumLitCounts (C :: rest) Ls = (Ls.filter (fun ℓ => litIn ℓ C)).length + sumLitCounts rest Ls := by
      intro Ls; induction Ls with
      | nil => rfl
      | cons ℓ ls ihls =>
        simp only [sumLitCounts, countLit, List.filter_cons, List.length_cons]
        cases litIn ℓ C <;> simp <;> omega
    -- Since `C.Nodup` and `∀ u ∈ C, u ∈ L`, `C.length ≤ (L.filter (fun ℓ => litIn ℓ C)).length`!
    have hC_le : C.length ≤ (L.filter (fun ℓ => litIn ℓ C)).length := by
      have hsub_len : ∀ (A B : List Lit), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
        intro A; induction A with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a as iha =>
          intro B hAnd hAB
          rcases List.nodup_cons.mp hAnd with ⟨hanot, hasnd⟩
          have haB := hAB a List.mem_cons_self
          have hlen_er : (B.erase a).length + 1 = B.length := by
            have hlen := List.length_erase_of_mem haB
            have hpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
            omega
          have hasB : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
            (List.mem_erase_of_ne (fun h : x = a => hanot (h ▸ hx))).mpr (hAB x (List.mem_cons_of_mem a hx))
          have := iha (B.erase a) hasnd hasB
          simp only [List.length_cons]; omega
      apply hsub_len C (L.filter (fun ℓ => litIn ℓ C)) hCnd
      intro u hu
      exact List.mem_filter.mpr ⟨hCsub u hu, (litIn_eq_true_iff u C).mpr hu⟩
    rw [hstep L, sumClauseLens]
    omega

theorem exists_max_countLit (π : List Clause) :
    ∀ (L : List Lit), L ≠ [] →
      ∃ ℓ ∈ L, L.length * countLit π ℓ ≥ sumLitCounts π L := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro _
    cases as with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      simp [sumLitCounts]
    | cons b bs =>
      rcases ih (by intro h; cases h) with ⟨ℓ, hℓ, hmax⟩
      simp only [sumLitCounts, List.length_cons] at hmax ⊢
      rcases Nat.le_total (countLit π a) (countLit π ℓ) with hle | hge
      · refine ⟨ℓ, List.mem_cons_of_mem a hℓ, ?_⟩
        have h1 : (bs.length + 1 + 1) * countLit π ℓ = (bs.length + 1) * countLit π ℓ + countLit π ℓ := by
          rw [Nat.succ_mul]
        omega
      · refine ⟨a, List.mem_cons_self, ?_⟩
        have hmul : (bs.length + 1) * countLit π ℓ ≤ (bs.length + 1) * countLit π a :=
          Nat.mul_le_mul_left _ hge
        have h1 : (bs.length + 1 + 1) * countLit π a = (bs.length + 1) * countLit π a + countLit π a := by
          rw [Nat.succ_mul]
        omega

theorem list_nodup_append {α : Type} (A B : List α)
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) : (A ++ B).Nodup := by
  induction A with
  | nil => exact hB
  | cons a as ih =>
    rcases List.nodup_cons.mp hA with ⟨hanot, hasnd⟩
    refine List.nodup_cons.mpr ⟨?_, ih hasnd (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y hy)⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hanot h1
    · exact hdisj a List.mem_cons_self a h2 rfl

theorem list_nodup_map_of_inj {α β : Type} (f : α → β) (L : List α) (hnd : L.Nodup)
    (hinj : ∀ a b, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hanot, hasnd⟩
    refine List.nodup_cons.mpr ⟨?_, ih hasnd⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    have := hinj b a hfb; subst this; exact hanot hb

theorem allLits_nodup (V : List Nat) (hV : V.Nodup) : (allLits V).Nodup := by
  simp only [allLits]
  apply list_nodup_append
  · exact list_nodup_map_of_inj (fun v => (v, false)) V hV (fun _ _ h => by cases h; rfl)
  · exact list_nodup_map_of_inj (fun v => (v, true)) V hV (fun _ _ h => by cases h; rfl)
  · intro a ha b hb
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    intro h; cases h

/-- **Pure-`Nat` Literal-Frequency Pigeonhole (`exists_popular_lit`):**
    If `π_wide` is a non-empty list of `Nodup` clauses over active variables `V` (`V.Nodup`,
    `V.length ≤ N`), each of width `> d`, then there exists `ℓ ∈ allLits V` appearing in
    `countLit π_wide ℓ` clauses with **`2 * N * countLit π_wide ℓ ≥ (d + 1) * π_wide.length`**! -/
theorem exists_popular_lit (N d : Nat) (V : List Nat) (hVnd : V.Nodup) (hVN : V.length ≤ N)
    (π_wide : List Clause) (hne : π_wide ≠ [])
    (hinfo : ∀ C ∈ π_wide, C.Nodup ∧ C.length > d ∧ ∀ u ∈ C, u.1 ∈ V) :
    ∃ ℓ ∈ allLits V, 2 * N * countLit π_wide ℓ ≥ (d + 1) * π_wide.length := by
  have hVne : V ≠ [] := by
    cases π_wide with
    | nil => exact absurd rfl hne
    | cons C _ =>
      rcases hinfo C List.mem_cons_self with ⟨_, hgt, hvar⟩
      cases C with
      | nil => simp at hgt
      | cons u _ =>
        intro hV0; subst hV0; cases hvar u List.mem_cons_self
  have hLne : allLits V ≠ [] := by
    cases V with
    | nil => exact absurd rfl hVne
    | cons v _ => simp [allLits]
  have hsum_ge : sumClauseLens π_wide ≥ (d + 1) * π_wide.length := by
    have hgen : ∀ (L : List Clause), (∀ C ∈ L, C.length > d) → sumClauseLens L ≥ (d + 1) * L.length := by
      intro L; induction L with
      | nil => intro _; simp [sumClauseLens]
      | cons C rest ih =>
        intro hgt
        have h1 := hgt C List.mem_cons_self
        have h2 := ih (fun D hD => hgt D (List.mem_cons_of_mem C hD))
        simp only [sumClauseLens, List.length_cons, Nat.mul_succ]
        omega
    exact hgen π_wide (fun C hC => (hinfo C hC).2.1)
  have hdc := sumLitCounts_ge_sumClauseLens (allLits V) (allLits_nodup V hVnd) π_wide
    (fun C hC => ⟨(hinfo C hC).1, fun u hu => (mem_allLits_iff V u).mpr ((hinfo C hC).2.2 u hu)⟩)
  rcases exists_max_countLit π_wide (allLits V) hLne with ⟨ℓ, hℓ, hmax⟩
  rw [allLits_length] at hmax
  have hN_ge : 2 * V.length * countLit π_wide ℓ ≤ 2 * N * countLit π_wide ℓ :=
    Nat.mul_le_mul_right _ (by omega)
  exact ⟨ℓ, hℓ, by omega⟩

/-- Number of wide clauses (`C.length > d`) in a DAG proof `π`. -/
def wideClauses (d : Nat) (π : List Clause) : List Clause :=
  π.filter (fun C => decide (C.length > d))

theorem restrictProof_wide_le_minus_count (d : Nat) (π : List Clause) (ℓ : Lit) :
    (wideClauses d (restrictProof π ℓ)).length + countLit (wideClauses d π) ℓ ≤
    (wideClauses d π).length := by
  induction π with
  | nil => simp [wideClauses, restrictProof, countLit]
  | cons C rest ih =>
    simp only [restrictProof, wideClauses, countLit, List.filter_cons] at ih ⊢
    cases hℓC : litIn ℓ C
    · -- `ℓ ∉ C`: `C' = rmLit (negLit ℓ) C` has `C'.length ≤ C.length`!
      simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.filter_cons]
      have hlen_le := rmLit_length_le (negLit ℓ) C
      cases hbig : decide (C.length > d) <;> cases hbig' : decide ((rmLit (negLit ℓ) C).length > d)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exfalso
        have h1 := of_decide_eq_false hbig
        have h2 := of_decide_eq_true hbig'
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega
    · -- `ℓ ∈ C`: `C` vanishes from `restrictProof`!
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hbig : decide (C.length > d)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega

theorem restrictProof_wide_le (d : Nat) (π : List Clause) (ℓ : Lit) :
    (wideClauses d (restrictProof π ℓ)).length ≤ (wideClauses d π).length := by
  have := restrictProof_wide_le_minus_count d π ℓ; omega

/-- **Core BSW General DAG Narrow-Refutation Recursion (`bsw_dag_narrow_recursion`):**
    Double induction on `(|V|, a)`!
    If `F` is a `w0`-CNF on active variables `V` (`V.Nodup`, `V.length ≤ N`), `1 ≤ d ≤ 2 * N`,
    and `π` is a valid DAG Resolution refutation of `F` (with `Nodup` clauses over `V`) whose
    wide-clause count `S := (wideClauses d π).length` satisfies:
      `S * (2 * N - d) ^ a < (2 * N) ^ a`,
    then **`HasWidthRefutation F (max w0 d + a)`**! -/
theorem bsw_dag_narrow_recursion (N w0 d : Nat) (_hN : N ≥ 1) (hd1 : d ≥ 1) (hdN : d ≤ 2 * N) :
    ∀ (vbound : Nat) (a : Nat) (V : List Nat) (F : CNF) (π : List Clause),
      V.length ≤ vbound →
      V.Nodup →
      V.length ≤ N →
      (∀ C ∈ F, C.Nodup ∧ C.length ≤ w0 ∧ ∀ u ∈ C, u.1 ∈ V) →
      ValidDagProof F π →
      [] ∈ π →
      (∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 ∈ V) →
      (wideClauses d π).length * (2 * N - d) ^ a < (2 * N) ^ a →
      HasWidthRefutation F (max w0 d + a) := by
  intro vbound
  induction vbound with
  | zero =>
    intro a V F π hVlen _ _ _ hval hbot hπ _
    have hV0 : V = [] := by cases V with | nil => rfl | cons _ _ => simp at hVlen
    subst hV0
    -- With 0 active variables, EVERY clause in `π` is `[]` (width `0 ≤ max w0 d + a`)!
    refine ⟨π, hval, hbot, fun C hC => ⟨(hπ C hC).1, ?_⟩⟩
    cases C with
    | nil => exact Nat.zero_le _
    | cons u _ => cases (hπ (u :: _) hC).2 u List.mem_cons_self
  | succ vb ihv =>
    intro a V F π hVlen hVnd hVN hF hval hbot hπ hsmall
    -- Check whether `wideClauses d π` is empty (`S = 0`)!
    cases hwc : wideClauses d π with
    | nil =>
      -- ZERO wide clauses: every `C ∈ π` already has `C.length ≤ d ≤ max w0 d + a`!
      refine ⟨π, hval, hbot, fun C hC => ⟨(hπ C hC).1, ?_⟩⟩
      have hnotw : decide (C.length > d) = false := by
        cases hdC : decide (C.length > d) with
        | false => rfl
        | true =>
          have hmem : C ∈ wideClauses d π := List.mem_filter.mpr ⟨hC, hdC⟩
          rw [hwc] at hmem; cases hmem
      have hle : C.length ≤ d := by
        have := of_decide_eq_false hnotw; omega
      have := Nat.le_max_right w0 d
      omega
    | cons C0 rest0 =>
      -- `S ≥ 1`! Notice `a` MUST be `k + 1` (since for `a = 0`, `S * 1 < 1` is impossible!).
      cases a with
      | zero =>
        rw [hwc] at hsmall; simp at hsmall
      | succ k =>
        have hwc_ne : wideClauses d π ≠ [] := by rw [hwc]; intro h; cases h
        have hwc_info : ∀ C ∈ wideClauses d π, C.Nodup ∧ C.length > d ∧ ∀ u ∈ C, u.1 ∈ V := by
          intro C hC
          rcases List.mem_filter.mp hC with ⟨hCπ, hgt⟩
          exact ⟨(hπ C hCπ).1, of_decide_eq_true hgt, (hπ C hCπ).2⟩
        rcases exists_popular_lit N d V hVnd hVN (wideClauses d π) hwc_ne hwc_info with ⟨ℓ, hℓV, hpop⟩
        have hvV : ℓ.1 ∈ V := (mem_allLits_iff V ℓ).mp hℓV
        let V' := V.erase ℓ.1
        have hV'_len : V'.length + 1 = V.length := by
          have hlen : V'.length = V.length - 1 := List.length_erase_of_mem hvV
          have hpos : V.length ≥ 1 := by cases V with | nil => cases hvV | cons _ _ => simp
          omega
        have hV'_nd : V'.Nodup := by
          have hgen : ∀ (L : List Nat) (x : Nat), L.Nodup → (L.erase x).Nodup := by
            intro L x; induction L with
            | nil => intro _; exact List.nodup_nil
            | cons y ys ihy =>
              intro hL; rcases List.nodup_cons.mp hL with ⟨hy, hys⟩
              simp only [List.erase_cons]
              by_cases hyx : (y == x) = true
              · simp [hyx, hys]
              · simp only [hyx, ↓reduceIte]
                exact List.nodup_cons.mpr ⟨fun hm => hy (List.mem_of_mem_erase hm), ihy hys⟩
          exact hgen V ℓ.1 hVnd
        have hrestr_props : ∀ (μ : Lit), μ.1 = ℓ.1 →
            (∀ C ∈ restrictCNF F μ, C.Nodup ∧ C.length ≤ w0 ∧ ∀ u ∈ C, u.1 ∈ V') ∧
            ValidDagProof (restrictCNF F μ) (restrictProof π μ) ∧
            [] ∈ restrictProof π μ ∧
            (∀ C ∈ restrictProof π μ, C.Nodup ∧ ∀ u ∈ C, u.1 ∈ V') := by
          intro μ hμv
          have hvar_rm : ∀ (C : Clause), (∀ u ∈ C, u.1 ∈ V) → μ ∉ C →
              ∀ u ∈ rmLit (negLit μ) C, u.1 ∈ V' := by
            intro C hCV hnotμ u hu
            rcases (mem_rmLit (negLit μ) u C).mp hu with ⟨huC, hunen⟩
            have hne_v : u.1 ≠ ℓ.1 := by
              intro heq
              rcases u with ⟨uv, up⟩; rcases μ with ⟨mv, mp⟩
              simp only at hμv heq
              subst hμv; subst heq
              cases up <;> cases mp
              · exact hnotμ huC
              · exact hunen rfl
              · exact hunen rfl
              · exact hnotμ huC
            exact (List.mem_erase_of_ne hne_v).mpr (hCV u huC)
          refine ⟨?_, restrictProof_valid F μ π [] hval, ?_, ?_⟩
          · intro C hC
            rcases (mem_restrictProof_iff F μ C).mp hC with ⟨D, hDF, hnotμ, rfl⟩
            exact ⟨rmLit_nodup _ D (hF D hDF).1, Nat.le_trans (rmLit_length_le _ D) (hF D hDF).2.1,
                   hvar_rm D (hF D hDF).2.2 hnotμ⟩
          · exact (mem_restrictProof_iff π μ []).mpr ⟨[], hbot, by simp, rfl⟩
          · intro C hC
            rcases (mem_restrictProof_iff π μ C).mp hC with ⟨D, hDπ, hnotμ, rfl⟩
            exact ⟨rmLit_nodup _ D (hπ D hDπ).1, hvar_rm D (hπ D hDπ).2 hnotμ⟩
        -- Branch 1 (`F|_ℓ`): wide clauses shrink by factor `(2 * N - d) / (2 * N)`!
        rcases hrestr_props ℓ rfl with ⟨hF1, hv1, hbot1, hπ1⟩
        have hshrink1 : (wideClauses d (restrictProof π ℓ)).length * (2 * N - d) ^ k < (2 * N) ^ k := by
          let S := (wideClauses d π).length
          let S1 := (wideClauses d (restrictProof π ℓ)).length
          let c := countLit (wideClauses d π) ℓ
          have hdrop : S1 + c ≤ S := restrictProof_wide_le_minus_count d π ℓ
          have h2N_S1 : 2 * N * S1 ≤ (2 * N - d) * S := by
            have h1 : 2 * N * S1 + 2 * N * c ≤ 2 * N * S := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * N) hdrop
            have h2 : d * S ≤ 2 * N * c := by
              have hpop' : 2 * N * c ≥ (d + 1) * S := hpop
              have h3 : d * S ≤ (d + 1) * S := Nat.mul_le_mul_right S (by omega)
              omega
            have h3 : (2 * N - d) * S + d * S = 2 * N * S := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hmul_lt : 2 * N * (S1 * (2 * N - d) ^ k) < 2 * N * (2 * N) ^ k := by
            calc 2 * N * (S1 * (2 * N - d) ^ k)
                = (2 * N * S1) * (2 * N - d) ^ k := by ac_rfl
              _ ≤ ((2 * N - d) * S) * (2 * N - d) ^ k := Nat.mul_le_mul_right _ h2N_S1
              _ = S * ((2 * N - d) ^ k * (2 * N - d)) := by ac_rfl
              _ = S * (2 * N - d) ^ (k + 1) := by rw [Nat.pow_succ]
              _ < (2 * N) ^ (k + 1) := hsmall
              _ = 2 * N * (2 * N) ^ k := by rw [Nat.pow_succ]; ac_rfl
          rcases Nat.lt_or_ge (S1 * (2 * N - d) ^ k) ((2 * N) ^ k) with hlt | hge
          · exact hlt
          · exfalso
            have := Nat.mul_le_mul_left (2 * N) hge
            omega
        have hW1 : HasWidthRefutation (restrictCNF F ℓ) (max w0 d + k) :=
          ihv k V' (restrictCNF F ℓ) (restrictProof π ℓ) (by omega) hV'_nd (by omega)
            hF1 hv1 hbot1 hπ1 hshrink1
        -- Branch 2 (`F|_{¬ℓ}`): wide clauses do not grow (`S2 ≤ S`), active variables strictly drop!
        rcases hrestr_props (negLit ℓ) rfl with ⟨hF2, hv2, hbot2, hπ2⟩
        have hshrink2 : (wideClauses d (restrictProof π (negLit ℓ))).length * (2 * N - d) ^ (k + 1) < (2 * N) ^ (k + 1) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (restrictProof_wide_le d π (negLit ℓ))) hsmall
        have hW2 : HasWidthRefutation (restrictCNF F (negLit ℓ)) (max w0 d + (k + 1)) :=
          ihv (k + 1) V' (restrictCNF F (negLit ℓ)) (restrictProof π (negLit ℓ)) (by omega) hV'_nd (by omega)
            hF2 hv2 hbot2 hπ2 hshrink2
        -- Combine Branch 1 (width `max w0 d + k`) + Branch 2 (width `max w0 d + (k + 1)`)!
        have hw0_le : w0 ≤ max w0 d + (k + 1) := by
          have := Nat.le_max_left w0 d; omega
        have hsub_eq : max w0 d + (k + 1) - 1 = max w0 d + k := by omega
        exact combine_refutations F w0 (max w0 d + (k + 1)) ℓ
          (fun C hC => ⟨(hF C hC).1, (hF C hC).2.1⟩) hw0_le (by rwa [hsub_eq]) (by omega) hW2

/-- **THEOREM B (`bsw_dag_size_width_tradeoff` — Ben-Sasson & Wigderson 2001 General DAG Tradeoff!):**
    For EVERY `w0`-CNF `F` on `N ≥ 1` variables (`0 .. N - 1`), EVERY `1 ≤ d ≤ 2 * N`, EVERY `a : Nat`,
    and EVERY general DAG Resolution refutation `π` of `F`:
    If `F` has NO Resolution refutation of width `≤ max w0 d + a`, then:
      `π.length * (2 * N - d) ^ a ≥ (2 * N) ^ a`! -/
theorem bsw_dag_size_width_tradeoff (N w0 d a : Nat) (hN : N ≥ 1) (hd1 : d ≥ 1) (hdN : d ≤ 2 * N)
    (F : CNF)
    (hF : ∀ C ∈ F, C.Nodup ∧ C.length ≤ w0 ∧ ∀ u ∈ C, u.1 < N)
    (hhard : ¬ HasWidthRefutation F (max w0 d + a))
    (π : List Clause) (hval : ValidDagProof F π) (hbot : [] ∈ π)
    (hπ : ∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 < N) :
    π.length * (2 * N - d) ^ a ≥ (2 * N) ^ a := by
  have hrange_nd : (List.range N).Nodup := List.nodup_range
  have hrange_len : (List.range N).length = N := List.length_range
  rcases Nat.lt_or_ge (π.length * (2 * N - d) ^ a) ((2 * N) ^ a) with hlt | hge
  · exfalso
    have hwc_le : (wideClauses d π).length ≤ π.length := List.length_filter_le _ π
    have hwc_lt : (wideClauses d π).length * (2 * N - d) ^ a < (2 * N) ^ a :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hwc_le) hlt
    exact hhard (bsw_dag_narrow_recursion N w0 d hN hd1 hdN N a (List.range N) F π
      (by omega) hrange_nd (by omega)
      (fun C hC => ⟨(hF C hC).1, (hF C hC).2.1, fun u hu => List.mem_range.mpr ((hF C hC).2.2 u hu)⟩)
      hval hbot
      (fun C hC => ⟨(hπ C hC).1, fun u hu => List.mem_range.mpr ((hπ C hC).2 u hu)⟩)
      hwc_lt)
  · exact hge

/-- **3-SAT Exponential General-DAG Resolution Corollary (`bsw_3sat_linear_width_exp_size`):**
    For EVERY 3-SAT formula (`w0 = 3`) on `N ≥ 16` variables that requires Resolution width `> N / 2`,
    EVERY general DAG Resolution refutation `π` satisfies:
      `π.length * 14 ^ (N / 4) ≥ 15 ^ (N / 4)` (unconditional exponential `2^{Ω(N)}` size bound)! -/
theorem bsw_3sat_linear_width_exp_size (N : Nat) (hN : N ≥ 16)
    (F : CNF)
    (hF : ∀ C ∈ F, C.Nodup ∧ C.length ≤ 3 ∧ ∀ u ∈ C, u.1 < N)
    (hhard : ¬ HasWidthRefutation F (N / 2))
    (π : List Clause) (hval : ValidDagProof F π) (hbot : [] ∈ π)
    (hπ : ∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 < N) :
    π.length * 14 ^ (N / 4) ≥ 15 ^ (N / 4) := by
  let d := N / 4
  have hd_ge4 : d ≥ 4 := by omega
  have hmax_le : max 3 d + d ≤ N / 2 := by
    have h1 : max 3 d = d := Nat.max_eq_right (by omega)
    rw [h1]; omega
  have hhard' : ¬ HasWidthRefutation F (max 3 d + d) := fun h =>
    hhard (hasWidthRefutation_mono hmax_le h)
  have hbsw := bsw_dag_size_width_tradeoff N 3 d d (by omega) (by omega) (by omega)
    F hF hhard' π hval hbot hπ
  -- For all `N ≥ 16` and `d = N / 4`: `15 * (2 * N - d) ≤ 14 * (2 * N)` (since `15 * d ≥ 2 * N`)!
  have hstep : 15 * (2 * N - d) ≤ 14 * (2 * N) := by
    have h4d : 4 * d + 3 ≥ N := by omega
    omega
  have hpow_le : (15 * (2 * N - d)) ^ d ≤ (14 * (2 * N)) ^ d :=
    Nat.pow_le_pow_left hstep d
  rw [Nat.mul_pow, Nat.mul_pow] at hpow_le
  have hpos : (2 * N - d) ^ d * (2 * N) ^ d > 0 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hmul : 15 ^ d * ((2 * N - d) ^ d * (2 * N) ^ d) ≤
      (π.length * 14 ^ d) * ((2 * N - d) ^ d * (2 * N) ^ d) := by
    calc 15 ^ d * ((2 * N - d) ^ d * (2 * N) ^ d)
        = (15 ^ d * (2 * N - d) ^ d) * (2 * N) ^ d := by ac_rfl
      _ ≤ (14 ^ d * (2 * N) ^ d) * (2 * N) ^ d := Nat.mul_le_mul_right _ hpow_le
      _ = 14 ^ d * (2 * N) ^ d * (2 * N) ^ d := by ac_rfl
      _ ≤ 14 ^ d * (2 * N) ^ d * (π.length * (2 * N - d) ^ d) := Nat.mul_le_mul_left _ hbsw
      _ = (π.length * 14 ^ d) * ((2 * N - d) ^ d * (2 * N) ^ d) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hpos

end BenSassonWigdersonResolutionTradeoff

