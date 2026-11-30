/-
  SubbotovskayaFormulaShrinkage.lean

  Batch 75 (Moonshot #3) — First-Principles Pure-`Nat` Subbotovskaya (1961) Random-Restriction
  Formula Shrinkage & Unconditional `Ω(n^{3/2})` De Morgan Formula Lower Bound for `PARITY`!

  Proves directly from raw De Morgan formula (`AND`, `OR`, literals) evaluation semantics —
  with ZERO real numbers, ZERO probabilities/measure theory, ZERO Stirling/factorials,
  ZERO Mathlib, ZERO sorry, ZERO warnings, ZERO global axioms — the exact theorem:

      **`∀ φ computing PARITY_n,  n ^ 3 ≤ (leafSize φ) ^ 2`**   (i.e. `L(PARITY_n) ≥ n^(3/2)`!)

  Main machine-checked theorems:
    1. Concrete De Morgan Formula Semantics, Restriction & Subbotovskaya Cleaning
       (`restrictDM_sound`, `exists_cleanDM`):
         Every De Morgan formula `φ` simplifies without increasing `leafSize` to an
         equivalent `IsSubbClean` formula (no constant children, and no literal child sharing
         a variable with its sibling via `ℓ ∧ r(ℓ) ≡ ℓ ∧ r(true)` and `ℓ ∨ r(ℓ) ≡ ℓ ∨ r(false)`).
    2. Exact 1-Step Subbotovskaya Shrinkage Averaging (`subbotovskaya_one_step_sum`):
         For EVERY `IsSubbClean` formula `φ` with `leafSize φ ≥ 2` on `V` (`|V| = k ≥ 2`):
           `∑_{v ∈ V} (leafSize (φ|_{v=0}) + leafSize (φ|_{v=1})) ≤ (2 * k - 3) * leafSize φ`!
         Hence by pure-`Nat` averaging (`exists_shrinking_restriction`), there exists `(v ∈ V, b)`
         with `2 * k * leafSize (φ|_{v=b}) ≤ (2 * k - 3) * leafSize φ`!
    3. Pure-`Nat` Cubic Telescoping Inequality (`subbotovskaya_cubic_step`):
         For EVERY `k ≥ 2`: `(2 * k - 3) ^ 2 * k ^ 3 ≤ (2 * k) ^ 2 * (k - 1) ^ 3`
         (exact algebraic slack `k^2 * (3*k - 4) > 0`!).
    4. Unconditional `Ω(n^{3/2})` Lower Bound for `PARITY` (`parity_demorgan_n_cubed_le_size_sq`):
         For EVERY `NodupNat V` (`|V| = n ≥ 1`), EVERY target bit `target : Bool`, and EVERY
         De Morgan formula `φ` computing `parityFun V target`:
           **`n ^ 3 ≤ (leafSize φ) ^ 2`**!
    5. Superlinear Refutation (`parity_demorgan_beats_every_linear_c`):
         For EVERY linear constant `c : Nat`, choosing `n = c ^ 2 + 1` unconditionally forces
         **`c * n < leafSize φ`**!
-/

namespace SubbotovskayaFormulaShrinkage

/-! ## Section 1: Concrete De Morgan Formulas & Single-Variable Restriction -/

inductive DMFormula where
  | const (b : Bool)
  | lit   (v : Nat) (neg : Bool)
  | and   (l r : DMFormula)
  | or    (l r : DMFormula)
  deriving DecidableEq

def evalDM (φ : DMFormula) (x : Nat → Bool) : Bool :=
  match φ with
  | .const b    => b
  | .lit v neg  => xor neg (x v)
  | .and l r    => evalDM l x && evalDM r x
  | .or l r     => evalDM l x || evalDM r x

def leafSize : DMFormula → Nat
  | .const _   => 0
  | .lit _ _   => 1
  | .and l r   => leafSize l + leafSize r
  | .or l r    => leafSize l + leafSize r

def hasVar (v : Nat) : DMFormula → Bool
  | .const _   => false
  | .lit u _   => u == v
  | .and l r   => hasVar v l || hasVar v r
  | .or l r    => hasVar v l || hasVar v r

def updateEnv (x : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u = v then b else x u

def mkAnd (l r : DMFormula) : DMFormula :=
  match l, r with
  | .const false, _ => .const false
  | .const true,  r => r
  | _, .const false => .const false
  | l, .const true  => l
  | l, r            => .and l r

def mkOr (l r : DMFormula) : DMFormula :=
  match l, r with
  | .const true,  _ => .const true
  | .const false, r => r
  | _, .const true  => .const true
  | l, .const false => l
  | l, r            => .or l r

def restrictDM (v : Nat) (b : Bool) : DMFormula → DMFormula
  | .const c    => .const c
  | .lit u neg  => if u == v then .const (xor neg b) else .lit u neg
  | .and l r    => mkAnd (restrictDM v b l) (restrictDM v b r)
  | .or l r     => mkOr  (restrictDM v b l) (restrictDM v b r)

theorem eval_mkAnd (l r : DMFormula) (x : Nat → Bool) :
    evalDM (mkAnd l r) x = (evalDM l x && evalDM r x) := by
  cases l with
  | const b1 => cases b1 <;> simp [mkAnd, evalDM]
  | lit _ _  => cases r with | const b2 => (cases b2 <;> simp [mkAnd, evalDM]) | _ => rfl
  | and _ _  => cases r with | const b2 => (cases b2 <;> simp [mkAnd, evalDM]) | _ => rfl
  | or _ _   => cases r with | const b2 => (cases b2 <;> simp [mkAnd, evalDM]) | _ => rfl

theorem eval_mkOr (l r : DMFormula) (x : Nat → Bool) :
    evalDM (mkOr l r) x = (evalDM l x || evalDM r x) := by
  cases l with
  | const b1 => cases b1 <;> simp [mkOr, evalDM]
  | lit _ _  => cases r with | const b2 => (cases b2 <;> simp [mkOr, evalDM]) | _ => rfl
  | and _ _  => cases r with | const b2 => (cases b2 <;> simp [mkOr, evalDM]) | _ => rfl
  | or _ _   => cases r with | const b2 => (cases b2 <;> simp [mkOr, evalDM]) | _ => rfl

theorem leafSize_mkAnd_le (l r : DMFormula) :
    leafSize (mkAnd l r) ≤ leafSize l + leafSize r := by
  cases l with
  | const b1 => cases b1 <;> simp [mkAnd, leafSize]
  | lit _ _  => cases r with | const b2 => (cases b2 <;> simp [mkAnd, leafSize]) | _ => simp [mkAnd, leafSize]
  | and _ _  => cases r with | const b2 => (cases b2 <;> simp [mkAnd, leafSize]) | _ => simp [mkAnd, leafSize]
  | or _ _   => cases r with | const b2 => (cases b2 <;> simp [mkAnd, leafSize]) | _ => simp [mkAnd, leafSize]

theorem leafSize_mkOr_le (l r : DMFormula) :
    leafSize (mkOr l r) ≤ leafSize l + leafSize r := by
  cases l with
  | const b1 => cases b1 <;> simp [mkOr, leafSize]
  | lit _ _  => cases r with | const b2 => (cases b2 <;> simp [mkOr, leafSize]) | _ => simp [mkOr, leafSize]
  | and _ _  => cases r with | const b2 => (cases b2 <;> simp [mkOr, leafSize]) | _ => simp [mkOr, leafSize]
  | or _ _   => cases r with | const b2 => (cases b2 <;> simp [mkOr, leafSize]) | _ => simp [mkOr, leafSize]

theorem hasVar_mkAnd (v : Nat) (l r : DMFormula) :
    hasVar v (mkAnd l r) = true → hasVar v l = true ∨ hasVar v r = true := by
  cases l with
  | const b1 => cases b1 <;> simp [mkAnd, hasVar]
  | lit _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkAnd, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h
  | and _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkAnd, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h
  | or _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkAnd, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h

theorem hasVar_mkOr (v : Nat) (l r : DMFormula) :
    hasVar v (mkOr l r) = true → hasVar v l = true ∨ hasVar v r = true := by
  cases l with
  | const b1 => cases b1 <;> simp [mkOr, hasVar]
  | lit _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkOr, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h
  | and _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkOr, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h
  | or _ _ =>
    cases r with
    | const b2 => cases b2 <;> simp [mkOr, hasVar]
    | _ => intro h; change (hasVar v _ || hasVar v _) = true at h; exact Bool.or_eq_true _ _ |>.mp h

theorem restrictDM_sound (v : Nat) (b : Bool) (φ : DMFormula) (x : Nat → Bool) :
    evalDM (restrictDM v b φ) x = evalDM φ (updateEnv x v b) := by
  induction φ with
  | const _ => rfl
  | lit u neg =>
    simp only [restrictDM, evalDM, updateEnv]
    by_cases huv : u = v
    · subst huv; simp [evalDM]
    · have hbf : (u == v) = false := by cases h : (u == v) <;> simp_all
      rw [hbf]; simp [evalDM, if_neg huv]
  | and l r ihl ihr => simp only [restrictDM, eval_mkAnd, evalDM, ihl, ihr]
  | or l r ihl ihr  => simp only [restrictDM, eval_mkOr, evalDM, ihl, ihr]

theorem leafSize_restrictDM_le (v : Nat) (b : Bool) (φ : DMFormula) :
    leafSize (restrictDM v b φ) ≤ leafSize φ := by
  induction φ with
  | const _ => simp [restrictDM, leafSize]
  | lit u neg =>
    simp only [restrictDM, leafSize]
    split <;> simp [leafSize]
  | and l r ihl ihr =>
    have := leafSize_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    simp only [restrictDM, leafSize]; omega
  | or l r ihl ihr =>
    have := leafSize_mkOr_le (restrictDM v b l) (restrictDM v b r)
    simp only [restrictDM, leafSize]; omega

theorem leafSize_restrictDM_lt_of_hasVar (v : Nat) (b : Bool) (φ : DMFormula)
    (hv : hasVar v φ = true) :
    leafSize (restrictDM v b φ) < leafSize φ := by
  induction φ with
  | const _ => simp [hasVar] at hv
  | lit u neg =>
    simp only [hasVar] at hv
    simp only [restrictDM, hv, ↓reduceIte, leafSize]; decide
  | and l r ihl ihr =>
    simp only [hasVar, Bool.or_eq_true] at hv
    have hle := leafSize_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    have hl := leafSize_restrictDM_le v b l
    have hr := leafSize_restrictDM_le v b r
    simp only [restrictDM, leafSize]
    rcases hv with h1 | h2
    · have := ihl h1; omega
    · have := ihr h2; omega
  | or l r ihl ihr =>
    simp only [hasVar, Bool.or_eq_true] at hv
    have hle := leafSize_mkOr_le (restrictDM v b l) (restrictDM v b r)
    have hl := leafSize_restrictDM_le v b l
    have hr := leafSize_restrictDM_le v b r
    simp only [restrictDM, leafSize]
    rcases hv with h1 | h2
    · have := ihl h1; omega
    · have := ihr h2; omega

theorem hasVar_restrictDM_subset (v u : Nat) (b : Bool) (φ : DMFormula) :
    hasVar u (restrictDM v b φ) = true → hasVar u φ = true ∧ u ≠ v := by
  induction φ with
  | const _ => intro h; simp [restrictDM, hasVar] at h
  | lit w neg =>
    intro h
    simp only [restrictDM] at h
    by_cases hwv : w = v
    · subst hwv; simp [hasVar] at h
    · have hbf : (w == v) = false := by cases h' : (w == v) <;> simp_all
      rw [hbf] at h; simp only [Bool.false_eq_true, ↓reduceIte, hasVar] at h
      have hwu : w = u := beq_iff_eq.mp h
      subst hwu
      exact ⟨by simp [hasVar], hwv⟩
  | and l r ihl ihr =>
    intro h
    simp only [restrictDM] at h
    rcases hasVar_mkAnd u _ _ h with h1 | h2
    · have := ihl h1; exact ⟨by simp [hasVar, this.1], this.2⟩
    · have := ihr h2; exact ⟨by simp [hasVar, this.1], this.2⟩
  | or l r ihl ihr =>
    intro h
    simp only [restrictDM] at h
    rcases hasVar_mkOr u _ _ h with h1 | h2
    · have := ihl h1; exact ⟨by simp [hasVar, this.1], this.2⟩
    · have := ihr h2; exact ⟨by simp [hasVar, this.1], this.2⟩

theorem leafSize_mkAnd_comm (a b : DMFormula) :
    leafSize (mkAnd a b) = leafSize (mkAnd b a) := by
  cases a with
  | const b1 => cases b1 <;> cases b with
    | const b2 => cases b2 <;> rfl
    | _ => simp [mkAnd, leafSize]
  | _ => cases b with
    | const b2 => cases b2 <;> simp [mkAnd, leafSize]
    | _ => simp [mkAnd, leafSize]; try omega

theorem leafSize_mkOr_comm (a b : DMFormula) :
    leafSize (mkOr a b) = leafSize (mkOr b a) := by
  cases a with
  | const b1 => cases b1 <;> cases b with
    | const b2 => cases b2 <;> rfl
    | _ => simp [mkOr, leafSize]
  | _ => cases b with
    | const b2 => cases b2 <;> simp [mkOr, leafSize]
    | _ => simp [mkOr, leafSize]; try omega

def nodeCount : DMFormula → Nat
  | .const _ => 1
  | .lit _ _ => 1
  | .and l r => 1 + nodeCount l + nodeCount r
  | .or l r  => 1 + nodeCount l + nodeCount r

theorem nodeCount_mkAnd_le (l r : DMFormula) :
    nodeCount (mkAnd l r) ≤ 1 + nodeCount l + nodeCount r := by
  cases l with
  | const b1 => cases b1 <;> simp [mkAnd, nodeCount] <;> omega
  | _ => cases r with
    | const b2 => cases b2 <;> simp [mkAnd, nodeCount] <;> omega
    | _ => simp [mkAnd, nodeCount]

theorem nodeCount_mkOr_le (l r : DMFormula) :
    nodeCount (mkOr l r) ≤ 1 + nodeCount l + nodeCount r := by
  cases l with
  | const b1 => cases b1 <;> simp [mkOr, nodeCount] <;> omega
  | _ => cases r with
    | const b2 => cases b2 <;> simp [mkOr, nodeCount] <;> omega
    | _ => simp [mkOr, nodeCount]

theorem nodeCount_restrictDM_le (v : Nat) (b : Bool) (φ : DMFormula) :
    nodeCount (restrictDM v b φ) ≤ nodeCount φ := by
  induction φ with
  | const _ => simp [restrictDM, nodeCount]
  | lit _ _ => simp only [restrictDM, nodeCount]; split <;> simp [nodeCount]
  | and l r ihl ihr =>
    have := nodeCount_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    simp only [restrictDM, nodeCount]; omega
  | or l r ihl ihr =>
    have := nodeCount_mkOr_le (restrictDM v b l) (restrictDM v b r)
    simp only [restrictDM, nodeCount]; omega

def dmRank (φ : DMFormula) : Nat := 2 * leafSize φ + nodeCount φ

/-! ## Section 2: Subbotovskaya Cleaning (`IsSubbClean` & `exists_cleanDM`) -/

def NoConstChildren : DMFormula → Prop
  | .const _ => True
  | .lit _ _ => True
  | .and l r => leafSize l ≥ 1 ∧ leafSize r ≥ 1 ∧ NoConstChildren l ∧ NoConstChildren r
  | .or l r  => leafSize l ≥ 1 ∧ leafSize r ≥ 1 ∧ NoConstChildren l ∧ NoConstChildren r

/-- A De Morgan formula is **Subbotovskaya-clean** (`IsSubbClean`) iff:
    1. No gate has a constant child (`leafSize l ≥ 1 ∧ leafSize r ≥ 1`), and
    2. Whenever a child of an `and`/`or` gate is a single literal `.lit u _`, the variable `u`
       does NOT appear anywhere in its sibling subtree! -/
def IsSubbClean : DMFormula → Prop
  | .const _ => True
  | .lit _ _ => True
  | .and l r =>
      leafSize l ≥ 1 ∧ leafSize r ≥ 1 ∧
      IsSubbClean l ∧ IsSubbClean r ∧
      (∀ u neg, l = .lit u neg → hasVar u r = false) ∧
      (∀ u neg, r = .lit u neg → hasVar u l = false)
  | .or l r =>
      leafSize l ≥ 1 ∧ leafSize r ≥ 1 ∧
      IsSubbClean l ∧ IsSubbClean r ∧
      (∀ u neg, l = .lit u neg → hasVar u r = false) ∧
      (∀ u neg, r = .lit u neg → hasVar u l = false)

theorem leafSize_zero_iff_const (φ : DMFormula) (h0 : leafSize φ = 0) :
    ∃ b, ∀ x, evalDM φ x = b := by
  induction φ with
  | const b => exact ⟨b, fun _ => rfl⟩
  | lit _ _ => simp [leafSize] at h0
  | and l r ihl ihr =>
    simp only [leafSize] at h0
    rcases ihl (by omega) with ⟨b1, hb1⟩
    rcases ihr (by omega) with ⟨b2, hb2⟩
    exact ⟨b1 && b2, fun x => by simp [evalDM, hb1 x, hb2 x]⟩
  | or l r ihl ihr =>
    simp only [leafSize] at h0
    rcases ihl (by omega) with ⟨b1, hb1⟩
    rcases ihr (by omega) with ⟨b2, hb2⟩
    exact ⟨b1 || b2, fun x => by simp [evalDM, hb1 x, hb2 x]⟩

theorem leafSize_one_of_clean (φ : DMFormula) (hcl : IsSubbClean φ) (h1 : leafSize φ = 1) :
    ∃ u neg, φ = .lit u neg := by
  cases φ with
  | const _ => simp [leafSize] at h1
  | lit u neg => exact ⟨u, neg, rfl⟩
  | and l r =>
    simp only [IsSubbClean] at hcl; simp only [leafSize] at h1; omega
  | or l r =>
    simp only [IsSubbClean] at hcl; simp only [leafSize] at h1; omega

theorem restrictDM_eq_self_of_clean_not_hasVar (v : Nat) (b : Bool) (φ : DMFormula)
    (hcl : IsSubbClean φ) (hnot : hasVar v φ = false) :
    restrictDM v b φ = φ := by
  induction φ with
  | const _ => rfl
  | lit u neg =>
    simp only [hasVar] at hnot
    simp only [restrictDM, hnot, Bool.false_eq_true, ↓reduceIte]
  | and l r ihl ihr =>
    simp only [hasVar, Bool.or_eq_false_iff] at hnot
    rcases hcl with ⟨hl1, hr1, hclL, hclR, _, _⟩
    simp only [restrictDM, ihl hclL hnot.1, ihr hclR hnot.2]
    cases l with
    | const _ => simp [leafSize] at hl1
    | _ =>
      cases r with
      | const _ => simp [leafSize] at hr1
      | _ => rfl
  | or l r ihl ihr =>
    simp only [hasVar, Bool.or_eq_false_iff] at hnot
    rcases hcl with ⟨hl1, hr1, hclL, hclR, _, _⟩
    simp only [restrictDM, ihl hclL hnot.1, ihr hclR hnot.2]
    cases l with
    | const _ => simp [leafSize] at hl1
    | _ =>
      cases r with
      | const _ => simp [leafSize] at hr1
      | _ => rfl

theorem nodeCount_pos (φ : DMFormula) : nodeCount φ ≥ 1 := by
  cases φ <;> simp [nodeCount] <;> omega

/-- **Subbotovskaya Cleaning Theorem (`exists_cleanDM`):**
    EVERY De Morgan formula `φ` has an equivalent `IsSubbClean` formula `ψ` with
    `leafSize ψ ≤ leafSize φ`, `nodeCount ψ ≤ nodeCount φ`, and
    `∀ v, hasVar v ψ = true → hasVar v φ = true`! -/
theorem exists_cleanDM :
    ∀ (m : Nat) (φ : DMFormula), dmRank φ ≤ m →
      ∃ ψ : DMFormula,
        IsSubbClean ψ ∧
        leafSize ψ ≤ leafSize φ ∧
        nodeCount ψ ≤ nodeCount φ ∧
        (∀ x, evalDM ψ x = evalDM φ x) ∧
        (∀ v, hasVar v ψ = true → hasVar v φ = true) := by
  intro m
  induction m with
  | zero =>
    intro φ hle
    have hpos := nodeCount_pos φ
    unfold dmRank at hle; omega
  | succ k ih =>
    intro φ hle
    cases φ with
    | const b => exact ⟨.const b, trivial, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ h => h⟩
    | lit v neg => exact ⟨.lit v neg, trivial, Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun _ h => h⟩
    | and l r =>
      have hposL := nodeCount_pos l
      have hposR := nodeCount_pos r
      simp only [dmRank, leafSize, nodeCount] at hle
      rcases ih l (by unfold dmRank; omega) with ⟨l', hclL, hszL, hncL, hevL, hvarL⟩
      rcases ih r (by unfold dmRank; omega) with ⟨r', hclR, hszR, hncR, hevR, hvarR⟩
      by_cases hl'0 : leafSize l' = 0
      · rcases leafSize_zero_iff_const l' hl'0 with ⟨b, hb⟩
        cases b with
        | false =>
          exact ⟨.const false, trivial, by simp [leafSize], by simp [nodeCount]; omega,
            fun x => by simp [evalDM, ← hevL x, hb x], fun v h => by simp [hasVar] at h⟩
        | true =>
          exact ⟨r', hclR, by simp [leafSize]; omega, by simp [nodeCount]; omega,
            fun x => by simp [evalDM, ← hevL x, hb x, hevR x],
            fun v hv => by simp [hasVar, hvarR v hv]⟩
      · by_cases hr'0 : leafSize r' = 0
        · rcases leafSize_zero_iff_const r' hr'0 with ⟨b, hb⟩
          cases b with
          | false =>
            exact ⟨.const false, trivial, by simp [leafSize], by simp [nodeCount]; omega,
              fun x => by simp [evalDM, ← hevR x, hb x], fun v h => by simp [hasVar] at h⟩
          | true =>
            exact ⟨l', hclL, by simp [leafSize]; omega, by simp [nodeCount]; omega,
              fun x => by simp [evalDM, ← hevR x, hb x, hevL x],
              fun v hv => by simp [hasVar, hvarL v hv]⟩
        · by_cases hLlit : ∃ u neg, l' = .lit u neg ∧ hasVar u r' = true
          · rcases hLlit with ⟨u, neg, hl'eq, hur⟩
            have hlt : leafSize (restrictDM u (!neg) r') < leafSize r' :=
              leafSize_restrictDM_lt_of_hasVar u (!neg) r' hur
            have hnc_r : nodeCount (restrictDM u (!neg) r') ≤ nodeCount r' :=
              nodeCount_restrictDM_le u (!neg) r'
            have hsz_comb : dmRank (.and (.lit u neg) (restrictDM u (!neg) r')) ≤ k := by
              unfold dmRank; simp only [leafSize, nodeCount]
              rw [hl'eq] at hszL hncL; simp [leafSize, nodeCount] at hszL hncL; omega
            rcases ih (.and (.lit u neg) (restrictDM u (!neg) r')) hsz_comb with ⟨ψ, hcl, hsz, hnc, hev, hvar⟩
            refine ⟨ψ, hcl, ?_, ?_, ?_, ?_⟩
            · simp only [leafSize] at hsz ⊢; rw [hl'eq] at hszL; simp [leafSize] at hszL; omega
            · simp only [nodeCount] at hnc ⊢; rw [hl'eq] at hncL; simp [nodeCount] at hncL; omega
            · intro x
              rw [hev x]; simp only [evalDM, ← hevL x, ← hevR x, hl'eq]
              rw [restrictDM_sound]
              by_cases hlit : xor neg (x u) = true
              · have hxu : x u = !neg := by cases neg <;> cases hx : x u <;> simp_all
                have hupd : updateEnv x u (!neg) = x := by
                  funext w; unfold updateEnv; by_cases hwu : w = u <;> simp_all
                rw [hupd]
              · have hf : xor neg (x u) = false := by cases h : xor neg (x u) <;> simp_all
                simp [evalDM, hf]
            · intro v hv
              have hv2 := hvar v hv
              simp only [hasVar, Bool.or_eq_true] at hv2
              rcases hv2 with h1 | h2
              · have : hasVar v l' = true := by rw [hl'eq]; exact h1
                simp [hasVar, hvarL v this]
              · have := (hasVar_restrictDM_subset u v (!neg) r' h2).1
                simp [hasVar, hvarR v this]
          · by_cases hRlit : ∃ u neg, r' = .lit u neg ∧ hasVar u l' = true
            · rcases hRlit with ⟨u, neg, hr'eq, hul⟩
              have hlt : leafSize (restrictDM u (!neg) l') < leafSize l' :=
                leafSize_restrictDM_lt_of_hasVar u (!neg) l' hul
              have hnc_l : nodeCount (restrictDM u (!neg) l') ≤ nodeCount l' :=
                nodeCount_restrictDM_le u (!neg) l'
              have hsz_comb : dmRank (.and (restrictDM u (!neg) l') (.lit u neg)) ≤ k := by
                unfold dmRank; simp only [leafSize, nodeCount]
                rw [hr'eq] at hszR hncR; simp [leafSize, nodeCount] at hszR hncR; omega
              rcases ih (.and (restrictDM u (!neg) l') (.lit u neg)) hsz_comb with ⟨ψ, hcl, hsz, hnc, hev, hvar⟩
              refine ⟨ψ, hcl, ?_, ?_, ?_, ?_⟩
              · simp only [leafSize] at hsz ⊢; rw [hr'eq] at hszR; simp [leafSize] at hszR; omega
              · simp only [nodeCount] at hnc ⊢; rw [hr'eq] at hncR; simp [nodeCount] at hncR; omega
              · intro x
                rw [hev x]; simp only [evalDM, ← hevL x, ← hevR x, hr'eq]
                rw [restrictDM_sound]
                by_cases hlit : xor neg (x u) = true
                · have hxu : x u = !neg := by cases neg <;> cases hx : x u <;> simp_all
                  have hupd : updateEnv x u (!neg) = x := by
                    funext w; unfold updateEnv; by_cases hwu : w = u <;> simp_all
                  rw [hupd]
                · have hf : xor neg (x u) = false := by cases h : xor neg (x u) <;> simp_all
                  simp [evalDM, hf]
              · intro v hv
                have hv2 := hvar v hv
                simp only [hasVar, Bool.or_eq_true] at hv2
                rcases hv2 with h1 | h2
                · have := (hasVar_restrictDM_subset u v (!neg) l' h1).1
                  simp [hasVar, hvarL v this]
                · have : hasVar v r' = true := by rw [hr'eq]; exact h2
                  simp [hasVar, hvarR v this]
            · refine ⟨.and l' r', ?_, by simp [leafSize]; omega, by simp [nodeCount]; omega,
                fun x => by simp [evalDM, hevL x, hevR x],
                fun v hv => by
                  simp only [hasVar, Bool.or_eq_true] at hv ⊢
                  rcases hv with h1 | h2
                  · exact Or.inl (hvarL v h1)
                  · exact Or.inr (hvarR v h2)⟩
              refine ⟨by omega, by omega, hclL, hclR, ?_, ?_⟩
              · intro u neg hl'eq
                cases hr : hasVar u r' with
                | false => rfl
                | true => exact False.elim (hLlit ⟨u, neg, hl'eq, hr⟩)
              · intro u neg hr'eq
                cases hl : hasVar u l' with
                | false => rfl
                | true => exact False.elim (hRlit ⟨u, neg, hr'eq, hl⟩)
    | or l r =>
      have hposL := nodeCount_pos l
      have hposR := nodeCount_pos r
      simp only [dmRank, leafSize, nodeCount] at hle
      rcases ih l (by unfold dmRank; omega) with ⟨l', hclL, hszL, hncL, hevL, hvarL⟩
      rcases ih r (by unfold dmRank; omega) with ⟨r', hclR, hszR, hncR, hevR, hvarR⟩
      by_cases hl'0 : leafSize l' = 0
      · rcases leafSize_zero_iff_const l' hl'0 with ⟨b, hb⟩
        cases b with
        | true =>
          exact ⟨.const true, trivial, by simp [leafSize], by simp [nodeCount]; omega,
            fun x => by simp [evalDM, ← hevL x, hb x], fun v h => by simp [hasVar] at h⟩
        | false =>
          exact ⟨r', hclR, by simp [leafSize]; omega, by simp [nodeCount]; omega,
            fun x => by simp [evalDM, ← hevL x, hb x, hevR x],
            fun v hv => by simp [hasVar, hvarR v hv]⟩
      · by_cases hr'0 : leafSize r' = 0
        · rcases leafSize_zero_iff_const r' hr'0 with ⟨b, hb⟩
          cases b with
          | true =>
            exact ⟨.const true, trivial, by simp [leafSize], by simp [nodeCount]; omega,
              fun x => by simp [evalDM, ← hevR x, hb x], fun v h => by simp [hasVar] at h⟩
          | false =>
            exact ⟨l', hclL, by simp [leafSize]; omega, by simp [nodeCount]; omega,
              fun x => by simp [evalDM, ← hevR x, hb x, hevL x],
              fun v hv => by simp [hasVar, hvarL v hv]⟩
        · by_cases hLlit : ∃ u neg, l' = .lit u neg ∧ hasVar u r' = true
          · rcases hLlit with ⟨u, neg, hl'eq, hur⟩
            have hlt : leafSize (restrictDM u neg r') < leafSize r' :=
              leafSize_restrictDM_lt_of_hasVar u neg r' hur
            have hnc_r : nodeCount (restrictDM u neg r') ≤ nodeCount r' :=
              nodeCount_restrictDM_le u neg r'
            have hsz_comb : dmRank (.or (.lit u neg) (restrictDM u neg r')) ≤ k := by
              unfold dmRank; simp only [leafSize, nodeCount]
              rw [hl'eq] at hszL hncL; simp [leafSize, nodeCount] at hszL hncL; omega
            rcases ih (.or (.lit u neg) (restrictDM u neg r')) hsz_comb with ⟨ψ, hcl, hsz, hnc, hev, hvar⟩
            refine ⟨ψ, hcl, ?_, ?_, ?_, ?_⟩
            · simp only [leafSize] at hsz ⊢; rw [hl'eq] at hszL; simp [leafSize] at hszL; omega
            · simp only [nodeCount] at hnc ⊢; rw [hl'eq] at hncL; simp [nodeCount] at hncL; omega
            · intro x
              rw [hev x]; simp only [evalDM, ← hevL x, ← hevR x, hl'eq]
              rw [restrictDM_sound]
              by_cases hlit : xor neg (x u) = true
              · simp [evalDM, hlit]
              · have hxu : x u = neg := by cases neg <;> cases hx : x u <;> simp_all
                have hupd : updateEnv x u neg = x := by
                  funext w; unfold updateEnv; by_cases hwu : w = u <;> simp_all
                rw [hupd]
            · intro v hv
              have hv2 := hvar v hv
              simp only [hasVar, Bool.or_eq_true] at hv2
              rcases hv2 with h1 | h2
              · have : hasVar v l' = true := by rw [hl'eq]; exact h1
                simp [hasVar, hvarL v this]
              · have := (hasVar_restrictDM_subset u v neg r' h2).1
                simp [hasVar, hvarR v this]
          · by_cases hRlit : ∃ u neg, r' = .lit u neg ∧ hasVar u l' = true
            · rcases hRlit with ⟨u, neg, hr'eq, hul⟩
              have hlt : leafSize (restrictDM u neg l') < leafSize l' :=
                leafSize_restrictDM_lt_of_hasVar u neg l' hul
              have hnc_l : nodeCount (restrictDM u neg l') ≤ nodeCount l' :=
                nodeCount_restrictDM_le u neg l'
              have hsz_comb : dmRank (.or (restrictDM u neg l') (.lit u neg)) ≤ k := by
                unfold dmRank; simp only [leafSize, nodeCount]
                rw [hr'eq] at hszR hncR; simp [leafSize, nodeCount] at hszR hncR; omega
              rcases ih (.or (restrictDM u neg l') (.lit u neg)) hsz_comb with ⟨ψ, hcl, hsz, hnc, hev, hvar⟩
              refine ⟨ψ, hcl, ?_, ?_, ?_, ?_⟩
              · simp only [leafSize] at hsz ⊢; rw [hr'eq] at hszR; simp [leafSize] at hszR; omega
              · simp only [nodeCount] at hnc ⊢; rw [hr'eq] at hncR; simp [nodeCount] at hncR; omega
              · intro x
                rw [hev x]; simp only [evalDM, ← hevL x, ← hevR x, hr'eq]
                rw [restrictDM_sound]
                by_cases hlit : xor neg (x u) = true
                · simp [evalDM, hlit]
                · have hxu : x u = neg := by cases neg <;> cases hx : x u <;> simp_all
                  have hupd : updateEnv x u neg = x := by
                    funext w; unfold updateEnv; by_cases hwu : w = u <;> simp_all
                  rw [hupd]
              · intro v hv
                have hv2 := hvar v hv
                simp only [hasVar, Bool.or_eq_true] at hv2
                rcases hv2 with h1 | h2
                · have := (hasVar_restrictDM_subset u v neg l' h1).1
                  simp [hasVar, hvarL v this]
                · have : hasVar v r' = true := by rw [hr'eq]; exact h2
                  simp [hasVar, hvarR v this]
            · refine ⟨.or l' r', ?_, by simp [leafSize]; omega, by simp [nodeCount]; omega,
                fun x => by simp [evalDM, hevL x, hevR x],
                fun v hv => by
                  simp only [hasVar, Bool.or_eq_true] at hv ⊢
                  rcases hv with h1 | h2
                  · exact Or.inl (hvarL v h1)
                  · exact Or.inr (hvarR v h2)⟩
              refine ⟨by omega, by omega, hclL, hclR, ?_, ?_⟩
              · intro u neg hl'eq
                cases hr : hasVar u r' with
                | false => rfl
                | true => exact False.elim (hLlit ⟨u, neg, hl'eq, hr⟩)
              · intro u neg hr'eq
                cases hl : hasVar u l' with
                | false => rfl
                | true => exact False.elim (hRlit ⟨u, neg, hr'eq, hl⟩)

/-! ## Section 3: Exact 1-Step Subbotovskaya Shrinkage Averaging (`≤ (2*k - 3) * L`) -/

def NodupNat : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupNat xs

def removeNat (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: rest => if u = v then rest else u :: removeNat v rest

def sumRestrict (V : List Nat) (φ : DMFormula) : Nat :=
  match V with
  | [] => 0
  | v :: rest =>
      leafSize (restrictDM v false φ) + leafSize (restrictDM v true φ) + sumRestrict rest φ

theorem sumRestrict_and_le (V : List Nat) (l r : DMFormula) :
    sumRestrict V (.and l r) ≤ sumRestrict V l + sumRestrict V r := by
  induction V with
  | nil => simp [sumRestrict]
  | cons v rest ih =>
    simp only [sumRestrict, restrictDM]
    have h0 := leafSize_mkAnd_le (restrictDM v false l) (restrictDM v false r)
    have h1 := leafSize_mkAnd_le (restrictDM v true l) (restrictDM v true r)
    omega

theorem sumRestrict_or_le (V : List Nat) (l r : DMFormula) :
    sumRestrict V (.or l r) ≤ sumRestrict V l + sumRestrict V r := by
  induction V with
  | nil => simp [sumRestrict]
  | cons v rest ih =>
    simp only [sumRestrict, restrictDM]
    have h0 := leafSize_mkOr_le (restrictDM v false l) (restrictDM v false r)
    have h1 := leafSize_mkOr_le (restrictDM v true l) (restrictDM v true r)
    omega

theorem sumRestrict_lit_and_le (V : List Nat) (hnd : NodupNat V) (u : Nat) (neg : Bool)
    (hu : u ∈ V) (r : DMFormula) (hclR : IsSubbClean r) (hnot : hasVar u r = false) :
    sumRestrict V (.and (.lit u neg) r) + leafSize r ≤ 2 * (V.length - 1) + sumRestrict V r := by
  induction V with
  | nil => cases hu
  | cons v rest ih =>
    simp only [sumRestrict, List.length_cons]
    simp only [List.mem_cons] at hu
    by_cases hvu : v = u
    · subst hvu
      -- At v = u: one bit kills the entire AND (leafSize = 0), the other yields r (since hasVar u r = false)!
      have hrF : restrictDM v false r = r := restrictDM_eq_self_of_clean_not_hasVar v false r hclR hnot
      have hrT : restrictDM v true  r = r := restrictDM_eq_self_of_clean_not_hasVar v true  r hclR hnot
      have hu_term : leafSize (restrictDM v false (.and (.lit v neg) r)) +
                     leafSize (restrictDM v true  (.and (.lit v neg) r)) = leafSize r := by
        simp only [restrictDM, beq_self_eq_true, ↓reduceIte, hrF, hrT]
        cases neg <;> simp [mkAnd, leafSize]
      -- On `rest`, v ∉ rest, so for every w ∈ rest, restrictDM w b (.lit v neg) = .lit v neg (size 1)!
      have hrest : ∀ (L : List Nat), v ∉ L →
          sumRestrict L (.and (.lit v neg) r) ≤ 2 * L.length + sumRestrict L r := by
        intro L hvn
        induction L with
        | nil => simp [sumRestrict]
        | cons w ws ihw =>
          have hvw : v ≠ w := fun heq => hvn (by rw [heq]; exact List.mem_cons_self)
          have hbf : (v == w) = false := by cases h' : (v == w) <;> simp_all
          simp only [sumRestrict, restrictDM, hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have h0 := leafSize_mkAnd_le (.lit v neg) (restrictDM w false r)
          have h1 := leafSize_mkAnd_le (.lit v neg) (restrictDM w true  r)
          simp only [leafSize] at h0 h1
          have hrec := ihw (fun hm => hvn (List.mem_cons_of_mem w hm))
          omega
      have hrl := hrest rest hnd.1
      rw [hu_term, hrF, hrT]
      omega
    · have hur : u ∈ rest := by rcases hu with rfl | hr; exact False.elim (hvu rfl); exact hr
      have hrec := ih hnd.2 hur
      have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
      have hbf : (u == v) = false := by cases h' : (u == v) <;> simp_all
      simp only [restrictDM, hbf, Bool.false_eq_true, ↓reduceIte]
      have h0 := leafSize_mkAnd_le (.lit u neg) (restrictDM v false r)
      have h1 := leafSize_mkAnd_le (.lit u neg) (restrictDM v true  r)
      simp only [leafSize] at h0 h1
      omega

theorem sumRestrict_and_lit_le (V : List Nat) (hnd : NodupNat V) (u : Nat) (neg : Bool)
    (hu : u ∈ V) (l : DMFormula) (hclL : IsSubbClean l) (hnot : hasVar u l = false) :
    sumRestrict V (.and l (.lit u neg)) + leafSize l ≤ 2 * (V.length - 1) + sumRestrict V l := by
  have hcomm : ∀ v b, leafSize (restrictDM v b (.and l (.lit u neg))) =
                      leafSize (restrictDM v b (.and (.lit u neg) l)) := fun v b =>
    leafSize_mkAnd_comm (restrictDM v b l) (restrictDM v b (.lit u neg))
  have hsum_eq : sumRestrict V (.and l (.lit u neg)) = sumRestrict V (.and (.lit u neg) l) := by
    clear hnd hu hclL hnot
    induction V with
    | nil => rfl
    | cons v rest ih => simp only [sumRestrict, hcomm, ih]
  rw [hsum_eq]
  exact sumRestrict_lit_and_le V hnd u neg hu l hclL hnot

theorem sumRestrict_lit_or_le (V : List Nat) (hnd : NodupNat V) (u : Nat) (neg : Bool)
    (hu : u ∈ V) (r : DMFormula) (hclR : IsSubbClean r) (hnot : hasVar u r = false) :
    sumRestrict V (.or (.lit u neg) r) + leafSize r ≤ 2 * (V.length - 1) + sumRestrict V r := by
  induction V with
  | nil => cases hu
  | cons v rest ih =>
    simp only [sumRestrict, List.length_cons]
    simp only [List.mem_cons] at hu
    by_cases hvu : v = u
    · subst hvu
      have hrF : restrictDM v false r = r := restrictDM_eq_self_of_clean_not_hasVar v false r hclR hnot
      have hrT : restrictDM v true  r = r := restrictDM_eq_self_of_clean_not_hasVar v true  r hclR hnot
      have hu_term : leafSize (restrictDM v false (.or (.lit v neg) r)) +
                     leafSize (restrictDM v true  (.or (.lit v neg) r)) = leafSize r := by
        simp only [restrictDM, beq_self_eq_true, ↓reduceIte, hrF, hrT]
        cases neg <;> simp [mkOr, leafSize]
      have hrest : ∀ (L : List Nat), v ∉ L →
          sumRestrict L (.or (.lit v neg) r) ≤ 2 * L.length + sumRestrict L r := by
        intro L hvn
        induction L with
        | nil => simp [sumRestrict]
        | cons w ws ihw =>
          have hvw : v ≠ w := fun heq => hvn (by rw [heq]; exact List.mem_cons_self)
          have hbf : (v == w) = false := by cases h' : (v == w) <;> simp_all
          simp only [sumRestrict, restrictDM, hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have h0 := leafSize_mkOr_le (.lit v neg) (restrictDM w false r)
          have h1 := leafSize_mkOr_le (.lit v neg) (restrictDM w true  r)
          simp only [leafSize] at h0 h1
          have hrec := ihw (fun hm => hvn (List.mem_cons_of_mem w hm))
          omega
      have hrl := hrest rest hnd.1
      rw [hu_term, hrF, hrT]
      omega
    · have hur : u ∈ rest := by rcases hu with rfl | hr; exact False.elim (hvu rfl); exact hr
      have hrec := ih hnd.2 hur
      have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
      have hbf : (u == v) = false := by cases h' : (u == v) <;> simp_all
      simp only [restrictDM, hbf, Bool.false_eq_true, ↓reduceIte]
      have h0 := leafSize_mkOr_le (.lit u neg) (restrictDM v false r)
      have h1 := leafSize_mkOr_le (.lit u neg) (restrictDM v true  r)
      simp only [leafSize] at h0 h1
      omega

theorem sumRestrict_or_lit_le (V : List Nat) (hnd : NodupNat V) (u : Nat) (neg : Bool)
    (hu : u ∈ V) (l : DMFormula) (hclL : IsSubbClean l) (hnot : hasVar u l = false) :
    sumRestrict V (.or l (.lit u neg)) + leafSize l ≤ 2 * (V.length - 1) + sumRestrict V l := by
  have hcomm : ∀ v b, leafSize (restrictDM v b (.or l (.lit u neg))) =
                      leafSize (restrictDM v b (.or (.lit u neg) l)) := fun v b =>
    leafSize_mkOr_comm (restrictDM v b l) (restrictDM v b (.lit u neg))
  have hsum_eq : sumRestrict V (.or l (.lit u neg)) = sumRestrict V (.or (.lit u neg) l) := by
    clear hnd hu hclL hnot
    induction V with
    | nil => rfl
    | cons v rest ih => simp only [sumRestrict, hcomm, ih]
  rw [hsum_eq]
  exact sumRestrict_lit_or_le V hnd u neg hu l hclL hnot

theorem sumRestrict_lit_eq (V : List Nat) (hnd : NodupNat V) (u : Nat) (neg : Bool) (hu : u ∈ V) :
    sumRestrict V (.lit u neg) = 2 * (V.length - 1) := by
  induction V with
  | nil => cases hu
  | cons v rest ih =>
    simp only [sumRestrict, List.length_cons]
    simp only [List.mem_cons] at hu
    by_cases hvu : v = u
    · subst hvu
      have hrest : ∀ (L : List Nat), v ∉ L → sumRestrict L (.lit v neg) = 2 * L.length := by
        intro L hvn
        induction L with
        | nil => rfl
        | cons w ws ihw =>
          have hvw : v ≠ w := fun heq => hvn (by rw [heq]; exact List.mem_cons_self)
          have hbf : (v == w) = false := by cases h' : (v == w) <;> simp_all
          simp only [sumRestrict, restrictDM, hbf, Bool.false_eq_true, ↓reduceIte, leafSize, List.length_cons]
          rw [ihw (fun hm => hvn (List.mem_cons_of_mem w hm))]; omega
      simp only [restrictDM, beq_self_eq_true, ↓reduceIte, leafSize]
      rw [hrest rest hnd.1]; omega
    · have hur : u ∈ rest := by rcases hu with rfl | hr; exact False.elim (hvu rfl); exact hr
      have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
      have hbf : (u == v) = false := by cases h' : (u == v) <;> simp_all
      simp only [restrictDM, hbf, Bool.false_eq_true, ↓reduceIte, leafSize]
      rw [ih hnd.2 hur]; omega

theorem sumRestrict_two_lits_and_eq (V : List Nat) (hnd : NodupNat V)
    (u w : Nat) (neg1 neg2 : Bool) (hu : u ∈ V) (hw : w ∈ V) (hne : u ≠ w) :
    sumRestrict V (.and (.lit u neg1) (.lit w neg2)) = 4 * V.length - 6 := by
  -- Helper: on any list L with u ∉ L, w ∈ L (NodupNat L), sumRestrict L (u ∧ w) = 4 * L.length - 3!
  have hone : ∀ (L : List Nat) (a b : Nat) (n1 n2 : Bool), NodupNat L → a ∉ L → b ∈ L → a ≠ b →
      sumRestrict L (.and (.lit a n1) (.lit b n2)) = 4 * L.length - 3 := by
    intro L a b n1 n2 hndL haL hbL hab
    induction L with
    | nil => cases hbL
    | cons v rest ih =>
      have hav : a ≠ v := fun h => haL (by rw [h]; exact List.mem_cons_self)
      have hba : (a == v) = false := by cases h' : (a == v) <;> simp_all
      simp only [sumRestrict, List.length_cons]
      by_cases hvb : v = b
      · subst hvb
        have hterm : leafSize (restrictDM v false (.and (.lit a n1) (.lit v n2))) +
                     leafSize (restrictDM v true  (.and (.lit a n1) (.lit v n2))) = 1 := by
          simp only [restrictDM, hba, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          cases n2 <;> simp [mkAnd, leafSize]
        have hnone : ∀ (M : List Nat), a ∉ M → v ∉ M →
            sumRestrict M (.and (.lit a n1) (.lit v n2)) = 4 * M.length := by
          intro M haM hvM
          induction M with
          | nil => rfl
          | cons z zs ihz =>
            have haz : a ≠ z := fun h => haM (by rw [h]; exact List.mem_cons_self)
            have hvz : v ≠ z := fun h => hvM (by rw [h]; exact List.mem_cons_self)
            have hba' : (a == z) = false := by cases h' : (a == z) <;> simp_all
            have hbv' : (v == z) = false := by cases h' : (v == z) <;> simp_all
            simp only [sumRestrict, restrictDM, hba', hbv', Bool.false_eq_true, ↓reduceIte,
              mkAnd, leafSize, List.length_cons]
            rw [ihz (fun hm => haM (List.mem_cons_of_mem z hm)) (fun hm => hvM (List.mem_cons_of_mem z hm))]
            omega
        rw [hterm, hnone rest (fun hm => haL (List.mem_cons_of_mem v hm)) hndL.1]; omega
      · have hbr : b ∈ rest := by
          simp only [List.mem_cons] at hbL; rcases hbL with rfl | hr
          · exact False.elim (hvb rfl)
          · exact hr
        have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
        have hbb : (b == v) = false := by cases h' : (b == v) <;> simp_all
        have hterm : leafSize (restrictDM v false (.and (.lit a n1) (.lit b n2))) +
                     leafSize (restrictDM v true  (.and (.lit a n1) (.lit b n2))) = 4 := by
          simp only [restrictDM, hba, hbb, Bool.false_eq_true, ↓reduceIte, mkAnd, leafSize]
        rw [hterm, ih hndL.2 (fun hm => haL (List.mem_cons_of_mem v hm)) hbr]; omega
  induction V with
  | nil => cases hu
  | cons v rest ih =>
    simp only [sumRestrict, List.length_cons]
    by_cases hvu : v = u
    · subst hvu
      have hwr : w ∈ rest := by
        simp only [List.mem_cons] at hw; rcases hw with rfl | hr
        · exact False.elim (hne rfl)
        · exact hr
      have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
      have hbw : (w == v) = false := by cases h' : (w == v) <;> simp_all
      have hterm : leafSize (restrictDM v false (.and (.lit v neg1) (.lit w neg2))) +
                   leafSize (restrictDM v true  (.and (.lit v neg1) (.lit w neg2))) = 1 := by
        simp only [restrictDM, beq_self_eq_true, hbw, Bool.false_eq_true, ↓reduceIte]
        cases neg1 <;> simp [mkAnd, leafSize]
      rw [hterm, hone rest v w neg1 neg2 hnd.2 hnd.1 hwr hne]; omega
    · by_cases hvw : v = w
      · subst hvw
        have hur : u ∈ rest := by
          simp only [List.mem_cons] at hu; rcases hu with rfl | hr
          · exact False.elim (hne rfl)
          · exact hr
        have hlen_pos : rest.length ≥ 1 := by cases rest <;> simp_all
        have hbu : (u == v) = false := by cases h' : (u == v) <;> simp_all
        have hterm : leafSize (restrictDM v false (.and (.lit u neg1) (.lit v neg2))) +
                     leafSize (restrictDM v true  (.and (.lit u neg1) (.lit v neg2))) = 1 := by
          simp only [restrictDM, hbu, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          cases neg2 <;> simp [mkAnd, leafSize]
        have hswap : sumRestrict rest (.and (.lit u neg1) (.lit v neg2)) =
                     sumRestrict rest (.and (.lit v neg2) (.lit u neg1)) := by
          clear hnd hu hw hne hvu hur hlen_pos hbu hterm ih
          induction rest with
          | nil => rfl
          | cons z zs ihz =>
            simp only [sumRestrict, restrictDM, leafSize_mkAnd_comm, ihz]
        rw [hterm, hswap, hone rest v u neg2 neg1 hnd.2 hnd.1 hur hne.symm]; omega
      · have hur : u ∈ rest := by
          simp only [List.mem_cons] at hu; rcases hu with rfl | hr
          · exact False.elim (hvu rfl)
          · exact hr
        have hwr : w ∈ rest := by
          simp only [List.mem_cons] at hw; rcases hw with rfl | hr
          · exact False.elim (hvw rfl)
          · exact hr
        have hlen_ge2 : rest.length ≥ 2 := by
          cases rest with
          | nil => cases hur
          | cons a rs =>
            cases rs with
            | nil =>
              simp only [List.mem_singleton] at hur hwr
              exact False.elim (hne (hur.trans hwr.symm))
            | cons _ _ => simp
        have hbu : (u == v) = false := by cases h' : (u == v) <;> simp_all
        have hbw : (w == v) = false := by cases h' : (w == v) <;> simp_all
        have hterm : leafSize (restrictDM v false (.and (.lit u neg1) (.lit w neg2))) +
                     leafSize (restrictDM v true  (.and (.lit u neg1) (.lit w neg2))) = 4 := by
          simp only [restrictDM, hbu, hbw, Bool.false_eq_true, ↓reduceIte, mkAnd, leafSize]
        rw [hterm, ih hnd.2 hur hwr]; omega

theorem sumRestrict_two_lits_or_eq (V : List Nat) (hnd : NodupNat V)
    (u w : Nat) (neg1 neg2 : Bool) (hu : u ∈ V) (hw : w ∈ V) (hne : u ≠ w) :
    sumRestrict V (.or (.lit u neg1) (.lit w neg2)) = 4 * V.length - 6 := by
  -- Notice leafSize (restrictDM v b (or (lit u n1) (lit w n2))) = leafSize (restrictDM v b (and (lit u !n1) (lit w !n2)))!
  have hdual : ∀ v b, leafSize (restrictDM v b (.or (.lit u neg1) (.lit w neg2))) =
                      leafSize (restrictDM v b (.and (.lit u (!neg1)) (.lit w (!neg2)))) := by
    intro v b
    simp only [restrictDM]
    cases (u == v) <;> cases (w == v) <;> cases neg1 <;> cases neg2 <;> cases b <;> rfl
  have hsum_eq : sumRestrict V (.or (.lit u neg1) (.lit w neg2)) =
                 sumRestrict V (.and (.lit u (!neg1)) (.lit w (!neg2))) := by
    clear hnd hu hw hne
    induction V with
    | nil => rfl
    | cons v rest ih => simp only [sumRestrict, hdual, ih]
  rw [hsum_eq]
  exact sumRestrict_two_lits_and_eq V hnd u w (!neg1) (!neg2) hu hw hne

/-- **EXACT 1-STEP SUBBOTOVSKAYA SHRINKAGE AVERAGING THEOREM (`subbotovskaya_one_step_sum`):**
    For EVERY `IsSubbClean` formula `φ` with `leafSize φ ≥ 2` whose variables lie in `V`
    (`NodupNat V`, `V.length ≥ 2`):
      **`sumRestrict V φ ≤ (2 * V.length - 3) * leafSize φ`**! -/
theorem subbotovskaya_one_step_sum (V : List Nat) (hnd : NodupNat V) (hk : V.length ≥ 2) :
    ∀ φ, IsSubbClean φ → leafSize φ ≥ 2 →
      (∀ v, hasVar v φ = true → v ∈ V) →
      sumRestrict V φ ≤ (2 * V.length - 3) * leafSize φ := by
  intro φ
  induction φ with
  | const _ => intro _ h2 _; simp [leafSize] at h2
  | lit _ _ => intro _ h2 _; simp [leafSize] at h2
  | and l r ihl ihr =>
    intro hcl h2 hvars
    rcases hcl with ⟨hl1, hr1, hclL, hclR, hdisL, hdisR⟩
    have hvarsL : ∀ v, hasVar v l = true → v ∈ V := fun v hv => hvars v (by simp [hasVar, hv])
    have hvarsR : ∀ v, hasVar v r = true → v ∈ V := fun v hv => hvars v (by simp [hasVar, hv])
    by_cases hl2 : leafSize l ≥ 2
    · by_cases hr2 : leafSize r ≥ 2
      · have h1 := ihl hclL hl2 hvarsL
        have h2' := ihr hclR hr2 hvarsR
        have hsum := sumRestrict_and_le V l r
        simp only [leafSize, Nat.mul_add]
        omega
      · have hr_eq1 : leafSize r = 1 := by omega
        rcases leafSize_one_of_clean r hclR hr_eq1 with ⟨u, neg, rfl⟩
        have huV : u ∈ V := hvarsR u (by simp [hasVar])
        have hnot : hasVar u l = false := hdisR u neg rfl
        have hstep := sumRestrict_and_lit_le V hnd u neg huV l hclL hnot
        have hihL := ihl hclL hl2 hvarsL
        simp only [leafSize, Nat.mul_add, Nat.mul_one]
        omega
    · have hl_eq1 : leafSize l = 1 := by omega
      rcases leafSize_one_of_clean l hclL hl_eq1 with ⟨u, neg, rfl⟩
      have huV : u ∈ V := hvarsL u (by simp [hasVar])
      have hnot : hasVar u r = false := hdisL u neg rfl
      have hstep := sumRestrict_lit_and_le V hnd u neg huV r hclR hnot
      by_cases hr2 : leafSize r ≥ 2
      · have hihR := ihr hclR hr2 hvarsR
        simp only [leafSize, Nat.mul_add, Nat.mul_one]
        omega
      · have hr_eq1 : leafSize r = 1 := by omega
        rcases leafSize_one_of_clean r hclR hr_eq1 with ⟨w, neg2, rfl⟩
        have hwV : w ∈ V := hvarsR w (by simp [hasVar])
        have huw : u ≠ w := by
          intro hEq; subst hEq; simp [hasVar] at hnot
        rw [sumRestrict_two_lits_and_eq V hnd u w neg neg2 huV hwV huw]
        have hsz2 : leafSize (.and (.lit u neg) (.lit w neg2)) = 2 := rfl
        rw [hsz2]; omega
  | or l r ihl ihr =>
    intro hcl h2 hvars
    rcases hcl with ⟨hl1, hr1, hclL, hclR, hdisL, hdisR⟩
    have hvarsL : ∀ v, hasVar v l = true → v ∈ V := fun v hv => hvars v (by simp [hasVar, hv])
    have hvarsR : ∀ v, hasVar v r = true → v ∈ V := fun v hv => hvars v (by simp [hasVar, hv])
    by_cases hl2 : leafSize l ≥ 2
    · by_cases hr2 : leafSize r ≥ 2
      · have h1 := ihl hclL hl2 hvarsL
        have h2' := ihr hclR hr2 hvarsR
        have hsum := sumRestrict_or_le V l r
        simp only [leafSize, Nat.mul_add]
        omega
      · have hr_eq1 : leafSize r = 1 := by omega
        rcases leafSize_one_of_clean r hclR hr_eq1 with ⟨u, neg, rfl⟩
        have huV : u ∈ V := hvarsR u (by simp [hasVar])
        have hnot : hasVar u l = false := hdisR u neg rfl
        have hstep := sumRestrict_or_lit_le V hnd u neg huV l hclL hnot
        have hihL := ihl hclL hl2 hvarsL
        simp only [leafSize, Nat.mul_add, Nat.mul_one]
        omega
    · have hl_eq1 : leafSize l = 1 := by omega
      rcases leafSize_one_of_clean l hclL hl_eq1 with ⟨u, neg, rfl⟩
      have huV : u ∈ V := hvarsL u (by simp [hasVar])
      have hnot : hasVar u r = false := hdisL u neg rfl
      have hstep := sumRestrict_lit_or_le V hnd u neg huV r hclR hnot
      by_cases hr2 : leafSize r ≥ 2
      · have hihR := ihr hclR hr2 hvarsR
        simp only [leafSize, Nat.mul_add, Nat.mul_one]
        omega
      · have hr_eq1 : leafSize r = 1 := by omega
        rcases leafSize_one_of_clean r hclR hr_eq1 with ⟨w, neg2, rfl⟩
        have hwV : w ∈ V := hvarsR w (by simp [hasVar])
        have huw : u ≠ w := by
          intro hEq; subst hEq; simp [hasVar] at hnot
        rw [sumRestrict_two_lits_or_eq V hnd u w neg neg2 huV hwV huw]
        have hsz2 : leafSize (.or (.lit u neg) (.lit w neg2)) = 2 := rfl
        rw [hsz2]; omega

/-- Pure-`Nat` finite averaging: if `sumRestrict V φ ≤ B`, then SOME `(v ∈ V, b : Bool)`
    satisfies `2 * V.length * leafSize (restrictDM v b φ) ≤ B`! -/
theorem exists_min_restriction (V : List Nat) (hne : V ≠ []) (φ : DMFormula) :
    ∃ v b, v ∈ V ∧ 2 * V.length * leafSize (restrictDM v b φ) ≤ sumRestrict V φ := by
  -- Find the minimum pair (v, b) across V directly by induction!
  suffices h : ∀ (L : List Nat), L ≠ [] →
      ∃ v b, v ∈ L ∧ ∀ w c, w ∈ L → leafSize (restrictDM v b φ) ≤ leafSize (restrictDM w c φ) by
    rcases h V hne with ⟨v, b, hv, hmin⟩
    refine ⟨v, b, hv, ?_⟩
    have hsum_ge : ∀ (L : List Nat), (∀ w, w ∈ L → w ∈ V) →
        2 * L.length * leafSize (restrictDM v b φ) ≤ sumRestrict L φ := by
      intro L hsub
      induction L with
      | nil => simp [sumRestrict]
      | cons w ws ih =>
        simp only [sumRestrict, List.length_cons]
        have h0 := hmin w false (hsub w List.mem_cons_self)
        have h1 := hmin w true  (hsub w List.mem_cons_self)
        have hrec := ih (fun z hz => hsub z (List.mem_cons_of_mem w hz))
        rw [Nat.mul_succ, Nat.add_mul]
        omega
    exact hsum_ge V (fun _ h => h)
  intro L hneL
  induction L with
  | nil => exact False.elim (hneL rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases h01 : leafSize (restrictDM a false φ) ≤ leafSize (restrictDM a true φ)
      · refine ⟨a, false, List.mem_cons_self, fun w c hw => ?_⟩
        simp only [List.mem_singleton] at hw; subst hw; cases c <;> omega
      · refine ⟨a, true, List.mem_cons_self, fun w c hw => ?_⟩
        simp only [List.mem_singleton] at hw; subst hw; cases c <;> omega
    | cons b tail =>
      rcases ih (by simp) with ⟨v', b', hv', hmin'⟩
      by_cases haF : leafSize (restrictDM a false φ) ≤ leafSize (restrictDM a true φ)
      · by_cases haV : leafSize (restrictDM a false φ) ≤ leafSize (restrictDM v' b' φ)
        · refine ⟨a, false, List.mem_cons_self, fun w c hw => ?_⟩
          rw [List.mem_cons] at hw
          rcases hw with rfl | hr
          · cases c <;> omega
          · exact Nat.le_trans haV (hmin' w c hr)
        · refine ⟨v', b', List.mem_cons_of_mem a hv', fun w c hw => ?_⟩
          rw [List.mem_cons] at hw
          rcases hw with rfl | hr
          · cases c <;> omega
          · exact hmin' w c hr
      · by_cases haV : leafSize (restrictDM a true φ) ≤ leafSize (restrictDM v' b' φ)
        · refine ⟨a, true, List.mem_cons_self, fun w c hw => ?_⟩
          rw [List.mem_cons] at hw
          rcases hw with rfl | hr
          · cases c <;> omega
          · exact Nat.le_trans haV (hmin' w c hr)
        · refine ⟨v', b', List.mem_cons_of_mem a hv', fun w c hw => ?_⟩
          rw [List.mem_cons] at hw
          rcases hw with rfl | hr
          · cases c <;> omega
          · exact hmin' w c hr

/-- **Pure-`Nat` Cubic Telescoping Inequality (`subbotovskaya_cubic_step`):**
    For EVERY `k ≥ 2`:
      **`(2 * k - 3) ^ 2 * k ^ 3 ≤ (2 * k) ^ 2 * (k - 1) ^ 3`**!
    (Algebraic identity: `(2k)^2 (k-1)^3 - (2k-3)^2 k^3 = k^2 (3k - 4) > 0`!) -/
theorem subbotovskaya_cubic_step (k : Nat) (hk : k ≥ 2) :
    (2 * k - 3) ^ 2 * k ^ 3 ≤ (2 * k) ^ 2 * (k - 1) ^ 3 := by
  -- Write k = m + 2 (so m ≥ 0, k - 1 = m + 1, 2*k - 3 = 2*m + 1, 2*k = 2*m + 4)!
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h2k3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have hkm1 : m + 2 - 1 = m + 1 := by omega
  rw [h2k3, hkm1]
  have hsq : ∀ a : Nat, a ^ 2 = a * a := fun a => by rw [Nat.pow_succ, Nat.pow_one]
  have hcb : ∀ a : Nat, a ^ 3 = a * a * a := fun a => by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  rw [hsq, hsq, hcb, hcb]
  -- Core inequality: (2m + 1)^2 * (m + 2) ≤ 4 * (m + 1)^3!
  -- LHS = (4m^2 + 4m + 1)(m + 2) = 4m^3 + 12m^2 + 9m + 2
  -- RHS = 4(m^3 + 3m^2 + 3m + 1) = 4m^3 + 12m^2 + 12m + 4!
  have hcore : (2 * m + 1) * (2 * m + 1) * (m + 2) ≤ 4 * ((m + 1) * (m + 1) * (m + 1)) := by
    have hL : (2 * m + 1) * (2 * m + 1) * (m + 2) =
        4 * (m * m * m) + 12 * (m * m) + 9 * m + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have a1 : 2 * m * (2 * m) = 4 * (m * m) := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      have a2 : 4 * (m * m) * m = 4 * (m * m * m) := by ac_rfl
      have a3 : 4 * (m * m) * 2 = 8 * (m * m) := by rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
      have a4 : 2 * m * m = 2 * (m * m) := by ac_rfl
      have a5 : 2 * m * 2 = 4 * m := by rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      rw [a1, a2, a3, a4, a5]; omega
    have hR : 4 * ((m + 1) * (m + 1) * (m + 1)) =
        4 * (m * m * m) + 12 * (m * m) + 12 * m + 4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hmul : (2 * m + 1) * (2 * m + 1) * (m + 2) * ((m + 2) * (m + 2)) ≤
              4 * ((m + 1) * (m + 1) * (m + 1)) * ((m + 2) * (m + 2)) :=
    Nat.mul_le_mul_right ((m + 2) * (m + 2)) hcore
  have hL2 : (2 * m + 1) * (2 * m + 1) * ((m + 2) * (m + 2) * (m + 2)) =
             (2 * m + 1) * (2 * m + 1) * (m + 2) * ((m + 2) * (m + 2)) := by ac_rfl
  have hR2 : 2 * (m + 2) * (2 * (m + 2)) * ((m + 1) * (m + 1) * (m + 1)) =
             4 * ((m + 1) * (m + 1) * (m + 1)) * ((m + 2) * (m + 2)) := by
    rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  rw [hL2, hR2]; exact hmul

/-! ## Section 4: Unconditional `n^3 ≤ (leafSize φ)^2` (`Ω(n^{3/2})`) Bound for `PARITY`! -/

def xorBits (x : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: rest => xor (x i) (xorBits x rest)

def parityFun (V : List Nat) (target : Bool) (x : Nat → Bool) : Bool :=
  xor target (xorBits x V)

theorem xorBits_update_of_not_mem (x : Nat → Bool) (v : Nat) (b : Bool) (V : List Nat) (h : v ∉ V) :
    xorBits (updateEnv x v b) V = xorBits x V := by
  induction V with
  | nil => rfl
  | cons u rest ih =>
    have huv : u ≠ v := fun heq => h (by rw [heq]; exact List.mem_cons_self)
    have hrest : v ∉ rest := fun hm => h (List.mem_cons_of_mem u hm)
    simp only [xorBits, updateEnv, if_neg huv, ih hrest]

theorem mem_removeNat_iff (v w : Nat) (V : List Nat) (hnd : NodupNat V) :
    w ∈ removeNat v V ↔ w ∈ V ∧ w ≠ v := by
  induction V with
  | nil => simp [removeNat]
  | cons u rest ih =>
    simp only [removeNat]
    by_cases huv : u = v
    · rw [if_pos huv]; subst huv
      constructor
      · intro hw; exact ⟨List.mem_cons_of_mem _ hw, fun heq => hnd.1 (by rw [← heq]; exact hw)⟩
      · rintro ⟨hw, hne⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hr
        · exact False.elim (hne rfl)
        · exact hr
    · rw [if_neg huv]
      simp only [List.mem_cons]
      rw [ih hnd.2]
      constructor
      · rintro (rfl | ⟨hr, hne⟩)
        · exact ⟨Or.inl rfl, huv⟩
        · exact ⟨Or.inr hr, hne⟩
      · rintro ⟨rfl | hr, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hne⟩

theorem nodupNat_removeNat (v : Nat) (V : List Nat) (hnd : NodupNat V) :
    NodupNat (removeNat v V) := by
  induction V with
  | nil => trivial
  | cons u rest ih =>
    simp only [removeNat]
    by_cases huv : u = v
    · rw [if_pos huv]; exact hnd.2
    · rw [if_neg huv]
      refine ⟨?_, ih hnd.2⟩
      intro hm; rw [mem_removeNat_iff v u rest hnd.2] at hm; exact hnd.1 hm.1

theorem length_removeNat_of_mem (v : Nat) (V : List Nat) (hmem : v ∈ V) :
    (removeNat v V).length + 1 = V.length := by
  induction V with
  | nil => cases hmem
  | cons u rest ih =>
    simp only [removeNat, List.length_cons]
    by_cases huv : u = v
    · rw [if_pos huv]
    · rw [if_neg huv]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact False.elim (huv rfl)
      · simp only [List.length_cons]; have := ih hr; omega

theorem parityFun_restrict_mem (V : List Nat) (hnd : NodupNat V) (v : Nat) (hv : v ∈ V)
    (b target : Bool) (x : Nat → Bool) :
    parityFun V target (updateEnv x v b) = parityFun (removeNat v V) (xor target b) x := by
  unfold parityFun
  suffices h : xorBits (updateEnv x v b) V = xor b (xorBits x (removeNat v V)) by
    rw [h, Bool.xor_assoc]
  induction V with
  | nil => cases hv
  | cons u rest ih =>
    simp only [xorBits, removeNat]
    by_cases huv : u = v
    · rw [if_pos huv]; subst huv
      simp only [updateEnv, ↓reduceIte]
      rw [xorBits_update_of_not_mem x _ b rest hnd.1]
    · rw [if_neg huv]
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hr
      · exact False.elim (huv rfl)
      · simp only [xorBits, updateEnv, if_neg huv, ih hnd.2 hr]
        cases x u <;> cases b <;> cases xorBits x (removeNat v rest) <;> rfl

/-- Collect all variables appearing in `φ`. -/
def varsList : DMFormula → List Nat
  | .const _ => []
  | .lit v _ => [v]
  | .and l r => varsList l ++ varsList r
  | .or l r  => varsList l ++ varsList r

theorem hasVar_eq_true_iff_mem_varsList (v : Nat) (φ : DMFormula) :
    hasVar v φ = true ↔ v ∈ varsList φ := by
  induction φ with
  | const _ => simp [hasVar, varsList]
  | lit u _ =>
    simp only [hasVar, varsList, List.mem_singleton]
    constructor
    · intro h; exact (beq_iff_eq.mp h).symm
    · intro h; subst h; simp
  | and l r ihl ihr =>
    simp only [hasVar, varsList, Bool.or_eq_true, List.mem_append, ihl, ihr]
  | or l r ihl ihr =>
    simp only [hasVar, varsList, Bool.or_eq_true, List.mem_append, ihl, ihr]

/-- Strip all dummy variables `z ∉ V` from `φ` by fixing them to `false`! -/
def stripOutsideAux (V : List Nat) : List Nat → DMFormula → DMFormula
  | [], φ => φ
  | z :: rest, φ =>
      if z ∈ V then stripOutsideAux V rest φ
      else stripOutsideAux V rest (restrictDM z false φ)

theorem stripOutsideAux_props (V : List Nat) (target : Bool) :
    ∀ (zs : List Nat) (φ : DMFormula),
      (∀ x, evalDM φ x = parityFun V target x) →
      let ψ := stripOutsideAux V zs φ
      leafSize ψ ≤ leafSize φ ∧
      (∀ x, evalDM ψ x = parityFun V target x) ∧
      (∀ v, hasVar v ψ = true → hasVar v φ = true ∧ (v ∈ zs → v ∈ V)) := by
  intro zs
  induction zs with
  | nil =>
    intro φ hcomp
    exact ⟨Nat.le_refl _, hcomp, fun v hv => ⟨hv, fun hm => by cases hm⟩⟩
  | cons z rest ih =>
    intro φ hcomp
    simp only [stripOutsideAux]
    by_cases hz : z ∈ V
    · rw [if_pos hz]
      rcases ih φ hcomp with ⟨hsz, hev, hvar⟩
      refine ⟨hsz, hev, fun v hv => ?_⟩
      have h1 := hvar v hv
      refine ⟨h1.1, fun hm => ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hr
      · exact hz
      · exact h1.2 hr
    · rw [if_neg hz]
      have hcomp' : ∀ x, evalDM (restrictDM z false φ) x = parityFun V target x := by
        intro x; rw [restrictDM_sound, hcomp]
        simp only [parityFun, xorBits_update_of_not_mem x z false V hz]
      rcases ih (restrictDM z false φ) hcomp' with ⟨hsz, hev, hvar⟩
      have hdrop := leafSize_restrictDM_le z false φ
      refine ⟨Nat.le_trans hsz hdrop, hev, fun v hv => ?_⟩
      have h1 := hvar v hv
      have h2 := hasVar_restrictDM_subset z v false φ h1.1
      refine ⟨h2.1, fun hm => ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hr
      · exact False.elim (h2.2 rfl)
      · exact h1.2 hr

theorem parity_depends_on_var (V : List Nat) (hnd : NodupNat V) (target : Bool) (v : Nat) (hv : v ∈ V) :
    ∃ x, parityFun V target (updateEnv x v false) ≠ parityFun V target (updateEnv x v true) := by
  refine ⟨fun _ => false, ?_⟩
  rw [parityFun_restrict_mem V hnd v hv false target, parityFun_restrict_mem V hnd v hv true target]
  unfold parityFun
  cases target <;> cases xorBits (fun _ => false) (removeNat v V) <;> decide

theorem parity_leafSize_ge_two_of_len_ge_two (V : List Nat) (hnd : NodupNat V) (h2 : V.length ≥ 2)
    (target : Bool) (φ : DMFormula) (hcl : IsSubbClean φ)
    (hcomp : ∀ x, evalDM φ x = parityFun V target x) :
    leafSize φ ≥ 2 := by
  cases V with
  | nil => simp at h2
  | cons u rest =>
    cases rest with
    | nil => simp at h2
    | cons v tail =>
      have huv : u ≠ v := fun heq => hnd.1 (by rw [heq]; exact List.mem_cons_self)
      by_cases hlt : leafSize φ < 2
      · exfalso
        by_cases h0 : leafSize φ = 0
        · rcases leafSize_zero_iff_const φ h0 with ⟨b, hb⟩
          rcases parity_depends_on_var (u :: v :: tail) hnd target u List.mem_cons_self with ⟨x, hx⟩
          rw [← hcomp, ← hcomp, hb, hb] at hx; exact hx rfl
        · have h1 : leafSize φ = 1 := by omega
          rcases leafSize_one_of_clean φ hcl h1 with ⟨w, neg, rfl⟩
          by_cases hwu : w = u
          · subst hwu
            rcases parity_depends_on_var (w :: v :: tail) hnd target v (List.mem_cons_of_mem w List.mem_cons_self) with ⟨x, hx⟩
            rw [← hcomp, ← hcomp] at hx
            simp [evalDM, updateEnv, if_neg huv] at hx
          · rcases parity_depends_on_var (u :: v :: tail) hnd target u List.mem_cons_self with ⟨x, hx⟩
            rw [← hcomp, ← hcomp] at hx
            simp [evalDM, updateEnv, if_neg hwu] at hx
      · omega

/-- **UNCONDITIONAL SUBBOTOVSKAYA (1961) `Ω(n^{3/2})` DE MORGAN FORMULA LOWER BOUND FOR `PARITY`
    (`parity_demorgan_n_cubed_le_size_sq`):**
    For EVERY duplicate-free variable list `V` of length `n ≥ 1`, EVERY target polarity `target`,
    and EVERY De Morgan formula `φ` computing `parityFun V target`:
      **`n ^ 3 ≤ (leafSize φ) ^ 2`** (i.e. `leafSize φ ≥ n^(3/2)` with exact constant `1`!)!
    100% first-principles in pure `Nat`, ZERO Mathlib, ZERO sorry, ZERO axioms! -/
theorem parity_demorgan_n_cubed_le_size_sq :
    ∀ (n : Nat), n ≥ 1 →
    ∀ (V : List Nat), NodupNat V → V.length = n →
    ∀ (target : Bool) (φ : DMFormula),
      (∀ x, evalDM φ x = parityFun V target x) →
      n ^ 3 ≤ (leafSize φ) ^ 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hk V hnd hlen target φ hcomp
    by_cases hk0 : k = 0
    · subst hk0
      -- Base case n = 1: leafSize φ ≥ 1, so 1^3 = 1 ≤ (leafSize φ)^2!
      cases V with
      | nil => simp at hlen
      | cons u _ =>
        by_cases h0 : leafSize φ = 0
        · exfalso
          rcases leafSize_zero_iff_const φ h0 with ⟨b, hb⟩
          rcases parity_depends_on_var (u :: _) hnd target u List.mem_cons_self with ⟨x, hx⟩
          rw [← hcomp, ← hcomp, hb, hb] at hx; exact hx rfl
        · have hge1 : leafSize φ ≥ 1 := by omega
          have hmul : 1 * 1 ≤ leafSize φ * leafSize φ := Nat.mul_le_mul hge1 hge1
          simpa [Nat.pow_succ] using hmul
    · -- Inductive step n = k + 1 ≥ 2!
      have hkge1 : k ≥ 1 := by omega
      -- Step 1: Strip dummy variables outside V, then clean to IsSubbClean ψ!
      let φ1 := stripOutsideAux V (varsList φ) φ
      have hstrip := stripOutsideAux_props V target (varsList φ) φ hcomp
      rcases exists_cleanDM (dmRank φ1) φ1 (Nat.le_refl _) with ⟨ψ, hcl, hsz_ψ, _, hev_ψ, hvar_ψ⟩
      have hψ_comp : ∀ x, evalDM ψ x = parityFun V target x := fun x => (hev_ψ x).trans (hstrip.2.1 x)
      have hψ_vars : ∀ v, hasVar v ψ = true → v ∈ V := by
        intro v hv
        have h1 := hstrip.2.2 v (hvar_ψ v hv)
        exact h1.2 ((hasVar_eq_true_iff_mem_varsList v φ).mp h1.1)
      have hψ_ge2 : leafSize ψ ≥ 2 := parity_leafSize_ge_two_of_len_ge_two V hnd (by omega) target ψ hcl hψ_comp
      -- Step 2: Apply Subbotovskaya 1-step averaging to ψ!
      have hsum := subbotovskaya_one_step_sum V hnd (by omega) ψ hcl hψ_ge2 hψ_vars
      have hVne : V ≠ [] := by cases V <;> simp_all
      rcases exists_min_restriction V hVne ψ with ⟨v, b, hvV, hmin⟩
      have hstep : 2 * (k + 1) * leafSize (restrictDM v b ψ) ≤ (2 * (k + 1) - 3) * leafSize ψ := by
        rw [hlen] at hmin hsum; exact Nat.le_trans hmin hsum
      -- Step 3: Apply IH on V' = removeNat v V of length k!
      have hlen' : (removeNat v V).length = k := by
        have := length_removeNat_of_mem v V hvV; omega
      have hcomp' : ∀ x, evalDM (restrictDM v b ψ) x = parityFun (removeNat v V) (xor target b) x := by
        intro x; rw [restrictDM_sound, hψ_comp, parityFun_restrict_mem V hnd v hvV b target x]
      have hih := ih hkge1 (removeNat v V) (nodupNat_removeNat v V hnd) hlen' (xor target b) (restrictDM v b ψ) hcomp'
      -- Step 4: Combine via subbotovskaya_cubic_step!
      have hcub := subbotovskaya_cubic_step (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hcub
      have hsq : ∀ a : Nat, a ^ 2 = a * a := fun a => by rw [Nat.pow_succ, Nat.pow_one]
      have hstep_sq : (2 * (k + 1)) ^ 2 * (leafSize (restrictDM v b ψ)) ^ 2 ≤
                      (2 * (k + 1) - 3) ^ 2 * (leafSize ψ) ^ 2 := by
        have hm := Nat.mul_le_mul hstep hstep
        rw [hsq, hsq, hsq, hsq]
        have hL : 2 * (k + 1) * (2 * (k + 1)) * (leafSize (restrictDM v b ψ) * leafSize (restrictDM v b ψ)) =
                  2 * (k + 1) * leafSize (restrictDM v b ψ) * (2 * (k + 1) * leafSize (restrictDM v b ψ)) := by ac_rfl
        have hR : (2 * (k + 1) - 3) * (2 * (k + 1) - 3) * (leafSize ψ * leafSize ψ) =
                  (2 * (k + 1) - 3) * leafSize ψ * ((2 * (k + 1) - 3) * leafSize ψ) := by ac_rfl
        rw [hL, hR]; exact hm
      have hchain : (2 * (k + 1) - 3) ^ 2 * (k + 1) ^ 3 ≤ (2 * (k + 1) - 3) ^ 2 * (leafSize ψ) ^ 2 :=
        Nat.le_trans hcub (Nat.le_trans (Nat.mul_le_mul_left ((2 * (k + 1)) ^ 2) hih) hstep_sq)
      have hpos : 0 < (2 * (k + 1) - 3) ^ 2 := by
        rw [hsq]; have : 1 ≤ 2 * (k + 1) - 3 := by omega
        exact Nat.mul_pos (by omega) (by omega)
      have hψ_bound : (k + 1) ^ 3 ≤ (leafSize ψ) ^ 2 := Nat.le_of_mul_le_mul_left hchain hpos
      have hle_φ : leafSize ψ ≤ leafSize φ := Nat.le_trans hsz_ψ hstrip.1
      have hsq_le : (leafSize ψ) ^ 2 ≤ (leafSize φ) ^ 2 := by
        rw [hsq, hsq]; exact Nat.mul_le_mul hle_φ hle_φ
      exact Nat.le_trans hψ_bound hsq_le

/-- **Superlinear Refutation (`parity_demorgan_beats_every_linear_c`):**
    For EVERY linear constant `c : Nat`, choosing `n = c ^ 2 + 1` unconditionally forces
    **`c * n < leafSize φ`** for EVERY De Morgan formula `φ` computing `PARITY_n`! -/
theorem parity_demorgan_beats_every_linear_c (c : Nat) :
    ∃ n : Nat, n ≥ 1 ∧
      ∀ (V : List Nat), NodupNat V → V.length = n →
      ∀ (target : Bool) (φ : DMFormula),
        (∀ x, evalDM φ x = parityFun V target x) →
        c * n < leafSize φ := by
  refine ⟨c * c + 1, by omega, ?_⟩
  intro V hnd hlen target φ hcomp
  have hlb := parity_demorgan_n_cubed_le_size_sq (c * c + 1) (by omega) V hnd hlen target φ hcomp
  by_cases hge : c * (c * c + 1) < leafSize φ
  · exact hge
  · exfalso
    have hle : leafSize φ ≤ c * (c * c + 1) := by omega
    have hsq : ∀ a : Nat, a ^ 2 = a * a := fun a => by rw [Nat.pow_succ, Nat.pow_one]
    have hcb : ∀ a : Nat, a ^ 3 = a * a * a := fun a => by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have h1 : (leafSize φ) ^ 2 ≤ (c * (c * c + 1)) ^ 2 := by
      rw [hsq, hsq]; exact Nat.mul_le_mul hle hle
    have h2 : (c * (c * c + 1)) ^ 2 < (c * c + 1) ^ 3 := by
      rw [hsq, hcb]
      have hL : c * (c * c + 1) * (c * (c * c + 1)) = (c * c) * ((c * c + 1) * (c * c + 1)) := by ac_rfl
      have hR : (c * c + 1) * (c * c + 1) * (c * c + 1) = (c * c + 1) * ((c * c + 1) * (c * c + 1)) := by ac_rfl
      rw [hL, hR]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
    omega

end SubbotovskayaFormulaShrinkage
