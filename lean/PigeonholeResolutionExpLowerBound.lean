/-!
# Haken (1985) / Ben-Sasson–Wigderson (2001) Pigeonhole Principle Resolution Lower Bounds:
# Exponential `2^{Ω(n)}` General DAG Resolution Lower Bound for 3-SAT `G-PHP` & Linear Width for `PHP^{n+1}_n`

100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
ZERO logarithms, ZERO `sorry`, ZERO `admit`, ZERO warnings):

1. **General DAG Resolution & BSW Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`):**
   Self-contained pure-`Nat` General DAG Resolution proof system and Ben-Sasson–Wigderson (JACM 2001)
   Size-Width Tradeoff: `π.length * (2 * N - d) ^ a ≥ (2 * N) ^ a`.
2. **Bipartite Graph Pigeonhole Principle (`BipPHPGraph`, `gphpCNF`):**
   - Exact semantics (`evalCNF_gphpCNF_iff`) and constructive Pigeonhole UNSAT
     (`gphpCNF_unsat_of_more_pigeons`: whenever `numPigeons > numHoles`, `gphpCNF G` is UNSAT!).
   - When every pigeon has degree `≤ 3`, `gphpCNF G` is a pure **3-SAT** formula (`∀ C ∈ gphpCNF G, C.length ≤ 3`).
3. **Constructive BSW Subadditive Clause Complexity (`HasComplex`, `ImpliesClause`):**
   - Bitmask finite-domain equivalence gives 100% constructive decidability with ZERO `Classical` axioms.
   - Axiom complexity `≤ 1`, Resolution subadditivity, Hall-matching empty-clause lower bound
     (`not_hasComplex_nil_of_hall`), and constructive discrete IVT (`validDagFrom_medium_clause`).
4. **Theorem 1 & Theorem 2 — Unconditional Linear Width & `2^{Ω(n)}` General DAG Resolution Lower Bound for 3-SAT `G-PHP`:**
   - Unique-neighbor boundary forcing (`unique_neighbor_hole_must_appear`) proves `gphp_resolution_width_lower_bound` (`w ≥ W`).
   - Composing with BSW Size-Width yields **`gphp_3sat_unconditional_exp_dag_resolution`**:
     for every 3-left-regular bipartite expander `G` (`m > n`, `q * W ≥ E`, `W ≥ 12`, Hall matching up to `2 * t`,
     unique-neighbor expansion `≥ W` on `t < |P| ≤ 2 * t`), `gphpCNF G` is an **UNSAT 3-SAT** formula and
     EVERY General DAG Resolution refutation `π` satisfies:
       **`π.length * (8 * q - 1) ^ (W / 3) ≥ (8 * q) ^ (W / 3)`** (`= 2^{Ω(n)}`)!
5. **Theorem 3 — Standard `PHP^{n+1}_n` Linear Resolution Width Lower Bound (`standard_php_linear_width_lower_bound`):**
   - For EVERY `n ≥ 3`, via the protected-hole swap argument (`unprotected_hole_must_appear`), EVERY General DAG
     Resolution refutation of standard `PHP^{n+1}_n` (`completePHPGraph n`) contains a clause of width **`≥ n / 3 + 1`**!
6. **Theorem 4 — Kernel-Verified Concrete 3-SAT Witness (`k43_gphp_3sat_witness`):**
   - `K_{4, 3}` (4 pigeons, 3 holes, 12 variables, 22 clauses of width `≤ 3`) is verified in Lean's kernel
     to be UNSAT 3-SAT forcing width `≥ 2` in every General DAG Resolution refutation!
-/

namespace PigeonholeResolutionExpLowerBound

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

theorem evalClause_congr (α β : Nat → Bool) (C : Clause)
    (h : ∀ u ∈ C, α u.1 = β u.1) : evalClause α C = evalClause β C := by
  induction C with
  | nil => rfl
  | cons u rest ih =>
    simp only [evalClause, List.any_cons, evalLit]
    rw [h u List.mem_cons_self]
    have hrest : evalClause α rest = evalClause β rest :=
      ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [evalClause] at hrest
    rw [hrest]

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

def HasWidthRefutation (F : CNF) (w : Nat) : Prop :=
  ∃ π : List Clause, ValidDagProof F π ∧ [] ∈ π ∧ ∀ C ∈ π, C.Nodup ∧ C.length ≤ w

theorem hasWidthRefutation_mono {F : CNF} {w1 w2 : Nat} (hle : w1 ≤ w2)
    (h : HasWidthRefutation F w1) : HasWidthRefutation F w2 := by
  rcases h with ⟨π, hv, hb, hw⟩
  exact ⟨π, hv, hb, fun C hC => ⟨(hw C hC).1, Nat.le_trans (hw C hC).2 hle⟩⟩

/-! ## Section 2: Elementary List & Bitmask Helpers (100% Constructive) -/

theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ (L : List α), L.Nodup → (L.filter p).Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    simp only [List.filter_cons]
    cases p a
    · exact ih hrest
    · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, ih hrest⟩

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

def bitAt (x i : Nat) : Bool := ((x / 2 ^ i) % 2 == 1)

def toMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => toMask k f + if f k then 2 ^ k else 0

theorem toMask_lt (n : Nat) (f : Nat → Bool) : toMask n f < 2 ^ n := by
  induction n with
  | zero => simp [toMask]
  | succ k ih =>
    simp only [toMask, Nat.pow_succ]
    cases f k <;> simp <;> omega

theorem bitAt_toMask (n : Nat) (f : Nat → Bool) :
    ∀ i < n, bitAt (toMask n f) i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [toMask]
    by_cases hik : i = k
    · subst hik
      have hlt : toMask i f < 2 ^ i := toMask_lt i f
      have hpos : 2 ^ i > 0 := Nat.pow_pos (by omega)
      simp only [bitAt]
      cases hfi : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hdiv : toMask i f / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv]; rfl
      · simp only [↓reduceIte]
        have hdiv : (toMask i f + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
        rw [hdiv]; rfl
    · have hilt : i < k := by omega
      have hsub := ih i hilt
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hsub
      · simp only [↓reduceIte]
        -- `2^k = 2^i * (2 * 2^(k - 1 - i))`, so adding `2^k` shifts quotient by an EVEN integer!
        have hpow_eq : 2 ^ k = (2 * 2 ^ (k - 1 - i)) * 2 ^ i := by
          have hk_eq : k = (k - 1 - i) + 1 + i := by omega
          conv => lhs; rw [hk_eq]
          rw [Nat.pow_add, Nat.pow_succ]
          ac_rfl
        have hpos : 2 ^ i > 0 := Nat.pow_pos (by omega)
        simp only [bitAt] at hsub ⊢
        rw [hpow_eq, Nat.add_mul_div_right _ _ hpos]
        have hmod : (toMask k f / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (toMask k f / 2 ^ i) % 2 := by
          omega
        rw [hmod]
        exact hsub

/-! ## Section 3: Tseitin Graph, Edge Parities, Handshaking Lemma & Tseitin CNF -/

/-! ## Section 7: Self-Contained BSW General DAG Tradeoff & End-to-End 3-SAT Exponential Lower Bound -/

def rmLit (ℓ : Lit) (C : Clause) : Clause := C.filter (fun u => !(u == ℓ))

theorem mem_rmLit (ℓ u : Lit) (C : Clause) : u ∈ rmLit ℓ C ↔ u ∈ C ∧ u ≠ ℓ := by
  simp [rmLit, List.mem_filter]

theorem rmLit_nodup (ℓ : Lit) (C : Clause) (h : C.Nodup) : (rmLit ℓ C).Nodup :=
  list_nodup_filter _ C h

theorem rmLit_length_le (ℓ : Lit) (C : Clause) : (rmLit ℓ C).length ≤ C.length :=
  List.length_filter_le _ C

def restrictProof (π : List Clause) (ℓ : Lit) : List Clause :=
  (π.filter (fun C => !(decide (ℓ ∈ C)))).map (rmLit (negLit ℓ))

abbrev restrictCNF := restrictProof

theorem mem_restrictProof_iff (π : List Clause) (ℓ : Lit) (D : Clause) :
    D ∈ restrictProof π ℓ ↔ ∃ C ∈ π, ℓ ∉ C ∧ rmLit (negLit ℓ) C = D := by
  simp [restrictProof, List.mem_map, List.mem_filter, and_assoc]

theorem restrictProof_valid (F : CNF) (ℓ : Lit) :
    ∀ (π prev : List Clause), ValidDagFrom F prev π →
      ValidDagFrom (restrictCNF F ℓ) (restrictProof prev ℓ) (restrictProof π ℓ) := by
  intro π
  induction π with
  | nil => intro _ _; trivial
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩
    simp only [restrictProof, List.filter_cons]
    by_cases hℓC : ℓ ∈ C
    · simp only [decide_eq_true hℓC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h := ih (C :: prev) hrest
      simp only [restrictProof, List.filter_cons, decide_eq_true hℓC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    · simp only [decide_eq_false hℓC, Bool.not_false, ↓reduceIte, List.map_cons]
      have hstep' : IsResStep (restrictCNF F ℓ) (restrictProof prev ℓ) (rmLit (negLit ℓ) C) := by
        cases hstep with
        | axiomSub D hD hsub =>
          have hℓD : ℓ ∉ D := fun hm => hℓC (hsub ℓ hm)
          exact .axiomSub (rmLit (negLit ℓ) D)
            ((mem_restrictProof_iff F ℓ _).mpr ⟨D, hD, hℓD, rfl⟩)
            (fun u hu => by
              rcases (mem_rmLit (negLit ℓ) u D).mp hu with ⟨huD, hne⟩
              exact (mem_rmLit (negLit ℓ) u C).mpr ⟨hsub u huD, hne⟩)
        | weaken A hA hsub =>
          have hℓA : ℓ ∉ A := fun hm => hℓC (hsub ℓ hm)
          exact .weaken (rmLit (negLit ℓ) A)
            ((mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hℓA, rfl⟩)
            (fun u hu => by
              rcases (mem_rmLit (negLit ℓ) u A).mp hu with ⟨huA, hne⟩
              exact (mem_rmLit (negLit ℓ) u C).mpr ⟨hsub u huA, hne⟩)
        | resolve A B hA hB u hsA hsB =>
          by_cases huℓ : u = ℓ
          · subst u
            have hℓB : ℓ ∉ B := fun hm => hℓC (hsB ℓ hm (Ne.symm (negLit_ne_self ℓ)))
            exact .weaken (rmLit (negLit ℓ) B)
              ((mem_restrictProof_iff prev ℓ _).mpr ⟨B, hB, hℓB, rfl⟩)
              (fun x hx => by
                rcases (mem_rmLit (negLit ℓ) x B).mp hx with ⟨hxB, hne⟩
                exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsB x hxB hne, hne⟩)
          · by_cases huneg : u = negLit ℓ
            · subst u
              have hℓA : ℓ ∉ A := fun hm => hℓC (hsA ℓ hm (Ne.symm (negLit_ne_self ℓ)))
              exact .weaken (rmLit (negLit ℓ) A)
                ((mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hℓA, rfl⟩)
                (fun x hx => by
                  rcases (mem_rmLit (negLit ℓ) x A).mp hx with ⟨hxA, hne⟩
                  exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsA x hxA hne, hne⟩)
            · have hℓA : ℓ ∉ A := fun hm => hℓC (hsA ℓ hm (Ne.symm huℓ))
              have hℓB : ℓ ∉ B := fun hm => hℓC (hsB ℓ hm (fun heq => huneg (by rw [← negLit_invol u, ← heq])))
              exact .resolve (rmLit (negLit ℓ) A) (rmLit (negLit ℓ) B)
                ((mem_restrictProof_iff prev ℓ _).mpr ⟨A, hA, hℓA, rfl⟩)
                ((mem_restrictProof_iff prev ℓ _).mpr ⟨B, hB, hℓB, rfl⟩) u
                (fun x hx hne => by
                  rcases (mem_rmLit (negLit ℓ) x A).mp hx with ⟨hxA, hnen⟩
                  exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsA x hxA hne, hnen⟩)
                (fun x hx hne => by
                  rcases (mem_rmLit (negLit ℓ) x B).mp hx with ⟨hxB, hnen⟩
                  exact (mem_rmLit (negLit ℓ) x C).mpr ⟨hsB x hxB hne, hnen⟩)
      have hrest' := ih (C :: prev) hrest
      simp only [restrictProof, List.filter_cons, decide_eq_false hℓC, Bool.not_false, ↓reduceIte, List.map_cons] at hrest'
      exact ⟨hstep', hrest'⟩

def addLit (ℓ : Lit) (C : Clause) : Clause :=
  if decide (ℓ ∈ C) then C else ℓ :: C

theorem mem_addLit (ℓ u : Lit) (C : Clause) : u ∈ addLit ℓ C ↔ u = ℓ ∨ u ∈ C := by
  unfold addLit
  by_cases h : ℓ ∈ C
  · simp [h]; rintro rfl; exact h
  · simp [h]

theorem addLit_nodup (ℓ : Lit) (C : Clause) (h : C.Nodup) : (addLit ℓ C).Nodup := by
  unfold addLit
  by_cases hmem : ℓ ∈ C
  · simp [hmem, h]
  · simp [hmem, List.nodup_cons.mpr ⟨hmem, h⟩]

theorem addLit_length_le (ℓ : Lit) (C : Clause) : (addLit ℓ C).length ≤ C.length + 1 := by
  unfold addLit
  by_cases hmem : ℓ ∈ C
  · simp [hmem]
  · simp [hmem]

theorem liftProof_valid (F : CNF) (ℓ : Lit) :
    ∀ (π prev : List Clause), ValidDagFrom (restrictCNF F ℓ) prev π →
      ValidDagFrom F (prev.map (addLit (negLit ℓ))) (π.map (addLit (negLit ℓ))) := by
  intro π
  induction π with
  | nil => intro _ _; trivial
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩
    simp only [List.map_cons]
    have hstep' : IsResStep F (prev.map (addLit (negLit ℓ))) (addLit (negLit ℓ) C) := by
      cases hstep with
      | axiomSub D hD hsub =>
        rcases (mem_restrictProof_iff F ℓ D).mp hD with ⟨D0, hD0, _, rfl⟩
        refine .axiomSub D0 hD0 (fun x hx => ?_)
        apply (mem_addLit (negLit ℓ) x C).mpr
        by_cases hxn : x = negLit ℓ
        · exact Or.inl hxn
        · exact Or.inr (hsub x ((mem_rmLit (negLit ℓ) x D0).mpr ⟨hx, hxn⟩))
      | weaken A hA hsub =>
        refine .weaken (addLit (negLit ℓ) A) (List.mem_map.mpr ⟨A, hA, rfl⟩) (fun x hx => ?_)
        rcases (mem_addLit (negLit ℓ) x A).mp hx with rfl | hxA
        · exact (mem_addLit (negLit ℓ) (negLit ℓ) C).mpr (Or.inl rfl)
        · exact (mem_addLit (negLit ℓ) x C).mpr (Or.inr (hsub x hxA))
      | resolve A B hA hB u hsA hsB =>
        refine .resolve (addLit (negLit ℓ) A) (addLit (negLit ℓ) B)
          (List.mem_map.mpr ⟨A, hA, rfl⟩) (List.mem_map.mpr ⟨B, hB, rfl⟩) u
          (fun x hx hne => ?_) (fun x hx hne => ?_)
        · rcases (mem_addLit (negLit ℓ) x A).mp hx with rfl | hxA
          · exact (mem_addLit (negLit ℓ) (negLit ℓ) C).mpr (Or.inl rfl)
          · exact (mem_addLit (negLit ℓ) x C).mpr (Or.inr (hsA x hxA hne))
        · rcases (mem_addLit (negLit ℓ) x B).mp hx with rfl | hxB
          · exact (mem_addLit (negLit ℓ) (negLit ℓ) C).mpr (Or.inl rfl)
          · exact (mem_addLit (negLit ℓ) x C).mpr (Or.inr (hsB x hxB hne))
    have hrest' := ih (C :: prev) hrest
    simpa [List.map_cons] using And.intro hstep' hrest'

def isSubRmB (ℓ : Lit) (D C : Clause) : Bool :=
  D.all (fun x => (x == ℓ) || decide (x ∈ C))

def chainUnitClause (F : CNF) (ℓ : Lit) (C : Clause) : List Clause :=
  match F.find? (fun D => !(decide (negLit ℓ ∈ D)) && isSubRmB ℓ D C) with
  | some D => [D, C]
  | none => [C]

theorem mem_chainUnitClause_self (F : CNF) (ℓ : Lit) (C : Clause) :
    C ∈ chainUnitClause F ℓ C := by
  unfold chainUnitClause
  cases F.find? _ <;> simp

theorem chainUnit_valid (F : CNF) (ℓ : Lit) :
    ∀ (π prev : List Clause),
      [negLit ℓ] ∈ prev →
      ValidDagFrom (restrictCNF F (negLit ℓ)) prev π →
      ValidDagFrom F prev (π.flatMap (chainUnitClause F ℓ)) := by
  intro π
  induction π with
  | nil => intro _ _ _; trivial
  | cons C rest ih =>
    intro prev hunit ⟨hstep, hrest⟩
    simp only [List.flatMap_cons]
    unfold chainUnitClause
    cases hfind : F.find? (fun D => !(decide (negLit ℓ ∈ D)) && isSubRmB ℓ D C) with
    | some D =>
      have hDmem : D ∈ F := List.mem_of_find?_eq_some hfind
      have hDp := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDp
      have hsubD : ∀ x ∈ D, x ≠ ℓ → x ∈ C := by
        intro x hx hne
        have hall := List.all_eq_true.mp hDp.2 x hx
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
        rcases hall with rfl | hxC
        · exact absurd rfl hne
        · exact hxC
      have hstepD : IsResStep F prev D := .axiomSub D hDmem (fun _ hx => hx)
      have hstepC : IsResStep F (D :: prev) C :=
        .resolve D [negLit ℓ] List.mem_cons_self (List.mem_cons_of_mem D hunit) ℓ
          hsubD (fun x hx hne => by simp at hx; exact absurd hx hne)
      have hrest' := ih (C :: prev) (List.mem_cons_of_mem C hunit) hrest
      have hrest'' : ValidDagFrom F (C :: D :: prev) (rest.flatMap (chainUnitClause F ℓ)) :=
        validDagFrom_mono (fun A hA => by
          rcases List.mem_cons.mp hA with rfl | hp
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem C (List.mem_cons_of_mem D hp)) _ hrest'
      exact ⟨hstepD, hstepC, hrest''⟩
    | none =>
      have hstepC : IsResStep F prev C := by
        cases hstep with
        | axiomSub E hE hsub =>
          exfalso
          rcases (mem_restrictProof_iff F (negLit ℓ) E).mp hE with ⟨D0, hD0, hnot, rfl⟩
          rw [negLit_invol] at hsub
          have hcond : (!(decide (negLit ℓ ∈ D0)) && isSubRmB ℓ D0 C) = true := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            refine ⟨hnot, List.all_eq_true.mpr (fun x hx => ?_)⟩
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
            by_cases hxℓ : x = ℓ
            · exact Or.inl hxℓ
            · exact Or.inr (hsub x ((mem_rmLit ℓ x D0).mpr ⟨hx, hxℓ⟩))
          have hnone := List.find?_eq_none.mp hfind D0 hD0
          rw [hcond] at hnone; exact hnone rfl
        | weaken A hA hsub => exact .weaken A hA hsub
        | resolve A B hA hB u hsA hsB => exact .resolve A B hA hB u hsA hsB
      exact ⟨hstepC, ih (C :: prev) (List.mem_cons_of_mem C hunit) hrest⟩

theorem combine_refutations (F : CNF) (w0 w : Nat) (ℓ : Lit)
    (hF : ∀ D ∈ F, D.Nodup ∧ D.length ≤ w0) (hw0 : w0 ≤ w)
    (h1 : HasWidthRefutation (restrictCNF F ℓ) (w - 1)) (hw1 : w ≥ 1)
    (h2 : HasWidthRefutation (restrictCNF F (negLit ℓ)) w) :
    HasWidthRefutation F w := by
  rcases h1 with ⟨π1, hv1, hb1, hw1p⟩
  rcases h2 with ⟨π2, hv2, hb2, hw2p⟩
  let π1' := π1.map (addLit (negLit ℓ))
  let π2' := π2.flatMap (chainUnitClause F ℓ)
  have hv1' : ValidDagProof F π1' := liftProof_valid F ℓ π1 [] hv1
  have hunit : [negLit ℓ] ∈ π1'.reverse := by
    apply List.mem_reverse.mpr
    exact List.mem_map.mpr ⟨[], hb1, by simp [addLit]⟩
  have hv2_prev : ValidDagFrom (restrictCNF F (negLit ℓ)) π1'.reverse π2 :=
    validDagFrom_mono (fun _ h => by cases h) π2 hv2
  have hv2' : ValidDagFrom F π1'.reverse π2' := chainUnit_valid F ℓ π2 π1'.reverse hunit hv2_prev
  have hcomb : ValidDagProof F (π1' ++ π2') := by
    have := validDagFrom_append π1' π2' [] hv1' (by simpa using hv2')
    exact this
  refine ⟨π1' ++ π2', hcomb, ?_, ?_⟩
  · exact List.mem_append_right π1' (List.mem_flatMap.mpr ⟨[], hb2, mem_chainUnitClause_self F ℓ []⟩)
  · intro C hC
    rcases List.mem_append.mp hC with hC1 | hC2
    · rcases List.mem_map.mp hC1 with ⟨A, hA, rfl⟩
      rcases hw1p A hA with ⟨hAnd, hAlen⟩
      exact ⟨addLit_nodup _ A hAnd, by have := addLit_length_le (negLit ℓ) A; omega⟩
    · rcases List.mem_flatMap.mp hC2 with ⟨A, hA, hCA⟩
      unfold chainUnitClause at hCA
      cases hfind : F.find? (fun D => !(decide (negLit ℓ ∈ D)) && isSubRmB ℓ D A) with
      | some D =>
        rw [hfind] at hCA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hCA
        rcases hCA with hCD | hCA'
        · rw [hCD]
          rcases hF D (List.mem_of_find?_eq_some hfind) with ⟨hDnd, hDlen⟩
          exact ⟨hDnd, Nat.le_trans hDlen hw0⟩
        · rw [hCA']; exact hw2p A hA
      | none =>
        rw [hfind] at hCA
        simp only [List.mem_singleton] at hCA
        rw [hCA]
        exact hw2p A hA

def countLit (P : List Clause) (ℓ : Lit) : Nat :=
  (P.filter (fun C => decide (ℓ ∈ C))).length

def sumClauseLengths (P : List Clause) : Nat :=
  P.foldr (fun C acc => C.length + acc) 0

def sumCounts (L : List Lit) (P : List Clause) : Nat :=
  L.foldr (fun ℓ acc => countLit P ℓ + acc) 0

def allLits (V : List Nat) : List Lit :=
  V.flatMap (fun v => [(v, true), (v, false)])

theorem allLits_length (V : List Nat) : (allLits V).length = 2 * V.length := by
  induction V with
  | nil => rfl
  | cons v rest ih =>
    simp only [allLits, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem mem_allLits_iff (V : List Nat) (ℓ : Lit) : ℓ ∈ allLits V ↔ ℓ.1 ∈ V := by
  simp only [allLits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, hv, h | h⟩ <;> (rw [h]; exact hv)
  · intro hv
    rcases ℓ with ⟨v, p⟩
    refine ⟨v, hv, ?_⟩
    cases p
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem allLits_nodup (V : List Nat) (hnd : V.Nodup) : (allLits V).Nodup := by
  induction V with
  | nil => exact List.nodup_nil
  | cons v rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv, hrest⟩
    simp only [allLits, List.flatMap_cons]
    refine list_nodup_append [(v, true), (v, false)] (allLits rest) ?_ (ih hrest) ?_
    · exact List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    · intro x hx hm
      have hxv : x.1 ∈ rest := (mem_allLits_iff rest x).mp hm
      simp at hx
      rcases hx with rfl | rfl <;> exact hv hxv

theorem sumCounts_cons_clause (L : List Lit) (C : Clause) (P : List Clause) :
    sumCounts L (C :: P) = (L.filter (fun ℓ => decide (ℓ ∈ C))).length + sumCounts L P := by
  induction L with
  | nil => rfl
  | cons ℓ rest ih =>
    simp only [sumCounts, List.foldr_cons, countLit, List.filter_cons] at ih ⊢
    cases hmem : decide (ℓ ∈ C) <;> simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem sumCounts_eq_sumClauseLengths (V : List Nat) (hVnd : V.Nodup)
    (P : List Clause) (hP : ∀ C ∈ P, C.Nodup ∧ ∀ u ∈ C, u.1 ∈ V) :
    sumCounts (allLits V) P = sumClauseLengths P := by
  induction P with
  | nil =>
    have h0 : ∀ L : List Lit, sumCounts L [] = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons ℓ _ ih => simp only [sumCounts, List.foldr_cons] at ih ⊢; have hc : countLit [] ℓ = 0 := rfl; rw [hc, Nat.zero_add]; exact ih
    exact h0 (allLits V)
  | cons C rest ih =>
    rw [sumCounts_cons_clause, ih (fun D hD => hP D (List.mem_cons_of_mem C hD))]
    simp only [sumClauseLengths, List.foldr_cons]
    rcases hP C List.mem_cons_self with ⟨hCnd, hCvars⟩
    have h1 : ((allLits V).filter (fun ℓ => decide (ℓ ∈ C))).length ≤ C.length :=
      nodup_subset_length_le _ C (list_nodup_filter _ _ (allLits_nodup V hVnd))
        (fun ℓ hℓ => of_decide_eq_true (List.mem_filter.mp hℓ).2)
    have h2 : C.length ≤ ((allLits V).filter (fun ℓ => decide (ℓ ∈ C))).length :=
      nodup_subset_length_le C _ hCnd
        (fun ℓ hℓ => List.mem_filter.mpr ⟨(mem_allLits_iff V ℓ).mpr (hCvars ℓ hℓ), decide_eq_true hℓ⟩)
    omega

theorem exists_ge_avg_lit (L : List Lit) (P : List Clause) (hL : L ≠ []) :
    ∃ ℓ ∈ L, L.length * countLit P ℓ ≥ sumCounts L P := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      simp [sumCounts]
    | cons b bs =>
      rcases ih (by intro h; cases h) with ⟨ℓ, hℓ, havg⟩
      by_cases hca : countLit P a ≥ countLit P ℓ
      · refine ⟨a, List.mem_cons_self, ?_⟩
        simp only [sumCounts, List.foldr_cons, List.length_cons] at havg ⊢
        have hmul : (bs.length + 1) * countLit P ℓ ≤ (bs.length + 1) * countLit P a :=
          Nat.mul_le_mul_left _ hca
        have hsum_le : (b :: bs).foldr (fun x acc => countLit P x + acc) 0 ≤ (bs.length + 1) * countLit P ℓ := havg
        rw [Nat.succ_mul]; omega
      · refine ⟨ℓ, List.mem_cons_of_mem a hℓ, ?_⟩
        simp only [sumCounts, List.foldr_cons, List.length_cons] at havg ⊢
        rw [Nat.succ_mul]; omega

theorem exists_popular_lit (N d : Nat) (V : List Nat) (hVnd : V.Nodup) (hVN : V.length ≤ N)
    (P : List Clause) (hPne : P ≠ [])
    (hP : ∀ C ∈ P, C.Nodup ∧ C.length > d ∧ ∀ u ∈ C, u.1 ∈ V) :
    ∃ ℓ ∈ allLits V, 2 * N * countLit P ℓ ≥ (d + 1) * P.length := by
  have hLne : allLits V ≠ [] := by
    cases P with
    | nil => exact absurd rfl hPne
    | cons C _ =>
      rcases hP C List.mem_cons_self with ⟨_, hgt, hvars⟩
      cases C with
      | nil => simp at hgt
      | cons u _ =>
        intro hempty
        have hm : u ∈ allLits V := (mem_allLits_iff V u).mpr (hvars u List.mem_cons_self)
        rw [hempty] at hm; cases hm
  rcases exists_ge_avg_lit (allLits V) P hLne with ⟨ℓ, hℓ, havg⟩
  refine ⟨ℓ, hℓ, ?_⟩
  rw [allLits_length V, sumCounts_eq_sumClauseLengths V hVnd P (fun C hC => ⟨(hP C hC).1, (hP C hC).2.2⟩)] at havg
  have hsum_ge : sumClauseLengths P ≥ (d + 1) * P.length := by
    have hgen : ∀ Q : List Clause, (∀ C ∈ Q, C.length > d) → sumClauseLengths Q ≥ (d + 1) * Q.length := by
      intro Q
      induction Q with
      | nil => intro _; simp [sumClauseLengths]
      | cons C rest ih =>
        intro hQ
        simp only [sumClauseLengths, List.foldr_cons, List.length_cons]
        have hC := hQ C List.mem_cons_self
        have hr := ih (fun D hD => hQ D (List.mem_cons_of_mem C hD))
        simp only [sumClauseLengths] at hr
        rw [Nat.mul_succ]; omega
    exact hgen P (fun C hC => (hP C hC).2.1)
  have hmul_le : 2 * V.length * countLit P ℓ ≤ 2 * N * countLit P ℓ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hVN)
  omega

def wideClauses (d : Nat) (π : List Clause) : List Clause :=
  π.filter (fun C => decide (C.length > d))

theorem restrictProof_wide_le_minus_count (d : Nat) (π : List Clause) (ℓ : Lit) :
    (wideClauses d (restrictProof π ℓ)).length + countLit (wideClauses d π) ℓ ≤
    (wideClauses d π).length := by
  induction π with
  | nil => simp [wideClauses, restrictProof, countLit]
  | cons C rest ih =>
    simp only [wideClauses, restrictProof, countLit, List.filter_cons] at ih ⊢
    cases hℓC : decide (ℓ ∈ C)
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.filter_cons]
      have hlen_le := rmLit_length_le (negLit ℓ) C
      cases hbig : decide (C.length > d) <;> cases hbig' : decide ((rmLit (negLit ℓ) C).length > d)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exfalso
        have h1 := of_decide_eq_false hbig
        have h2 := of_decide_eq_true hbig'
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hbig : decide (C.length > d)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.filter_cons, hℓC, List.length_cons]; omega

theorem restrictProof_wide_le (d : Nat) (π : List Clause) (ℓ : Lit) :
    (wideClauses d (restrictProof π ℓ)).length ≤ (wideClauses d π).length := by
  have := restrictProof_wide_le_minus_count d π ℓ; omega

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
    refine ⟨π, hval, hbot, fun C hC => ⟨(hπ C hC).1, ?_⟩⟩
    cases C with
    | nil => exact Nat.zero_le _
    | cons u _ => cases (hπ (u :: _) hC).2 u List.mem_cons_self
  | succ vb ihv =>
    intro a V F π hVlen hVnd hVN hF hval hbot hπ hsmall
    cases hwc : wideClauses d π with
    | nil =>
      refine ⟨π, hval, hbot, fun C hC => ⟨(hπ C hC).1, ?_⟩⟩
      have hnotw : decide (C.length > d) = false := by
        cases hdC : decide (C.length > d) with
        | false => rfl
        | true =>
          have hmem : C ∈ wideClauses d π := List.mem_filter.mpr ⟨hC, hdC⟩
          rw [hwc] at hmem; cases hmem
      have hle : C.length ≤ d := by have := of_decide_eq_false hnotw; omega
      have := Nat.le_max_right w0 d
      omega
    | cons C0 rest0 =>
      cases a with
      | zero => rw [hwc] at hsmall; simp at hsmall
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
        rcases hrestr_props (negLit ℓ) rfl with ⟨hF2, hv2, hbot2, hπ2⟩
        have hshrink2 : (wideClauses d (restrictProof π (negLit ℓ))).length * (2 * N - d) ^ (k + 1) < (2 * N) ^ (k + 1) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (restrictProof_wide_le d π (negLit ℓ))) hsmall
        have hW2 : HasWidthRefutation (restrictCNF F (negLit ℓ)) (max w0 d + (k + 1)) :=
          ihv (k + 1) V' (restrictCNF F (negLit ℓ)) (restrictProof π (negLit ℓ)) (by omega) hV'_nd (by omega)
            hF2 hv2 hbot2 hπ2 hshrink2
        have hw0_le : w0 ≤ max w0 d + (k + 1) := by
          have := Nat.le_max_left w0 d; omega
        have hsub_eq : max w0 d + (k + 1) - 1 = max w0 d + k := by omega
        exact combine_refutations F w0 (max w0 d + (k + 1)) ℓ
          (fun C hC => ⟨(hF C hC).1, (hF C hC).2.1⟩) hw0_le (by rwa [hsub_eq]) (by omega) hW2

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

/-! ==========================================================================
    SECTION 3: BIPARTITE GRAPH PIGEONHOLE PRINCIPLE (`BipPHPGraph`, `gphpCNF`)
               AND CONSTRUCTIVE PIGEONHOLE UNSATISFIABILITY
    ========================================================================== -/

/-- A bipartite graph `G = (L, R, E)` with `numPigeons` left vertices (pigeons `0..m-1`),
    `numHoles` right vertices (holes `0..n-1`), and `numEdges` edges `0..E-1`. -/
structure BipPHPGraph where
  numPigeons  : Nat
  numHoles    : Nat
  numEdges    : Nat
  pigeon      : Nat → Nat
  hole        : Nat → Nat
  pigeonEdges : Nat → List Nat
  hpigeon_lt  : ∀ e < numEdges, pigeon e < numPigeons
  hhole_lt    : ∀ e < numEdges, hole e < numHoles
  hpe_nd      : ∀ i < numPigeons, (pigeonEdges i).Nodup
  hpe_lt      : ∀ i < numPigeons, ∀ e ∈ pigeonEdges i, e < numEdges
  hpe_iff     : ∀ i < numPigeons, ∀ e < numEdges, e ∈ pigeonEdges i ↔ pigeon e = i

/-- Pigeon axiom for pigeon `i`: `⋁_{e ∈ pigeonEdges i} x_e`. -/
def pigeonClause (G : BipPHPGraph) (i : Nat) : Clause :=
  (G.pigeonEdges i).map (fun e => (e, true))

/-- All hole axioms: `¬x_{e1} ∨ ¬x_{e2}` for all `e1 < e2 < numEdges` sharing a hole. -/
def holeClauses (G : BipPHPGraph) : CNF :=
  (List.range G.numEdges).flatMap (fun e1 =>
    (List.range G.numEdges).filterMap (fun e2 =>
      if e1 < e2 && G.hole e1 == G.hole e2 then
        some [(e1, false), (e2, false)]
      else none))

/-- Complete Graph Pigeonhole CNF formula `G-PHP`. -/
def gphpCNF (G : BipPHPGraph) : CNF :=
  ((List.range G.numPigeons).map (pigeonClause G)) ++ holeClauses G

theorem pigeonClause_nodup (G : BipPHPGraph) (i : Nat) (hi : i < G.numPigeons) :
    (pigeonClause G i).Nodup := by
  have hgen : ∀ L : List Nat, L.Nodup → (L.map (fun e => (e, true))).Nodup := by
    intro L; induction L with
    | nil => intro _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
      injection heq with hba _; subst hba; exact ha hb
  exact hgen (G.pigeonEdges i) (G.hpe_nd i hi)

theorem gphpCNF_clause_props (G : BipPHPGraph) (Δ : Nat)
    (hdeg : ∀ i < G.numPigeons, (G.pigeonEdges i).length ≤ Δ) (hΔ2 : Δ ≥ 2) :
    ∀ C ∈ gphpCNF G, C.Nodup ∧ C.length ≤ Δ ∧ ∀ u ∈ C, u.1 < G.numEdges := by
  intro C hC
  rcases List.mem_append.mp hC with hP | hH
  · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
    have hilt := List.mem_range.mp hi
    refine ⟨pigeonClause_nodup G i hilt, ?_, ?_⟩
    · simp only [pigeonClause, List.length_map]; exact hdeg i hilt
    · intro u hu
      rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      exact G.hpe_lt i hilt e he
  · unfold holeClauses at hH
    rcases List.mem_flatMap.mp hH with ⟨e1, he1, hH2⟩
    rcases List.mem_filterMap.mp hH2 with ⟨e2, he2, hopt⟩
    have he1lt := List.mem_range.mp he1
    have he2lt := List.mem_range.mp he2
    cases hcond : (decide (e1 < e2) && (G.hole e1 == G.hole e2))
    · simp [hcond] at hopt
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      simp only [hcond.1, hcond.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hopt
      subst hopt
      refine ⟨?_, by simp; omega, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        simp only [List.mem_singleton, Prod.mk.injEq, and_true]; omega
      · intro u hu
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact he1lt
        · exact he2lt

def HoleSat (G : BipPHPGraph) (α : Nat → Bool) : Bool :=
  (List.range G.numEdges).all (fun e1 =>
    (List.range G.numEdges).all (fun e2 =>
      if e1 != e2 && G.hole e1 == G.hole e2 then !(α e1 && α e2) else true))

def PigeonSat (G : BipPHPGraph) (i : Nat) (α : Nat → Bool) : Bool :=
  (G.pigeonEdges i).any (fun e => α e)

theorem holeSat_eq_true_iff (G : BipPHPGraph) (α : Nat → Bool) :
    HoleSat G α = true ↔
    ∀ e1 < G.numEdges, ∀ e2 < G.numEdges, e1 ≠ e2 → G.hole e1 = G.hole e2 →
      ¬(α e1 = true ∧ α e2 = true) := by
  simp only [HoleSat, List.all_eq_true, List.mem_range]
  constructor
  · intro h e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
    have hchk := h e1 he1 e2 he2
    have hbne : (e1 != e2) = true := by simp [hne]
    have hbh : (G.hole e1 == G.hole e2) = true := beq_iff_eq.mpr hhole
    simp only [hbne, hbh, Bool.and_self, ↓reduceIte, h1, h2, Bool.and_true, Bool.not_true] at hchk
    cases hchk
  · intro h e1 he1 e2 he2
    by_cases hcond : e1 ≠ e2 ∧ G.hole e1 = G.hole e2
    · have hbne : (e1 != e2) = true := by simp [hcond.1]
      have hbh : (G.hole e1 == G.hole e2) = true := beq_iff_eq.mpr hcond.2
      simp only [hbne, hbh, Bool.and_self, ↓reduceIte]
      cases h1 : α e1 <;> cases h2 : α e2
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨h1, h2⟩ (h e1 he1 e2 he2 hcond.1 hcond.2)
    · have hbf : (e1 != e2 && (G.hole e1 == G.hole e2)) = false := by
        cases hne : (e1 != e2)
        · rfl
        · cases hh : (G.hole e1 == G.hole e2)
          · rfl
          · exfalso
            have h1 : e1 ≠ e2 := by simp at hne; exact hne
            have h2 : G.hole e1 = G.hole e2 := beq_iff_eq.mp hh
            exact hcond ⟨h1, h2⟩
      simp [hbf]

theorem evalClause_pigeonClause_iff (G : BipPHPGraph) (i : Nat) (α : Nat → Bool) :
    evalClause α (pigeonClause G i) = true ↔ PigeonSat G i α = true := by
  simp only [evalClause, pigeonClause, PigeonSat, List.any_eq_true, List.mem_map, evalLit]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, ht⟩; exact ⟨e, he, by simpa using ht⟩
  · rintro ⟨e, he, ht⟩; exact ⟨(e, true), ⟨e, he, rfl⟩, by simpa using ht⟩

theorem evalCNF_holeClauses_iff (G : BipPHPGraph) (α : Nat → Bool) :
    evalCNF α (holeClauses G) = true ↔ HoleSat G α = true := by
  rw [holeSat_eq_true_iff]
  simp only [evalCNF, holeClauses, List.all_eq_true, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · intro h e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hok := h [(e1, false), (e2, false)] ⟨e1, he1, e2, he2, by simp [hlt, hhole]⟩
      simp [evalClause, evalLit, h1, h2] at hok
    · have hok := h [(e2, false), (e1, false)] ⟨e2, he2, e1, he1, by simp [hgt, hhole.symm]⟩
      simp [evalClause, evalLit, h1, h2] at hok
  · rintro h C ⟨e1, he1, e2, he2, hopt⟩
    cases hcond : (decide (e1 < e2) && (G.hole e1 == G.hole e2))
    · simp [hcond] at hopt
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      simp only [hcond.1, hcond.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hopt
      subst hopt
      cases h1 : α e1 <;> cases h2 : α e2
      · simp [evalClause, evalLit, h1]
      · simp [evalClause, evalLit, h1]
      · simp [evalClause, evalLit, h2]
      · exact absurd ⟨h1, h2⟩ (h e1 he1 e2 he2 (by omega) hcond.2)

theorem evalCNF_gphpCNF_iff (G : BipPHPGraph) (α : Nat → Bool) :
    evalCNF α (gphpCNF G) = true ↔
    (∀ i < G.numPigeons, PigeonSat G i α = true) ∧ HoleSat G α = true := by
  simp only [gphpCNF, evalCNF, List.all_append, Bool.and_eq_true]
  constructor
  · rintro ⟨hP, hH⟩
    refine ⟨fun i hi => ?_, (evalCNF_holeClauses_iff G α).mp hH⟩
    have hcl := List.all_eq_true.mp hP (pigeonClause G i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact (evalClause_pigeonClause_iff G i α).mp hcl
  · rintro ⟨hP, hH⟩
    refine ⟨List.all_eq_true.mpr (fun C hC => ?_), (evalCNF_holeClauses_iff G α).mpr hH⟩
    rcases List.mem_map.mp hC with ⟨i, hi, rfl⟩
    exact (evalClause_pigeonClause_iff G i α).mpr (hP i (List.mem_range.mp hi))

/-- Constructive Pigeonhole Principle: any `Nodup` list of natural numbers `< n` has length `≤ n`. -/
theorem nodup_lt_length_le : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro L _ hlt
    cases L with
    | nil => simp
    | cons x _ => have := hlt x List.mem_cons_self; omega
  | succ n' ih =>
    intro L hnd hlt
    have hsub := ih (L.filter (fun x => !(x == n'))) (list_nodup_filter _ L hnd) (by
      intro x hx; rcases List.mem_filter.mp hx with ⟨hxL, hne⟩
      have := hlt x hxL; have hxne : x ≠ n' := by intro heq; subst heq; simp at hne
      omega)
    by_cases hnL : n' ∈ L
    · have hdrop : (L.filter (fun x => !(x == n'))).length + 1 = L.length := by
        have hgen : ∀ R : List Nat, R.Nodup → n' ∈ R → (R.filter (fun x => !(x == n'))).length + 1 = R.length := by
          intro R; induction R with
          | nil => intro _ hm; cases hm
          | cons a rest ihR =>
            intro hnd' hm
            rcases List.nodup_cons.mp hnd' with ⟨ha, hrest⟩
            simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp hm with rfl | hmr
            · have haux : ∀ Q : List Nat, n' ∉ Q → Q.filter (fun x => !(x == n')) = Q := by
                intro Q; induction Q with
                | nil => intro _; rfl
                | cons z zs ihz =>
                  intro hnot
                  have hne : z ≠ n' := fun heq => hnot (heq ▸ List.mem_cons_self)
                  have hbeq : (z == n') = false := beq_false_of_ne hne
                  simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                  congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
              simp [haux rest ha]
            · have hne : a ≠ n' := fun heq => ha (heq ▸ hmr)
              have hbeq : (a == n') = false := beq_false_of_ne hne
              simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
              have := ihR hrest hmr; omega
        exact hgen L hnd hnL
      omega
    · have heq : L.filter (fun x => !(x == n')) = L := by
        have haux : ∀ Q : List Nat, n' ∉ Q → Q.filter (fun x => !(x == n')) = Q := by
          intro Q; induction Q with
          | nil => intro _; rfl
          | cons z zs ihz =>
            intro hnot
            have hne : z ≠ n' := fun heq => hnot (heq ▸ List.mem_cons_self)
            have hbeq : (z == n') = false := beq_false_of_ne hne
            simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
            congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
        exact haux L hnL
      rw [heq] at hsub; omega

/-- Helper: pick the first true edge in `G.pigeonEdges i`. -/
def chosenEdge (G : BipPHPGraph) (α : Nat → Bool) (i : Nat) : Nat :=
  ((G.pigeonEdges i).find? (fun e => α e)).getD 0

theorem chosenEdge_spec (G : BipPHPGraph) (α : Nat → Bool) (i : Nat)
    (hsat : PigeonSat G i α = true) :
    chosenEdge G α i ∈ G.pigeonEdges i ∧ α (chosenEdge G α i) = true := by
  unfold chosenEdge
  cases hfind : (G.pigeonEdges i).find? (fun e => α e) with
  | some e =>
    exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
  | none =>
    exfalso
    rcases List.any_eq_true.mp hsat with ⟨e, he, hte⟩
    have hnone := List.find?_eq_none.mp hfind e he
    rw [hte] at hnone; exact hnone rfl

/-- **Constructive Pigeonhole UNSAT (`gphpCNF_unsat_of_more_pigeons`):**
    Whenever `G.numPigeons > G.numHoles`, `gphpCNF G` is UNSATISFIABLE! -/
theorem gphpCNF_unsat_of_more_pigeons (G : BipPHPGraph)
    (hmore : G.numPigeons > G.numHoles) (α : Nat → Bool) :
    evalCNF α (gphpCNF G) = false := by
  cases hsat : evalCNF α (gphpCNF G)
  · rfl
  · exfalso
    rcases (evalCNF_gphpCNF_iff G α).mp hsat with ⟨hP, hH⟩
    have hHall := (holeSat_eq_true_iff G α).mp hH
    let f : Nat → Nat := fun i => G.hole (chosenEdge G α i)
    have hinj : ∀ i1 ∈ List.range G.numPigeons, ∀ i2 ∈ List.range G.numPigeons, f i1 = f i2 → i1 = i2 := by
      intro i1 hi1 i2 hi2 hfeq
      have h1lt := List.mem_range.mp hi1
      have h2lt := List.mem_range.mp hi2
      have hs1 := chosenEdge_spec G α i1 (hP i1 h1lt)
      have hs2 := chosenEdge_spec G α i2 (hP i2 h2lt)
      have he1_lt := G.hpe_lt i1 h1lt _ hs1.1
      have he2_lt := G.hpe_lt i2 h2lt _ hs2.1
      have hp1 : G.pigeon (chosenEdge G α i1) = i1 := (G.hpe_iff i1 h1lt _ he1_lt).mp hs1.1
      have hp2 : G.pigeon (chosenEdge G α i2) = i2 := (G.hpe_iff i2 h2lt _ he2_lt).mp hs2.1
      by_cases heeq : chosenEdge G α i1 = chosenEdge G α i2
      · rw [← hp1, ← hp2, heeq]
      · exact absurd ⟨hs1.2, hs2.2⟩ (hHall _ he1_lt _ he2_lt heeq hfeq)
    have hmap_nd : ((List.range G.numPigeons).map f).Nodup := by
      have hgen : ∀ L : List Nat, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a rest ihL =>
          intro hnd hinj'
          rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
          refine List.nodup_cons.mpr ⟨?_, ihL hrest (fun x hx y hy => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
          have hba := hinj' b (List.mem_cons_of_mem a hb) a List.mem_cons_self heq
          subst hba; exact ha hb
      exact hgen (List.range G.numPigeons) List.nodup_range hinj
    have hmap_lt : ∀ h ∈ (List.range G.numPigeons).map f, h < G.numHoles := by
      intro h hm
      rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
      have hilt := List.mem_range.mp hi
      exact G.hhole_lt _ (G.hpe_lt i hilt _ (chosenEdge_spec G α i (hP i hilt)).1)
    have hle := nodup_lt_length_le G.numHoles ((List.range G.numPigeons).map f) hmap_nd hmap_lt
    simp only [List.length_map, List.length_range] at hle
    omega

/-! ==========================================================================
    SECTION 4: CONSTRUCTIVE BSW SUBADDITIVE CLAUSE COMPLEXITY (`HasComplex`)
               AND DISCRETE INTERMEDIATE VALUE THEOREM
    ========================================================================== -/

def setCard (n : Nat) (S : Nat → Bool) : Nat :=
  ((List.range n).filter S).length

theorem setCard_congr (n : Nat) (S1 S2 : Nat → Bool) (h : ∀ i < n, S1 i = S2 i) :
    setCard n S1 = setCard n S2 := by
  unfold setCard
  have hgen : ∀ L : List Nat, (∀ i ∈ L, S1 i = S2 i) → L.filter S1 = L.filter S2 := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hL
      simp only [List.filter_cons, hL a List.mem_cons_self]
      cases S2 a <;> simp [ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
  rw [hgen (List.range n) (fun i hi => h i (List.mem_range.mp hi))]

theorem setCard_union_le (n : Nat) (S1 S2 : Nat → Bool) :
    setCard n (fun i => S1 i || S2 i) ≤ setCard n S1 + setCard n S2 := by
  unfold setCard
  have hgen : ∀ L : List Nat, (L.filter (fun i => S1 i || S2 i)).length ≤ (L.filter S1).length + (L.filter S2).length := by
    intro L; induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons]
      cases S1 a <;> cases S2 a <;> simp <;> omega
  exact hgen (List.range n)

theorem setCard_empty (n : Nat) : setCard n (fun _ => false) = 0 := by
  unfold setCard
  have hgen : ∀ L : List Nat, L.filter (fun _ => false) = [] := by
    intro L; induction L with
    | nil => rfl
    | cons _ rest ih => simp [ih]
  rw [hgen]; rfl

theorem setCard_singleton_le_one (n v : Nat) : setCard n (fun i => i == v) ≤ 1 := by
  unfold setCard
  have hgen : ∀ L : List Nat, L.Nodup → (L.filter (fun i => i == v)).length ≤ 1 := by
    intro L; induction L with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      simp only [List.filter_cons]
      by_cases hav : a = v
      · subst hav
        have hrest0 : rest.filter (fun i => i == a) = [] := by
          have haux : ∀ R : List Nat, a ∉ R → R.filter (fun i => i == a) = [] := by
            intro R; induction R with
            | nil => intro _; rfl
            | cons z zs ihz =>
              intro hnot
              have hne : z ≠ a := fun heq => hnot (heq ▸ List.mem_cons_self)
              have hbeq : (z == a) = false := beq_false_of_ne hne
              simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
              exact ihz (fun hm => hnot (List.mem_cons_of_mem z hm))
          exact haux rest ha
        simp [hrest0]
      · have hbeq : (a == v) = false := beq_false_of_ne hav
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest
  exact hgen (List.range n) List.nodup_range

def removePigeon (P : Nat → Bool) (p : Nat) : Nat → Bool :=
  fun i => if i == p then false else P i

theorem setCard_removePigeon (n p : Nat) (P : Nat → Bool) (hp : p < n) (hPp : P p = true) :
    setCard n (removePigeon P p) + 1 = setCard n P := by
  unfold setCard
  have hgen : ∀ L : List Nat, L.Nodup → p ∈ L →
      (L.filter (removePigeon P p)).length + 1 = (L.filter P).length := by
    intro L; induction L with
    | nil => intro _ hm; cases hm
    | cons a rest ih =>
      intro hnd hm
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hm with rfl | hmr
      · have hrest_eq : rest.filter (removePigeon P p) = rest.filter P := by
          have haux : ∀ R : List Nat, p ∉ R → R.filter (removePigeon P p) = R.filter P := by
            intro R; induction R with
            | nil => intro _; rfl
            | cons z zs ihz =>
              intro hnot
              have hne : z ≠ p := fun heq => hnot (heq ▸ List.mem_cons_self)
              have hbeq : (z == p) = false := beq_false_of_ne hne
              simp only [List.filter_cons, removePigeon, hbeq, Bool.false_eq_true, ↓reduceIte]
              cases P z <;> simp [ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))]
          exact haux rest ha
        simp only [removePigeon, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hPp, List.length_cons, hrest_eq]
      · have hne : a ≠ p := fun heq => ha (heq ▸ hmr)
        have hbeq : (a == p) = false := beq_false_of_ne hne
        simp only [removePigeon, hbeq, Bool.false_eq_true, ↓reduceIte]
        have := ih hrest hmr
        cases P a <;> simp <;> omega
  exact hgen (List.range n) List.nodup_range (List.mem_range.mpr hp)

/-- `MatchSatisfies G P α`: `α` satisfies ALL hole axioms and places every pigeon `i ∈ P` into some hole. -/
def MatchSatisfies (G : BipPHPGraph) (P : Nat → Bool) (α : Nat → Bool) : Bool :=
  HoleSat G α && (List.range G.numPigeons).all (fun i => !(P i) || PigeonSat G i α)

theorem matchSatisfies_congr (G : BipPHPGraph) (P1 P2 α1 α2 : Nat → Bool)
    (hP : ∀ i < G.numPigeons, P1 i = P2 i) (hα : ∀ e < G.numEdges, α1 e = α2 e) :
    MatchSatisfies G P1 α1 = MatchSatisfies G P2 α2 := by
  have hH : HoleSat G α1 = HoleSat G α2 := by
    apply Bool.eq_iff_iff.mpr
    rw [holeSat_eq_true_iff, holeSat_eq_true_iff]
    constructor
    · intro h e1 he1 e2 he2 hne hhole; rw [← hα e1 he1, ← hα e2 he2]; exact h e1 he1 e2 he2 hne hhole
    · intro h e1 he1 e2 he2 hne hhole; rw [hα e1 he1, hα e2 he2]; exact h e1 he1 e2 he2 hne hhole
  have hPs : ∀ i < G.numPigeons, PigeonSat G i α1 = PigeonSat G i α2 := by
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [PigeonSat, List.any_eq_true]
    constructor
    · rintro ⟨e, he, ht⟩; exact ⟨e, he, by rw [← hα e (G.hpe_lt i hi e he)]; exact ht⟩
    · rintro ⟨e, he, ht⟩; exact ⟨e, he, by rw [hα e (G.hpe_lt i hi e he)]; exact ht⟩
  unfold MatchSatisfies
  rw [hH]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi; rw [← hP i hi, ← hPs i hi]; exact h i hi
  · intro h i hi; rw [hP i hi, hPs i hi]; exact h i hi

def ImpliesClause (G : BipPHPGraph) (P : Nat → Bool) (C : Clause) : Prop :=
  ∀ α : Nat → Bool, MatchSatisfies G P α = true → evalClause α C = true

def HasComplex (G : BipPHPGraph) (C : Clause) (r : Nat) : Prop :=
  ∃ P : Nat → Bool, setCard G.numPigeons P ≤ r ∧ ImpliesClause G P C

theorem hasComplex_mono_r (G : BipPHPGraph) (C : Clause) {r1 r2 : Nat} (hle : r1 ≤ r2)
    (h : HasComplex G C r1) : HasComplex G C r2 := by
  rcases h with ⟨P, hP, himp⟩
  exact ⟨P, Nat.le_trans hP hle, himp⟩

/-- Finite bitmask checker for `ImpliesClause` (ZERO `Classical` axioms!). -/
def impliesClauseB (G : BipPHPGraph) (P : Nat → Bool) (C : Clause) : Bool :=
  (List.range (2 ^ G.numEdges)).all (fun mask =>
    !(MatchSatisfies G P (bitAt mask)) || evalClause (bitAt mask) C)

theorem impliesClause_iff_fin (G : BipPHPGraph) (P : Nat → Bool) (C : Clause)
    (hCvars : ∀ u ∈ C, u.1 < G.numEdges) :
    ImpliesClause G P C ↔ impliesClauseB G P C = true := by
  simp only [ImpliesClause, impliesClauseB, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h mask _
    cases hm : MatchSatisfies G P (bitAt mask)
    · exact Or.inl rfl
    · exact Or.inr (h (bitAt mask) hm)
  · intro h α hms
    let mask := toMask G.numEdges α
    have hlt : mask < 2 ^ G.numEdges := toMask_lt G.numEdges α
    have hbit : ∀ e < G.numEdges, bitAt mask e = α e := fun e he => bitAt_toMask G.numEdges α e he
    have hms' : MatchSatisfies G P (bitAt mask) = true := by
      rw [matchSatisfies_congr G P P (bitAt mask) α (fun _ _ => rfl) hbit]; exact hms
    rcases h mask hlt with hf | ht
    · rw [hms'] at hf; cases hf
    · rw [← evalClause_congr (bitAt mask) α C (fun u hu => hbit u.1 (hCvars u hu))]; exact ht

/-- Finite bitmask checker for `HasComplex` (ZERO `Classical` axioms!). -/
def hasComplexB (G : BipPHPGraph) (C : Clause) (r : Nat) : Bool :=
  (List.range (2 ^ G.numPigeons)).any (fun maskP =>
    decide (setCard G.numPigeons (bitAt maskP) ≤ r) && impliesClauseB G (bitAt maskP) C)

theorem hasComplex_iff_fin (G : BipPHPGraph) (C : Clause) (r : Nat)
    (hCvars : ∀ u ∈ C, u.1 < G.numEdges) :
    HasComplex G C r ↔ hasComplexB G C r = true := by
  simp only [HasComplex, hasComplexB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨P, hcard, himp⟩
    let maskP := toMask G.numPigeons P
    have hlt : maskP < 2 ^ G.numPigeons := toMask_lt G.numPigeons P
    have hbit : ∀ i < G.numPigeons, bitAt maskP i = P i := fun i hi => bitAt_toMask G.numPigeons P i hi
    refine ⟨maskP, hlt, ?_, ?_⟩
    · rw [setCard_congr G.numPigeons (bitAt maskP) P hbit]; exact hcard
    · apply (impliesClause_iff_fin G (bitAt maskP) C hCvars).mp
      intro α hms
      apply himp α
      rw [← matchSatisfies_congr G (bitAt maskP) P α α hbit (fun _ _ => rfl)]; exact hms
  · rintro ⟨maskP, _, hcard, himpB⟩
    exact ⟨bitAt maskP, hcard, (impliesClause_iff_fin G (bitAt maskP) C hCvars).mpr himpB⟩

theorem hasComplex_dec (G : BipPHPGraph) (C : Clause) (r : Nat) (hCvars : ∀ u ∈ C, u.1 < G.numEdges) :
    HasComplex G C r ∨ ¬ HasComplex G C r := by
  cases hb : hasComplexB G C r
  · exact Or.inr (fun h => by have := (hasComplex_iff_fin G C r hCvars).mp h; rw [hb] at this; cases this)
  · exact Or.inl ((hasComplex_iff_fin G C r hCvars).mpr hb)

theorem exists_min_complex (G : BipPHPGraph) (C : Clause) (hCvars : ∀ u ∈ C, u.1 < G.numEdges) :
    ∀ k : Nat, HasComplex G C k →
      ∃ k0 ≤ k, HasComplex G C k0 ∧ ∀ j < k0, ¬ HasComplex G C j := by
  intro k
  induction k with
  | zero => intro h; exact ⟨0, Nat.le_refl 0, h, fun j hj => by omega⟩
  | succ k' ih =>
    intro h
    rcases hasComplex_dec G C k' hCvars with hle | hnot
    · rcases ih hle with ⟨k0, hk0, hC0, hmin⟩
      exact ⟨k0, by omega, hC0, hmin⟩
    · refine ⟨k' + 1, Nat.le_refl _, h, fun j hj hjc => ?_⟩
      exact hnot (hasComplex_mono_r G C (by omega) hjc)

/-- Every axiom of `gphpCNF G` has complexity `≤ 1` (`HasComplex G D 1`). -/
theorem gphp_axiom_complex_le_one (G : BipPHPGraph) (D : Clause) (hD : D ∈ gphpCNF G) :
    HasComplex G D 1 := by
  rcases List.mem_append.mp hD with hP | hH
  · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
    have hilt := List.mem_range.mp hi
    refine ⟨fun x => x == i, setCard_singleton_le_one G.numPigeons i, fun α hms => ?_⟩
    simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at hms
    have hpi := hms.2 i hilt
    simp only [beq_self_eq_true, Bool.true_eq_false, false_or] at hpi
    exact (evalClause_pigeonClause_iff G i α).mpr hpi
  · refine ⟨fun _ => false, by rw [setCard_empty]; omega, fun α hms => ?_⟩
    have hHall : HoleSat G α = true := (Bool.and_eq_true _ _ |>.mp hms).1
    have hcnf := (evalCNF_holeClauses_iff G α).mpr hHall
    exact List.all_eq_true.mp hcnf D hH

/-- Subadditivity of `HasComplex` under Resolution! -/
theorem hasComplex_resolve (G : BipPHPGraph) (A B C : Clause) (u : Lit)
    (hsA : ∀ x ∈ A, x ≠ u → x ∈ C) (hsB : ∀ x ∈ B, x ≠ negLit u → x ∈ C)
    {r1 r2 : Nat} (hA : HasComplex G A r1) (hB : HasComplex G B r2) :
    HasComplex G C (r1 + r2) := by
  rcases hA with ⟨P1, hP1, himp1⟩
  rcases hB with ⟨P2, hP2, himp2⟩
  refine ⟨fun i => P1 i || P2 i, Nat.le_trans (setCard_union_le G.numPigeons P1 P2) (Nat.add_le_add hP1 hP2), fun α hms => ?_⟩
  simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hms
  have hms1 : MatchSatisfies G P1 α = true := by
    simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨hms.1, fun i hi => ?_⟩
    cases hp1 : P1 i
    · exact Or.inl rfl
    · rcases hms.2 i hi with h1 | h2
      · simp [hp1] at h1
      · exact Or.inr h2
  have hms2 : MatchSatisfies G P2 α = true := by
    simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨hms.1, fun i hi => ?_⟩
    cases hp2 : P2 i
    · exact Or.inl rfl
    · rcases hms.2 i hi with h1 | h2
      · simp [hp2] at h1
      · exact Or.inr h2
  have hAt := himp1 α hms1
  have hBt := himp2 α hms2
  rcases List.any_eq_true.mp hAt with ⟨x, hxA, hxt⟩
  by_cases hxu : x = u
  · subst hxu
    rcases List.any_eq_true.mp hBt with ⟨y, hyB, hyt⟩
    have hyne : y ≠ negLit x := by
      intro heq; subst heq
      rcases x with ⟨v, p⟩
      simp only [evalLit, negLit] at hxt hyt
      cases hαv : α v <;> cases p <;> simp [hαv] at hxt hyt
    exact List.any_eq_true.mpr ⟨y, hsB y hyB hyne, hyt⟩
  · exact List.any_eq_true.mpr ⟨x, hsA x hxA hxu, hxt⟩

/-- Small-subset Hall matching hypothesis: every pigeon subset `P` of size `≤ s` has a matching in `G`. -/
def HallUpTo (G : BipPHPGraph) (s : Nat) : Prop :=
  ∀ P : Nat → Bool, setCard G.numPigeons P ≤ s →
    ∃ f : Nat → Nat,
      (∀ i < G.numPigeons, P i = true → f i < G.numEdges ∧ G.pigeon (f i) = i) ∧
      (∀ i1 < G.numPigeons, ∀ i2 < G.numPigeons, P i1 = true → P i2 = true → i1 ≠ i2 →
        G.hole (f i1) ≠ G.hole (f i2))

/-- If `HallUpTo G s` holds, NO pigeon subset of size `≤ s` implies the empty clause `[]`! -/
theorem not_hasComplex_nil_of_hall (G : BipPHPGraph) (s : Nat) (hhall : HallUpTo G s) :
    ¬ HasComplex G [] s := by
  rintro ⟨P, hcard, himp⟩
  rcases hhall P hcard with ⟨f, hf_inc, hf_inj⟩
  let α : Nat → Bool := fun e =>
    decide (e < G.numEdges) && P (G.pigeon e) && (e == f (G.pigeon e))
  have hms : MatchSatisfies G P α = true := by
    simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · apply (holeSat_eq_true_iff G α).mpr
      intro e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
      simp only [α, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
      have hp1lt := G.hpigeon_lt e1 he1
      have hp2lt := G.hpigeon_lt e2 he2
      by_cases hpeq : G.pigeon e1 = G.pigeon e2
      · rw [h1.2, h2.2, hpeq] at hne; exact hne rfl
      · have hneq := hf_inj (G.pigeon e1) hp1lt (G.pigeon e2) hp2lt h1.1.2 h2.1.2 hpeq
        rw [← h1.2, ← h2.2] at hneq
        exact hneq hhole
    · intro i hi
      cases hPi : P i
      · exact Or.inl rfl
      · right
        rcases hf_inc i hi hPi with ⟨hflt, hfpig⟩
        apply List.any_eq_true.mpr
        refine ⟨f i, (G.hpe_iff i hi (f i) hflt).mpr hfpig, ?_⟩
        simp [α, hflt, hfpig, hPi]
  have hnil := himp α hms
  simp [evalClause] at hnil

/-- Constructive discrete Intermediate Value Theorem on `ValidDagFrom`:
    either every clause in `π` has `HasComplex G C t`, or some clause `C* ∈ π` sits in the
    middle band `HasComplex G C* (2 * t) ∧ ¬ HasComplex G C* t`! -/
theorem validDagFrom_medium_clause (G : BipPHPGraph) (t : Nat) (ht1 : t ≥ 1) :
    ∀ (π prev : List Clause),
      ValidDagFrom (gphpCNF G) prev π →
      (∀ C ∈ π, ∀ u ∈ C, u.1 < G.numEdges) →
      (∀ A ∈ prev, HasComplex G A t) →
      (∀ C ∈ π, HasComplex G C t) ∨ (∃ C ∈ π, HasComplex G C (2 * t) ∧ ¬ HasComplex G C t) := by
  intro π
  induction π with
  | nil => intro _ _ _ _; exact Or.inl (fun _ h => by cases h)
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩ hvars hprev
    have hCvars : ∀ u ∈ C, u.1 < G.numEdges := hvars C List.mem_cons_self
    rcases hasComplex_dec G C t hCvars with hCt | hCnot
    · rcases ih (C :: prev) hrest (fun D hD => hvars D (List.mem_cons_of_mem C hD)) (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | hp
        · exact hCt
        · exact hprev A hp) with hall | hex
      · left; intro D hD; rcases List.mem_cons.mp hD with rfl | hr; exact hCt; exact hall D hr
      · right; rcases hex with ⟨D, hD, h2t, hnt⟩; exact ⟨D, List.mem_cons_of_mem C hD, h2t, hnt⟩
    · right
      refine ⟨C, List.mem_cons_self, ?_, hCnot⟩
      cases hstep with
      | axiomSub D hD hsub =>
        rcases gphp_axiom_complex_le_one G D hD with ⟨P, hcard, himp⟩
        exact ⟨P, by omega, fun α hms => evalClause_mono α hsub (himp α hms)⟩
      | weaken A hA hsub =>
        rcases hprev A hA with ⟨P, hcard, himp⟩
        exact ⟨P, by omega, fun α hms => evalClause_mono α hsub (himp α hms)⟩
      | resolve A B hA hB u hsA hsB =>
        have hres := hasComplex_resolve G A B C u hsA hsB (hprev A hA) (hprev B hB)
        exact hasComplex_mono_r G C (by omega) hres

/-! ==========================================================================
    SECTION 5: UNIQUE-NEIGHBOR BOUNDARY FORCING, LINEAR WIDTH (THEOREM 1),
               AND UNCONDITIONAL `2^{Ω(n)}` 3-SAT `G-PHP` LOWER BOUND (THEOREM 2)
    ========================================================================== -/

/-- Hole `j` is a unique neighbor of pigeon set `P` if `j` is adjacent to EXACTLY ONE pigeon in `P`. -/
def isUniqueNeighbor (G : BipPHPGraph) (P : Nat → Bool) (j : Nat) : Bool :=
  ((List.range G.numPigeons).filter (fun i =>
    P i && (G.pigeonEdges i).any (fun e => G.hole e == j))).length == 1

def uniqueNeighborHoles (G : BipPHPGraph) (P : Nat → Bool) : List Nat :=
  (List.range G.numHoles).filter (isUniqueNeighbor G P)

def uniqueNeighborCount (G : BipPHPGraph) (P : Nat → Bool) : Nat :=
  (uniqueNeighborHoles G P).length

/-- Extract the unique pigeon `p ∈ P` adjacent to unique-neighbor hole `j`. -/
theorem unique_neighbor_spec (G : BipPHPGraph) (P : Nat → Bool) (j : Nat)
    (hun : isUniqueNeighbor G P j = true) :
    ∃ p < G.numPigeons, P p = true ∧
      (∃ eStar < G.numEdges, G.pigeon eStar = p ∧ G.hole eStar = j) ∧
      (∀ i < G.numPigeons, P i = true → i ≠ p → ∀ e < G.numEdges, G.pigeon e = i → G.hole e ≠ j) := by
  let L := (List.range G.numPigeons).filter (fun i => P i && (G.pigeonEdges i).any (fun e => G.hole e == j))
  have hlen : L.length = 1 := beq_iff_eq.mp hun
  cases hL : L with
  | nil => rw [hL] at hlen; simp at hlen
  | cons p rest =>
    have hrest : rest = [] := by rw [hL] at hlen; cases rest <;> simp at hlen; rfl
    subst hrest
    have hpL : p ∈ L := by rw [hL]; exact List.mem_cons_self
    rcases List.mem_filter.mp hpL with ⟨hp_rg, hpok⟩
    have hplt := List.mem_range.mp hp_rg
    rcases Bool.and_eq_true _ _ |>.mp hpok with ⟨hPp, hany⟩
    rcases List.any_eq_true.mp hany with ⟨eStar, heStar, hhole⟩
    have heStar_lt := G.hpe_lt p hplt eStar heStar
    refine ⟨p, hplt, hPp, ⟨eStar, heStar_lt, (G.hpe_iff p hplt eStar heStar_lt).mp heStar, beq_iff_eq.mp hhole⟩, ?_⟩
    intro i hilt hPi hne e helt hpig heq_hole
    have hiL : i ∈ L := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hilt, Bool.and_eq_true _ _ |>.mpr ⟨hPi, ?_⟩⟩
      exact List.any_eq_true.mpr ⟨e, (G.hpe_iff i hilt e helt).mpr hpig, beq_iff_eq.mpr heq_hole⟩
    rw [hL] at hiL
    simp only [List.mem_singleton] at hiL
    exact hne hiL

/-- **Unique-Neighbor Boundary Forcing Lemma (`unique_neighbor_hole_must_appear`):**
    If `P` is a minimal-cardinality pigeon subset implying clause `C`, then EVERY unique-neighbor
    hole `j` of `P` MUST appear as the hole of at least one literal's edge variable in `C`! -/
theorem unique_neighbor_hole_must_appear (G : BipPHPGraph) (P : Nat → Bool) (C : Clause)
    (hCvars : ∀ u ∈ C, u.1 < G.numEdges)
    (himp : ImpliesClause G P C)
    (hmin : ∀ P' : Nat → Bool, setCard G.numPigeons P' < setCard G.numPigeons P → ¬ ImpliesClause G P' C)
    (j : Nat) (hj : j ∈ uniqueNeighborHoles G P) :
    j ∈ C.map (fun u => G.hole u.1) := by
  rcases List.mem_filter.mp hj with ⟨_, hun⟩
  rcases unique_neighbor_spec G P j hun with ⟨p, hplt, hPp, ⟨eStar, heStar_lt, hpigStar, hholeStar⟩, huniq⟩
  let P' := removePigeon P p
  have hcard_lt : setCard G.numPigeons P' < setCard G.numPigeons P := by
    have := setCard_removePigeon G.numPigeons p P hplt hPp
    dsimp only [P']; omega
  have hnot_imp : ¬ ImpliesClause G P' C := hmin P' hcard_lt
  have hnot_fin : impliesClauseB G P' C = false := by
    cases hb : impliesClauseB G P' C
    · rfl
    · exact absurd ((impliesClause_iff_fin G P' C hCvars).mpr hb) hnot_imp
  have hex_mask : ∃ mask < 2 ^ G.numEdges,
      MatchSatisfies G P' (bitAt mask) = true ∧ evalClause (bitAt mask) C = false := by
    have hgen : ∀ (L : List Nat) (q : Nat → Bool), L.all q = false → ∃ x ∈ L, q x = false := by
      intro L q; induction L with
      | nil => intro h; simp at h
      | cons a rest ih =>
        intro h; simp only [List.all_cons, Bool.and_eq_false_iff] at h
        rcases h with ha | hr
        · exact ⟨a, List.mem_cons_self, ha⟩
        · rcases ih hr with ⟨x, hx, hxf⟩; exact ⟨x, List.mem_cons_of_mem a hx, hxf⟩
    rcases hgen (List.range (2 ^ G.numEdges)) _ hnot_fin with ⟨mask, hm, hbad⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
    exact ⟨mask, List.mem_range.mp hm, hbad.1, hbad.2⟩
  rcases hex_mask with ⟨mask, _, hms', hCfalse⟩
  let α := bitAt mask
  let α' : Nat → Bool := fun e =>
    if e < G.numEdges ∧ G.hole e = j then decide (e = eStar) else α e
  have hms_full : MatchSatisfies G P α' = true := by
    simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at hms' ⊢
    constructor
    · apply (holeSat_eq_true_iff G α').mpr
      intro e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
      by_cases hj1 : G.hole e1 = j
      · have hj2 : G.hole e2 = j := by rw [← hhole, hj1]
        have h1' : e1 = eStar := by
          simp only [α', he1, hj1, and_self, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
        have h2' : e2 = eStar := by
          simp only [α', he2, hj2, and_self, ↓reduceIte, decide_eq_true_eq] at h2; exact h2
        omega
      · have hj2 : G.hole e2 ≠ j := by rw [← hhole]; exact hj1
        simp only [α', hj1, hj2, and_false, ↓reduceIte] at h1 h2
        exact (holeSat_eq_true_iff G α).mp hms'.1 e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
    · intro i hi
      by_cases hip : i = p
      · subst hip; right
        apply List.any_eq_true.mpr
        refine ⟨eStar, (G.hpe_iff i hi eStar heStar_lt).mpr hpigStar, ?_⟩
        simp [α', heStar_lt, hholeStar]
      · cases hPi : P i
        · exact Or.inl rfl
        · right
          have hP'i : P' i = true := by
            have hbeq : (i == p) = false := beq_false_of_ne hip
            simp [P', removePigeon, hbeq, hPi]
          rcases hms'.2 i hi with hbad | hpsat
          · rw [hP'i] at hbad; cases hbad
          · rcases List.any_eq_true.mp hpsat with ⟨e, he, hαe⟩
            have helt := G.hpe_lt i hi e he
            have hpige : G.pigeon e = i := (G.hpe_iff i hi e helt).mp he
            have hhole_ne : G.hole e ≠ j := huniq i hi hPi hip e helt hpige
            refine List.any_eq_true.mpr ⟨e, he, ?_⟩
            simp only [α', hhole_ne, and_false, ↓reduceIte]
            exact hαe
  have hCtrue : evalClause α' C = true := himp α' hms_full
  rcases List.any_eq_true.mp hCtrue with ⟨u, huC, hut⟩
  have huf : evalLit α u = false := by
    cases hb : evalLit α u
    · rfl
    · exfalso
      have ht : evalClause α C = true := List.any_eq_true.mpr ⟨u, huC, hb⟩
      rw [ht] at hCfalse; cases hCfalse
  have hne_val : α' u.1 ≠ α u.1 := by
    intro heq; simp only [evalLit] at hut huf; rw [heq] at hut; rw [hut] at huf; cases huf
  have hhole_u : G.hole u.1 = j := by
    by_cases hc : u.1 < G.numEdges ∧ G.hole u.1 = j
    · exact hc.2
    · exfalso; apply hne_val; simp [α', hc]
  exact List.mem_map.mpr ⟨u, huC, hhole_u⟩

/-- **THEOREM 1 (`gphp_resolution_width_lower_bound`):**
    For EVERY bipartite pigeonhole graph `G` with `HallUpTo G (2 * t)` and unique-neighbor
    expansion `uniqueNeighborCount G P ≥ W` on `t < |P| ≤ 2 * t` (`t ≥ 1`), EVERY General DAG
    Resolution refutation `π` of `gphpCNF G` (with vars `< G.numEdges`) contains a clause of width `≥ W`! -/
theorem gphp_resolution_width_lower_bound (G : BipPHPGraph) (t W : Nat)
    (ht1 : t ≥ 1) (hhall : HallUpTo G (2 * t))
    (hexp : ∀ P : Nat → Bool, t < setCard G.numPigeons P → setCard G.numPigeons P ≤ 2 * t →
      uniqueNeighborCount G P ≥ W)
    (π : List Clause) (hval : ValidDagProof (gphpCNF G) π) (hbot : [] ∈ π)
    (hπvars : ∀ C ∈ π, ∀ u ∈ C, u.1 < G.numEdges) :
    ∃ C ∈ π, C.length ≥ W := by
  rcases validDagFrom_medium_clause G t ht1 π [] hval hπvars (fun _ h => by cases h) with hall | hex
  · exact absurd (hasComplex_mono_r G [] (by omega) (hall [] hbot)) (not_hasComplex_nil_of_hall G (2 * t) hhall)
  · rcases hex with ⟨C, hCπ, hC2t, hCnot⟩
    have hCvars := hπvars C hCπ
    rcases exists_min_complex G C hCvars (2 * t) hC2t with ⟨k0, hk0le, ⟨P, hPcard, hPimp⟩, hmin⟩
    have hk0_gt : t < k0 := by
      rcases Nat.lt_or_ge t k0 with hlt | hge
      · exact hlt
      · exact absurd (hasComplex_mono_r G C hge ⟨P, hPcard, hPimp⟩) hCnot
    have hPcard_eq : setCard G.numPigeons P = k0 := by
      rcases Nat.lt_or_ge (setCard G.numPigeons P) k0 with hlt | hge
      · exact absurd ⟨P, Nat.le_refl _, hPimp⟩ (hmin (setCard G.numPigeons P) hlt)
      · omega
    have hPmin : ∀ P' : Nat → Bool, setCard G.numPigeons P' < setCard G.numPigeons P → ¬ ImpliesClause G P' C := by
      intro P' hlt' himp'
      exact hmin (setCard G.numPigeons P') (by omega) ⟨P', Nat.le_refl _, himp'⟩
    have hsub : ∀ j ∈ uniqueNeighborHoles G P, j ∈ C.map (fun u => G.hole u.1) :=
      fun j hj => unique_neighbor_hole_must_appear G P C hCvars hPimp hPmin j hj
    have hun_nd : (uniqueNeighborHoles G P).Nodup := list_nodup_filter _ _ List.nodup_range
    have hlen_le : uniqueNeighborCount G P ≤ (C.map (fun u => G.hole u.1)).length := by
      unfold uniqueNeighborCount
      exact nodup_subset_length_le (uniqueNeighborHoles G P) (C.map (fun u => G.hole u.1)) hun_nd hsub
    rw [List.length_map] at hlen_le
    have hun_ge : uniqueNeighborCount G P ≥ W := hexp P (by omega) (by omega)
    exact ⟨C, hCπ, by omega⟩

/-- Projection helper: clean any out-of-range variables (`≥ G.numEdges`) out of a width-bounded refutation. -/
theorem gphp_no_narrow_refutation (G : BipPHPGraph) (t W : Nat)
    (ht1 : t ≥ 1) (hW1 : W ≥ 1) (hhall : HallUpTo G (2 * t))
    (hexp : ∀ P : Nat → Bool, t < setCard G.numPigeons P → setCard G.numPigeons P ≤ 2 * t →
      uniqueNeighborCount G P ≥ W)
    (hπ : HasWidthRefutation (gphpCNF G) (W - 1)) : False := by
  rcases hπ with ⟨π, hval, hbot, hw⟩
  let dropOOB (C : Clause) : Clause := C.filter (fun u => decide (u.1 < G.numEdges))
  let keepClause (C : Clause) : Bool := C.all (fun u => decide (u.1 < G.numEdges) || u.2)
  let cleanProof (P : List Clause) : List Clause := (P.filter keepClause).map dropOOB
  have hax_vars : ∀ D ∈ gphpCNF G, ∀ u ∈ D, u.1 < G.numEdges := by
    intro D hD
    rcases List.mem_append.mp hD with hP | hH
    · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
      intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      exact G.hpe_lt i (List.mem_range.mp hi) e he
    · unfold holeClauses at hH
      rcases List.mem_flatMap.mp hH with ⟨e1, he1, hH2⟩
      rcases List.mem_filterMap.mp hH2 with ⟨e2, he2, hopt⟩
      cases hcond : (decide (e1 < e2) && (G.hole e1 == G.hole e2))
      · simp [hcond] at hopt
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        simp only [hcond.1, hcond.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hopt
        subst hopt
        intro u hu; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact List.mem_range.mp he1
        · exact List.mem_range.mp he2
  have hclean_valid : ∀ P prev, ValidDagFrom (gphpCNF G) prev P →
      ValidDagFrom (gphpCNF G) (cleanProof prev) (cleanProof P) := by
    intro P
    induction P with
    | nil => intro _ _; trivial
    | cons C rest ih =>
      intro prev ⟨hstep, hrest⟩
      simp only [cleanProof, List.filter_cons]
      cases hkC : keepClause C
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr := ih (C :: prev) hrest
        simp only [cleanProof, List.filter_cons, hkC, Bool.false_eq_true, ↓reduceIte] at hr
        exact hr
      · simp only [↓reduceIte, List.map_cons]
        have hstep' : IsResStep (gphpCNF G) (cleanProof prev) (dropOOB C) := by
          cases hstep with
          | axiomSub D hD hsub =>
            refine .axiomSub D hD (fun u hu => List.mem_filter.mpr ⟨hsub u hu, decide_eq_true (hax_vars D hD u hu)⟩)
          | weaken A hA hsub =>
            have hkA : keepClause A = true :=
              List.all_eq_true.mpr (fun u hu => List.all_eq_true.mp hkC u (hsub u hu))
            refine .weaken (dropOOB A) (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩) (fun u hu => ?_)
            rcases List.mem_filter.mp hu with ⟨huA, hult⟩
            exact List.mem_filter.mpr ⟨hsub u huA, hult⟩
          | resolve A B hA hB u hsA hsB =>
            by_cases hult : u.1 < G.numEdges
            · have hkA : keepClause A = true := List.all_eq_true.mpr (fun x hx => by
                by_cases hxu : x = u
                · subst hxu; simp [hult]
                · exact List.all_eq_true.mp hkC x (hsA x hx hxu))
              have hkB : keepClause B = true := List.all_eq_true.mpr (fun x hx => by
                by_cases hxu : x = negLit u
                · subst hxu; simp [negLit, hult]
                · exact List.all_eq_true.mp hkC x (hsB x hx hxu))
              refine .resolve (dropOOB A) (dropOOB B)
                (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩)
                (List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, hkB⟩, rfl⟩) u ?_ ?_
              · intro x hx hne
                rcases List.mem_filter.mp hx with ⟨hxA, hxlt⟩
                exact List.mem_filter.mpr ⟨hsA x hxA hne, hxlt⟩
              · intro x hx hne
                rcases List.mem_filter.mp hx with ⟨hxB, hxlt⟩
                exact List.mem_filter.mpr ⟨hsB x hxB hne, hxlt⟩
            · cases hup : u.2
              · have hkB : keepClause B = true := List.all_eq_true.mpr (fun x hx => by
                  by_cases hxu : x = negLit u
                  · subst hxu; simp [negLit, hup]
                  · exact List.all_eq_true.mp hkC x (hsB x hx hxu))
                refine .weaken (dropOOB B) (List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, hkB⟩, rfl⟩) (fun x hx => ?_)
                rcases List.mem_filter.mp hx with ⟨hxB, hxlt⟩
                have hne : x ≠ negLit u := fun heq => hult (by rw [heq] at hxlt; exact of_decide_eq_true hxlt)
                exact List.mem_filter.mpr ⟨hsB x hxB hne, hxlt⟩
              · have hkA : keepClause A = true := List.all_eq_true.mpr (fun x hx => by
                  by_cases hxu : x = u
                  · subst hxu; simp [hup]
                  · exact List.all_eq_true.mp hkC x (hsA x hx hxu))
                refine .weaken (dropOOB A) (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩) (fun x hx => ?_)
                rcases List.mem_filter.mp hx with ⟨hxA, hxlt⟩
                have hne : x ≠ u := fun heq => hult (heq ▸ of_decide_eq_true hxlt)
                exact List.mem_filter.mpr ⟨hsA x hxA hne, hxlt⟩
        have hrest' := ih (C :: prev) hrest
        simp only [cleanProof, List.filter_cons, hkC, ↓reduceIte, List.map_cons] at hrest'
        exact ⟨hstep', hrest'⟩
  have hval' : ValidDagProof (gphpCNF G) (cleanProof π) := hclean_valid π [] hval
  have hbot' : [] ∈ cleanProof π := List.mem_map.mpr ⟨[], List.mem_filter.mpr ⟨hbot, rfl⟩, rfl⟩
  have hvars' : ∀ C ∈ cleanProof π, ∀ u ∈ C, u.1 < G.numEdges := by
    intro C hC u hu
    rcases List.mem_map.mp hC with ⟨D, _, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  rcases gphp_resolution_width_lower_bound G t W ht1 hhall hexp (cleanProof π) hval' hbot' hvars' with ⟨C, hC, hClen⟩
  rcases List.mem_map.mp hC with ⟨D, hDf, rfl⟩
  have hDlen : D.length ≤ W - 1 := (hw D (List.mem_filter.mp hDf).1).2
  have hle : (dropOOB D).length ≤ D.length := List.length_filter_le _ D
  omega

/-- **THEOREM 2 (`gphp_3sat_unconditional_exp_dag_resolution`):**
    **END-TO-END UNCONDITIONAL `2^{Ω(n)}` GENERAL DAG RESOLUTION LOWER BOUND FOR 3-SAT `G-PHP`!**
    For EVERY 3-left-regular bipartite expander `G` (`∀ i < m, (G.pigeonEdges i).length ≤ 3`,
    `m > n`, `E ≥ 1`, `W ≥ 12`, `q * W ≥ E`, `1 ≤ t`, `t < m`, `HallUpTo G (2 * t)`,
    and unique-neighbor expansion `uniqueNeighborCount G P ≥ W` on `t < |P| ≤ 2 * t`):
      1. `gphpCNF G` is an **UNSATISFIABLE 3-SAT formula** (`∀ C ∈ gphpCNF G, C.length ≤ 3`), AND
      2. EVERY General DAG Resolution refutation `π` of `gphpCNF G` satisfies:
         **`π.length * (8 * q - 1) ^ (W / 3) ≥ (8 * q) ^ (W / 3)`** (`= 2^{Ω(n)}`)! -/
theorem gphp_3sat_unconditional_exp_dag_resolution
    (G : BipPHPGraph) (q t W : Nat)
    (hq1 : q ≥ 1) (hW12 : W ≥ 12) (hqW : q * W ≥ G.numEdges)
    (hE1 : G.numEdges ≥ 1) (hmore : G.numPigeons > G.numHoles)
    (ht1 : t ≥ 1) (htm : t < G.numPigeons)
    (h3reg : ∀ i < G.numPigeons, (G.pigeonEdges i).length ≤ 3)
    (hhall : HallUpTo G (2 * t))
    (hexp : ∀ P : Nat → Bool, t < setCard G.numPigeons P → setCard G.numPigeons P ≤ 2 * t →
      uniqueNeighborCount G P ≥ W) :
    (∀ C ∈ gphpCNF G, C.length ≤ 3) ∧
    (∀ α : Nat → Bool, evalCNF α (gphpCNF G) = false) ∧
    ∀ (π : List Clause), ValidDagProof (gphpCNF G) π → [] ∈ π →
      (∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 < G.numEdges) →
      π.length * (8 * q - 1) ^ (W / 3) ≥ (8 * q) ^ (W / 3) := by
  have hF := gphpCNF_clause_props G 3 h3reg (by omega)
  refine ⟨fun C hC => (hF C hC).2.1, gphpCNF_unsat_of_more_pigeons G hmore, ?_⟩
  intro π hval hbot hπ
  let d := W / 3
  have hd4 : d ≥ 4 := by omega
  have hgap : max 3 d + d < W := by
    have hmax : max 3 d = d := Nat.max_eq_right (by omega)
    rw [hmax]; omega
  have hW_le_E : W ≤ G.numEdges := by
    let P0 : Nat → Bool := fun i => decide (i < t + 1)
    have hcardP0 : setCard G.numPigeons P0 = t + 1 := by
      have h1 : setCard G.numPigeons P0 ≤ (List.range (t + 1)).length :=
        nodup_subset_length_le _ _ (list_nodup_filter _ _ List.nodup_range) (fun i hi =>
          List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2))
      have h2 : (List.range (t + 1)).length ≤ setCard G.numPigeons P0 :=
        nodup_subset_length_le _ _ List.nodup_range (fun i hi =>
          List.mem_filter.mpr ⟨List.mem_range.mpr (by have := List.mem_range.mp hi; omega),
                               decide_eq_true (List.mem_range.mp hi)⟩)
      rw [List.length_range] at h1 h2; omega
    have hun_ge : uniqueNeighborCount G P0 ≥ W := hexp P0 (by omega) (by omega)
    have hsub_holes : ∀ j ∈ uniqueNeighborHoles G P0, j ∈ (List.range G.numEdges).map G.hole := by
      intro j hj
      rcases List.mem_filter.mp hj with ⟨_, hun⟩
      rcases unique_neighbor_spec G P0 j hun with ⟨_, _, _, ⟨eStar, heStar_lt, _, hholeStar⟩, _⟩
      exact List.mem_map.mpr ⟨eStar, List.mem_range.mpr heStar_lt, hholeStar⟩
    have hun_le : uniqueNeighborCount G P0 ≤ ((List.range G.numEdges).map G.hole).length :=
      nodup_subset_length_le _ _ (list_nodup_filter _ _ List.nodup_range) hsub_holes
    rw [List.length_map, List.length_range] at hun_le
    omega
  have hdE : d ≤ 2 * G.numEdges := by omega
  have hhard : ¬ HasWidthRefutation (gphpCNF G) (max 3 d + d) := fun h =>
    gphp_no_narrow_refutation G t W ht1 (by omega) hhall hexp (hasWidthRefutation_mono (by omega) h)
  have hbsw := bsw_dag_size_width_tradeoff G.numEdges 3 d d hE1 (by omega) hdE (gphpCNF G) hF hhard π hval hbot hπ
  have hW_le_4d : W ≤ 4 * d := by omega
  have h2E_le : 2 * G.numEdges ≤ 8 * q * d := by
    calc 2 * G.numEdges ≤ 2 * (q * W) := Nat.mul_le_mul_left 2 hqW
      _ = (2 * q) * W := by ac_rfl
      _ ≤ (2 * q) * (4 * d) := Nat.mul_le_mul_left (2 * q) hW_le_4d
      _ = 8 * q * d := by ac_rfl
  have hstep : (8 * q) * (2 * G.numEdges - d) ≤ (8 * q - 1) * (2 * G.numEdges) := by
    have h1 : (8 * q) * (2 * G.numEdges - d) + (8 * q) * d = (8 * q) * (2 * G.numEdges) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : (8 * q - 1) * (2 * G.numEdges) + 1 * (2 * G.numEdges) = (8 * q) * (2 * G.numEdges) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hpow_le : (8 * q) ^ d * (2 * G.numEdges - d) ^ d ≤ (8 * q - 1) ^ d * (2 * G.numEdges) ^ d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hstep d
  have hpos : (2 * G.numEdges - d) ^ d * (2 * G.numEdges) ^ d > 0 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hmul : (8 * q) ^ d * ((2 * G.numEdges - d) ^ d * (2 * G.numEdges) ^ d) ≤
      (π.length * (8 * q - 1) ^ d) * ((2 * G.numEdges - d) ^ d * (2 * G.numEdges) ^ d) := by
    calc (8 * q) ^ d * ((2 * G.numEdges - d) ^ d * (2 * G.numEdges) ^ d)
        = ((8 * q) ^ d * (2 * G.numEdges - d) ^ d) * (2 * G.numEdges) ^ d := by ac_rfl
      _ ≤ ((8 * q - 1) ^ d * (2 * G.numEdges) ^ d) * (2 * G.numEdges) ^ d := Nat.mul_le_mul_right _ hpow_le
      _ = (8 * q - 1) ^ d * (2 * G.numEdges) ^ d * (2 * G.numEdges) ^ d := by ac_rfl
      _ ≤ (8 * q - 1) ^ d * (2 * G.numEdges) ^ d * (π.length * (2 * G.numEdges - d) ^ d) := Nat.mul_le_mul_left _ hbsw
      _ = (π.length * (8 * q - 1) ^ d) * ((2 * G.numEdges - d) ^ d * (2 * G.numEdges) ^ d) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ==========================================================================
    SECTION 6: STANDARD `PHP^{n+1}_n` LINEAR RESOLUTION WIDTH LOWER BOUND
               (`w(PHP^{n+1}_n) ≥ n / 3 + 1` VIA PROTECTED-HOLE SWAP — THEOREM 3)
    ========================================================================== -/

/-- Complete bipartite graph `K_{n + 1, n}` encoding standard `PHP^{n+1}_n`:
    edge `e = i * n + j` connects pigeon `i < n + 1` to hole `j < n`. -/
def completePHPGraph (n : Nat) (hn : n ≥ 1) : BipPHPGraph where
  numPigeons := n + 1
  numHoles := n
  numEdges := (n + 1) * n
  pigeon := fun e => e / n
  hole := fun e => e % n
  pigeonEdges := fun i => (List.range n).map (fun j => i * n + j)
  hpigeon_lt := fun e he => by
    have hmul : e < n * (n + 1) := by rw [Nat.mul_comm]; exact he
    exact Nat.div_lt_of_lt_mul hmul
  hhole_lt := fun e _ => Nat.mod_lt e (by omega)
  hpe_nd := fun i _ => by
    have hgen : ∀ L : List Nat, L.Nodup → (L.map (fun j => i * n + j)).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a rest ih =>
        intro hnd; rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
        refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        have : b = a := Nat.add_left_cancel heq
        subst this; exact ha hb
    exact hgen (List.range n) List.nodup_range
  hpe_lt := fun i hi e he => by
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hjlt := List.mem_range.mp hj
    have h1 : (i + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  hpe_iff := fun i hi e he => by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Nat.mul_comm i n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    · intro hdiv
      refine ⟨e % n, Nat.mod_lt e (by omega), ?_⟩
      rw [← hdiv, Nat.mul_comm (e / n) n]
      exact Nat.div_add_mod e n

def idxOf : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, x => if x == a then 0 else 1 + idxOf rest x

/-- Every subset of `≤ n` pigeons in `K_{n+1, n}` has a Hall matching (by indexing into `0..n-1`)! -/
theorem completePHP_hall (n : Nat) (hn : n ≥ 1) : HallUpTo (completePHPGraph n hn) n := by
  intro P hcard
  let active := (List.range (n + 1)).filter P
  have hact_len : active.length ≤ n := hcard
  have hidx_lt : ∀ (L : List Nat) (x : Nat), x ∈ L → idxOf L x < L.length := by
    intro L x; induction L with
    | nil => intro hm; cases hm
    | cons a rest ih =>
      intro hm; simp only [idxOf, List.length_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hm with rfl | hmr
        · exact absurd rfl hxa
        · have := ih hmr; omega
  have hidx_inj : ∀ (L : List Nat) (x y : Nat), x ∈ L → y ∈ L → idxOf L x = idxOf L y → x = y := by
    intro L; induction L with
    | nil => intro x _ hm; cases hm
    | cons a rest ih =>
      intro x y hx hy heq
      simp only [idxOf] at heq
      by_cases hxa : x = a <;> by_cases hya : y = a
      · omega
      · have hby : (y == a) = false := beq_false_of_ne hya
        simp only [hxa, beq_self_eq_true, hby, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hbx : (x == a) = false := beq_false_of_ne hxa
        simp only [hbx, hya, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hbx : (x == a) = false := beq_false_of_ne hxa
        have hby : (y == a) = false := beq_false_of_ne hya
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at heq
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact absurd rfl hxa
        · rcases List.mem_cons.mp hy with rfl | hyr
          · exact absurd rfl hya
          · exact ih x y hxr hyr (by omega)
  refine ⟨fun i => i * n + idxOf active i, ?_, ?_⟩
  · intro i hi hPi
    have hi' : i < n + 1 := hi
    have hiA : i ∈ active := List.mem_filter.mpr ⟨List.mem_range.mpr hi', hPi⟩
    have hjlt : idxOf active i < n := Nat.lt_of_lt_of_le (hidx_lt active i hiA) hact_len
    have h1 : (i + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    refine ⟨by dsimp only [completePHPGraph]; omega, ?_⟩
    dsimp only [completePHPGraph]
    rw [Nat.mul_comm i n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjlt, Nat.add_zero]
  · intro i1 hi1 i2 hi2 hP1 hP2 hne heq
    have h1A : i1 ∈ active := List.mem_filter.mpr ⟨List.mem_range.mpr hi1, hP1⟩
    have h2A : i2 ∈ active := List.mem_filter.mpr ⟨List.mem_range.mpr hi2, hP2⟩
    have hj1 : idxOf active i1 < n := Nat.lt_of_lt_of_le (hidx_lt active i1 h1A) hact_len
    have hj2 : idxOf active i2 < n := Nat.lt_of_lt_of_le (hidx_lt active i2 h2A) hact_len
    dsimp only [completePHPGraph] at heq
    rw [Nat.mul_comm i1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1] at heq
    rw [Nat.mul_comm i2 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2] at heq
    exact hne (hidx_inj active i1 i2 h1A h2A heq)

/-- **Protected-Hole Swap Lemma (`standard_php_width_of_min_complex`):**
    On standard `PHP^{n+1}_n` (`K_{n+1, n}`), if `P` is a minimal-cardinality implying subset
    for clause `C` with `1 ≤ |P| ≤ n`, then `C` MUST mention at least `n - |P| + 1` distinct holes! -/
theorem standard_php_width_of_min_complex (n : Nat) (hn : n ≥ 1) (P : Nat → Bool) (C : Clause)
    (hCvars : ∀ u ∈ C, u.1 < (completePHPGraph n hn).numEdges)
    (hPpos : setCard (n + 1) P ≥ 1)
    (himp : ImpliesClause (completePHPGraph n hn) P C)
    (hmin : ∀ P' : Nat → Bool, setCard (n + 1) P' < setCard (n + 1) P → ¬ ImpliesClause (completePHPGraph n hn) P' C) :
    C.length ≥ n + 1 - setCard (n + 1) P := by
  let G := completePHPGraph n hn
  have hex_p : ∃ p < n + 1, P p = true := by
    cases hf : (List.range (n + 1)).filter P with
    | nil => unfold setCard at hPpos; rw [hf] at hPpos; simp at hPpos
    | cons p _ =>
      have hp : p ∈ (List.range (n + 1)).filter P := by rw [hf]; exact List.mem_cons_self
      rcases List.mem_filter.mp hp with ⟨hrg, hPp⟩
      exact ⟨p, List.mem_range.mp hrg, hPp⟩
  rcases hex_p with ⟨p, hplt, hPp⟩
  let P' := removePigeon P p
  have hcard_P' : setCard (n + 1) P' + 1 = setCard (n + 1) P :=
    setCard_removePigeon (n + 1) p P hplt hPp
  have hnot_imp : ¬ ImpliesClause G P' C := hmin P' (by omega)
  have hnot_fin : impliesClauseB G P' C = false := by
    cases hb : impliesClauseB G P' C
    · rfl
    · exact absurd ((impliesClause_iff_fin G P' C hCvars).mpr hb) hnot_imp
  have hex_mask : ∃ mask < 2 ^ G.numEdges,
      MatchSatisfies G P' (bitAt mask) = true ∧ evalClause (bitAt mask) C = false := by
    have hgen : ∀ (L : List Nat) (q : Nat → Bool), L.all q = false → ∃ x ∈ L, q x = false := by
      intro L q; induction L with
      | nil => intro h; simp at h
      | cons a rest ih =>
        intro h; simp only [List.all_cons, Bool.and_eq_false_iff] at h
        rcases h with ha | hr
        · exact ⟨a, List.mem_cons_self, ha⟩
        · rcases ih hr with ⟨x, hx, hxf⟩; exact ⟨x, List.mem_cons_of_mem a hx, hxf⟩
    rcases hgen (List.range (2 ^ G.numEdges)) _ hnot_fin with ⟨mask, hm, hbad⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
    exact ⟨mask, List.mem_range.mp hm, hbad.1, hbad.2⟩
  rcases hex_mask with ⟨mask, _, hms', hCfalse⟩
  let α := bitAt mask
  let protList := ((List.range (n + 1)).filter P').map (fun i => G.hole (chosenEdge G α i))
  let freeHoles := (List.range n).filter (fun j => !(decide (j ∈ protList)))
  have hfree_len : freeHoles.length + protList.length ≥ n := by
    have hgen : ∀ (L R : List Nat), L.Nodup → (L.filter (fun j => !(decide (j ∈ R)))).length + R.length ≥ L.length := by
      intro L R; induction R generalizing L with
      | nil =>
        intro _; have hf : ∀ M : List Nat, M.filter (fun _ => true) = M := by
          intro M; induction M with | nil => rfl | cons _ xs ih => simp [ih]
        simp only [List.not_mem_nil, decide_false, Bool.not_false, List.length_nil, Nat.add_zero]
        rw [hf]; exact Nat.le_refl _
      | cons a rest ih =>
        intro hLnd
        have hstep : ∀ (M : List Nat), M.Nodup → (M.filter (fun j => !(decide (j = a)))).length + 1 ≥ M.length := by
          intro M; induction M with
          | nil => intro _; simp
          | cons z zs ihM =>
            intro hnd; rcases List.nodup_cons.mp hnd with ⟨hz, hzs⟩
            simp only [List.filter_cons, List.length_cons]
            by_cases hza : z = a
            · subst hza
              have heq : zs.filter (fun j => !(decide (j = z))) = zs := by
                have haux : ∀ Q : List Nat, z ∉ Q → Q.filter (fun j => !(decide (j = z))) = Q := by
                  intro Q; induction Q with
                  | nil => intro _; rfl
                  | cons u us ihu =>
                    intro hnot; have hne : u ≠ z := fun h => hnot (h ▸ List.mem_cons_self)
                    simp only [List.filter_cons, hne, decide_false, Bool.not_false, ↓reduceIte]
                    congr 1; exact ihu (fun hm => hnot (List.mem_cons_of_mem u hm))
                exact haux zs hz
              simp [heq]
            · simp only [hza, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
              have := ihM hzs; omega
        have hfilt_eq : L.filter (fun j => !(decide (j ∈ a :: rest))) =
            (L.filter (fun j => !(decide (j ∈ rest)))).filter (fun j => !(decide (j = a))) := by
          rw [List.filter_filter]
          have hcongr : ∀ M : List Nat, M.filter (fun j => !(decide (j ∈ a :: rest))) =
              M.filter (fun j => !(decide (j = a)) && !(decide (j ∈ rest))) := by
            intro M; induction M with
            | nil => rfl
            | cons z zs ihM =>
              rw [List.filter_cons, List.filter_cons]
              by_cases hza : z = a <;> by_cases hzr : z ∈ rest <;> simp [hza, hzr, ihM]
          exact hcongr L
        rw [hfilt_eq]
        have h1 := hstep (L.filter (fun j => !(decide (j ∈ rest)))) (list_nodup_filter (fun j => !(decide (j ∈ rest))) L hLnd)
        have h2 := ih L hLnd
        simp only [List.length_cons]; omega
    have := hgen (List.range n) protList List.nodup_range
    rw [List.length_range] at this; exact this
  have hsub : ∀ j ∈ freeHoles, j ∈ C.map (fun u => G.hole u.1) := by
    intro j hj
    rcases List.mem_filter.mp hj with ⟨hj_rg, hnot_prot⟩
    have hjlt := List.mem_range.mp hj_rg
    have hjnot : j ∉ protList := by intro hm; simp [hm] at hnot_prot
    let eStar := p * n + j
    have heStar_lt : eStar < G.numEdges := by
      have h1 : (p + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [G, completePHPGraph, eStar]; omega
    have hpigStar : G.pigeon eStar = p := by
      dsimp only [G, completePHPGraph, eStar]
      rw [Nat.mul_comm p n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjlt, Nat.add_zero]
    have hholeStar : G.hole eStar = j := by
      dsimp only [G, completePHPGraph, eStar]
      rw [Nat.mul_comm p n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
    let α' : Nat → Bool := fun e =>
      if e < G.numEdges ∧ G.hole e = j then decide (e = eStar) else α e
    have hms_full : MatchSatisfies G P α' = true := by
      simp only [MatchSatisfies, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true'] at hms' ⊢
      constructor
      · apply (holeSat_eq_true_iff G α').mpr
        intro e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
        by_cases hj1 : G.hole e1 = j
        · have hj2 : G.hole e2 = j := by rw [← hhole, hj1]
          have h1' : e1 = eStar := by simp only [α', he1, hj1, and_self, ↓reduceIte, decide_eq_true_eq] at h1; exact h1
          have h2' : e2 = eStar := by simp only [α', he2, hj2, and_self, ↓reduceIte, decide_eq_true_eq] at h2; exact h2
          omega
        · have hj2 : G.hole e2 ≠ j := by rw [← hhole]; exact hj1
          simp only [α', hj1, hj2, and_false, ↓reduceIte] at h1 h2
          exact (holeSat_eq_true_iff G α).mp hms'.1 e1 he1 e2 he2 hne hhole ⟨h1, h2⟩
      · intro i hi
        by_cases hip : i = p
        · subst hip; right
          apply List.any_eq_true.mpr
          refine ⟨eStar, (G.hpe_iff i hi eStar heStar_lt).mpr hpigStar, ?_⟩
          simp [α', heStar_lt, hholeStar]
        · cases hPi : P i
          · exact Or.inl rfl
          · right
            have hP'i : P' i = true := by
              have hbeq : (i == p) = false := beq_false_of_ne hip
              simp [P', removePigeon, hbeq, hPi]
            rcases hms'.2 i hi with hbad | hpsat
            · rw [hP'i] at hbad; cases hbad
            · have hch := chosenEdge_spec G α i hpsat
              have hhole_ne : G.hole (chosenEdge G α i) ≠ j := by
                intro heq
                exact hjnot (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hP'i⟩, heq⟩)
              refine List.any_eq_true.mpr ⟨chosenEdge G α i, hch.1, ?_⟩
              simp only [α', hhole_ne, and_false, ↓reduceIte]
              exact hch.2
    have hCtrue : evalClause α' C = true := himp α' hms_full
    rcases List.any_eq_true.mp hCtrue with ⟨u, huC, hut⟩
    have huf : evalLit α u = false := by
      cases hb : evalLit α u
      · rfl
      · exfalso; have ht : evalClause α C = true := List.any_eq_true.mpr ⟨u, huC, hb⟩
        rw [ht] at hCfalse; cases hCfalse
    have hne_val : α' u.1 ≠ α u.1 := by
      intro heq; simp only [evalLit] at hut huf; rw [heq] at hut; rw [hut] at huf; cases huf
    have hhole_u : G.hole u.1 = j := by
      by_cases hc : u.1 < G.numEdges ∧ G.hole u.1 = j
      · exact hc.2
      · exfalso; apply hne_val; simp [α', hc]
    exact List.mem_map.mpr ⟨u, huC, hhole_u⟩
  have hlen_le : freeHoles.length ≤ (C.map (fun u => G.hole u.1)).length :=
    nodup_subset_length_le freeHoles _ (list_nodup_filter _ _ List.nodup_range) hsub
  rw [List.length_map] at hlen_le
  have hprot_len : protList.length = setCard (n + 1) P' := by simp [protList, setCard]
  omega

/-- **THEOREM 3 (`standard_php_linear_width_lower_bound`):**
    For EVERY `n ≥ 3`, EVERY General DAG Resolution refutation `π` of standard `PHP^{n+1}_n`
    (`gphpCNF (completePHPGraph n _)`, with vars `< (n + 1) * n`) contains a clause of width
    **`≥ n / 3 + 1`**! -/
theorem standard_php_linear_width_lower_bound (n : Nat) (hn : n ≥ 3)
    (π : List Clause) (hval : ValidDagProof (gphpCNF (completePHPGraph n (by omega))) π) (hbot : [] ∈ π)
    (hπvars : ∀ C ∈ π, ∀ u ∈ C, u.1 < (completePHPGraph n (by omega)).numEdges) :
    ∃ C ∈ π, C.length ≥ n / 3 + 1 := by
  let G := completePHPGraph n (by omega)
  let t := n / 3
  have ht1 : t ≥ 1 := by omega
  have h2t_le : 2 * t ≤ n := by omega
  rcases validDagFrom_medium_clause G t ht1 π [] hval hπvars (fun _ h => by cases h) with hall | hex
  · exact absurd (hasComplex_mono_r G [] (by omega) (hall [] hbot))
      (not_hasComplex_nil_of_hall G n (completePHP_hall n (by omega)))
  · rcases hex with ⟨C, hCπ, hC2t, hCnot⟩
    have hCvars := hπvars C hCπ
    rcases exists_min_complex G C hCvars (2 * t) hC2t with ⟨k0, hk0le, ⟨P, hPcard, hPimp⟩, hmin⟩
    have hk0_gt : t < k0 := by
      rcases Nat.lt_or_ge t k0 with hlt | hge
      · exact hlt
      · exact absurd (hasComplex_mono_r G C hge ⟨P, hPcard, hPimp⟩) hCnot
    have hPcard_eq : setCard (n + 1) P = k0 := by
      have hPcard' : setCard (n + 1) P ≤ k0 := hPcard
      rcases Nat.lt_or_ge (setCard (n + 1) P) k0 with hlt | hge
      · exact absurd ⟨P, Nat.le_refl _, hPimp⟩ (hmin (setCard (n + 1) P) hlt)
      · omega
    have hPmin : ∀ P' : Nat → Bool, setCard (n + 1) P' < setCard (n + 1) P → ¬ ImpliesClause G P' C := by
      intro P' hlt' himp'
      exact hmin (setCard (n + 1) P') (by omega) ⟨P', Nat.le_refl _, himp'⟩
    have hw := standard_php_width_of_min_complex n (by omega) P C hCvars (by omega) hPimp hPmin
    exact ⟨C, hCπ, by omega⟩

/-! ==========================================================================
    SECTION 7: KERNEL-VERIFIED CONCRETE 3-SAT WITNESS (`K_{4, 3}`, 22 CLAUSES)
    ========================================================================== -/

/-- **THEOREM 4 (`k43_gphp_3sat_witness`):**
    Kernel-verified concrete **3-SAT** Pigeonhole witness `PHP^4_3 = G-PHP(K_{4, 3})`:
    - `4` pigeons, `3` holes, `12` variables, `22` clauses of width `≤ 3` (`Is3CNF`)
    - Constructively UNSAT (`∀ α, evalCNF α = false`)
    - EVERY General DAG Resolution refutation contains a clause of width `≥ 2`! -/
theorem k43_gphp_3sat_witness :
    let G := completePHPGraph 3 (by omega)
    (gphpCNF G).length = 22 ∧
    (∀ C ∈ gphpCNF G, C.length ≤ 3) ∧
    (∀ α : Nat → Bool, evalCNF α (gphpCNF G) = false) ∧
    ∀ (π : List Clause), ValidDagProof (gphpCNF G) π → [] ∈ π →
      (∀ C ∈ π, ∀ u ∈ C, u.1 < G.numEdges) →
      ∃ C ∈ π, C.length ≥ 2 := by
  refine ⟨by decide, ?_, gphpCNF_unsat_of_more_pigeons _ (by decide), ?_⟩
  · have hdeg : ∀ i < (completePHPGraph 3 (by omega)).numPigeons,
        ((completePHPGraph 3 (by omega)).pigeonEdges i).length ≤ 3 := by
      intro i _; simp [completePHPGraph]
    exact fun C hC => (gphpCNF_clause_props _ 3 hdeg (by omega) C hC).2.1
  · intro π hval hbot hπvars
    exact standard_php_linear_width_lower_bound 3 (by omega) π hval hbot hπvars

end PigeonholeResolutionExpLowerBound
