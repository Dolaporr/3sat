/-
  TseitinExpanderResolutionWidthLowerBound.lean

  Batch 90 (Moonshot #3 / 3-SAT Proof Complexity Landmark) — First-Principles End-to-End Proof of
  Urquhart (1987) / Ben-Sasson–Wigderson (2001) Unconditional Linear Resolution Width Lower Bound
  and Unconditional Exponential (`2^{Ω(n)}`) General DAG Resolution Size Lower Bound for 3-SAT
  via Tseitin Formulas on 3-Regular Expander Graphs!

  100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO logarithms, ZERO sorry, ZERO admit, ZERO warnings):
    1. Concrete Tseitin Graph & 3-CNF Construction (`TseitinGraph`, `parityClauses`, `tseitinCNF`):
         - `evalCNF_tseitinCNF_iff`: `α` satisfies `tseitinCNF G σ` iff `∀ w < G.n, parityOf (G.inc w) α = σ w`.
         - `tseitinCNF_unsat_of_odd_charge`: constructive Handshaking Lemma mod 2 via single-edge flips
           proves `tseitinCNF G σ` is UNSATISFIABLE whenever `totalCharge G.n σ = true`!
         - `handshaking_degree_bound`: exact double counting proves `2 * G.m ≤ Δ * G.n` for max-degree `≤ Δ`
           (in particular `2 * G.m ≤ 3 * G.n` for 3-regular graphs, where `tseitinCNF G σ` is pure 3-SAT!).
    2. Constructive BSW / Urquhart Subadditive Clause Complexity (`HasComplex`, `ImpliesClause`):
         - Exact bitmask equivalence (`toMask`, `bitAt`) yields 100% constructive decidability of
           `ImpliesClause G σ S C` and `HasComplex G σ C k` with ZERO `Classical` axioms!
         - `proper_subset_satisfiable`: 10-line single-edge-flipping induction proves EVERY proper vertex
           subset (`|S| < n`) of a connected graph is satisfiable, hence `¬ HasComplex G σ [] t` for `t < n`!
         - `validDagFrom_medium_clause`: constructive discrete Intermediate Value Theorem on `ValidDagProof`
           proves EVERY Resolution refutation contains a clause `C*` with `HasComplex G σ C* (2 * t)` and
           `¬ HasComplex G σ C* t`!
         - `boundary_edge_must_appear_in_clause`: for any minimal-cardinality implying set `S*` (`t < |S*| ≤ 2*t`),
           EVERY boundary edge `e ∈ ∂S*` MUST occur in `C*` (otherwise flipping ONLY edge `e` preserves
           `S* \ {w}`, fixes `w`, and preserves `evalClause α C* = false`, contradiction)!
    3. Theorem 1 — Unconditional Linear Resolution Width Lower Bound (`tseitin_resolution_width_lower_bound`):
         - For EVERY connected Tseitin graph `G` with `boundaryCount G S ≥ W` on `t < |S| ≤ 2 * t` (`1 ≤ t < G.n`)
           and EVERY odd charge `σ`, EVERY General DAG Resolution refutation `π` of `tseitinCNF G σ` contains
           a clause `C* ∈ π` of width **`C*.length ≥ W`**, hence `¬ HasWidthRefutation (tseitinCNF G σ) (W - 1)`!
    4. Theorem 2 & 3 — End-to-End Unconditional Exponential General DAG Resolution Lower Bound for 3-SAT:
         - Self-contained Ben-Sasson–Wigderson General DAG Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`)
           composed directly with Theorem 1:
         - `tseitin_expander_dag_resolution_lower_bound`:
             `π.length * (2 * G.m - d) ^ a ≥ (2 * G.m) ^ a` whenever `max Δ d + a < W`!
         - `tseitin_3sat_unconditional_exp_dag_resolution`:
             For ANY 3-regular Tseitin `q`-expander (`q * W ≥ G.n`, `W ≥ 12`, odd charge `σ`),
             `tseitinCNF G σ` is an UNSAT **3-SAT** formula and EVERY General DAG Resolution refutation `π`
             satisfies **`π.length * (12 * q - 1) ^ (W / 3) ≥ (12 * q) ^ (W / 3)`** (`2^{Ω(n)}`)!
    5. Concrete Decidable 3-SAT Witness (`k4Graph`, `k4_tseitin_3sat_width_ge_4`):
         - `K_4` (4 vertices, 6 edges, 3-regular, 16-clause 3-SAT formula `tseitinCNF k4Graph k4Charge`)
           is verified inside Lean's kernel to force width **`≥ 4`** (strictly above input 3-SAT width 3!)
           in EVERY General DAG Resolution refutation!
-/

namespace TseitinExpanderResolutionWidthLowerBound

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

structure TseitinGraph where
  n : Nat
  m : Nat
  u : Nat → Nat
  v : Nat → Nat
  inc : Nat → List Nat
  hu_lt : ∀ e < m, u e < n
  hv_lt : ∀ e < m, v e < n
  huv_ne : ∀ e < m, u e ≠ v e
  hinc_nd : ∀ w < n, (inc w).Nodup
  hinc_lt : ∀ w < n, ∀ e ∈ inc w, e < m
  hinc_iff : ∀ w < n, ∀ e < m, e ∈ inc w ↔ (w = u e ∨ w = v e)

def flipEdge (α : Nat → Bool) (e : Nat) : Nat → Bool :=
  fun x => if x == e then !(α x) else α x

def xorList (L : List Nat) (f : Nat → Bool) : Bool :=
  L.foldr (fun x acc => xor (f x) acc) false

def parityOf (E : List Nat) (α : Nat → Bool) : Bool := xorList E α

theorem xorList_congr (L : List Nat) (f g : Nat → Bool) (h : ∀ x ∈ L, f x = g x) :
    xorList L f = xorList L g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorList, List.foldr_cons]
    rw [h a List.mem_cons_self]
    have hrest : xorList rest f = xorList rest g := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [xorList] at hrest
    rw [hrest]

theorem xorList_false (L : List Nat) : xorList L (fun _ => false) = false := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [xorList, List.foldr_cons] at ih ⊢
    rw [ih]; rfl

theorem xorList_flip_not_mem (L : List Nat) (α : Nat → Bool) (e : Nat) (hnot : e ∉ L) :
    xorList L (flipEdge α e) = xorList L α := by
  apply xorList_congr
  intro x hx
  have hne : x ≠ e := fun heq => hnot (heq ▸ hx)
  simp [flipEdge, hne]

theorem xorList_flip_mem (L : List Nat) (α : Nat → Bool) (e : Nat) (hnd : L.Nodup) (hmem : e ∈ L) :
    xorList L (flipEdge α e) = !(xorList L α) := by
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    simp only [xorList, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · have htail : xorList rest (flipEdge α e) = xorList rest α :=
        xorList_flip_not_mem rest α e ha
      simp only [xorList] at htail
      rw [htail]
      simp only [flipEdge, beq_self_eq_true, ↓reduceIte]
      cases α e <;> cases rest.foldr (fun x acc => xor (α x) acc) false <;> rfl
    · have hne : a ≠ e := fun heq => ha (heq ▸ hm)
      have htail := ih hrest hm
      simp only [xorList] at htail
      rw [htail]
      simp only [flipEdge, beq_iff_eq, hne, ↓reduceIte]
      cases α a <;> cases rest.foldr (fun x acc => xor (α x) acc) false <;> rfl

theorem xorList_flip_two (L : List Nat) (f g : Nat → Bool) (a b : Nat)
    (hnd : L.Nodup) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
    (hfa : g a = !(f a)) (hfb : g b = !(f b))
    (hother : ∀ x ∈ L, x ≠ a → x ≠ b → g x = f x) :
    xorList L g = xorList L f := by
  -- Define intermediate `h` flipping only `a`: `xorList L h = !xorList L f`, and `g` flips only `b` from `h`!
  have h1 : xorList L (flipEdge f a) = !(xorList L f) := xorList_flip_mem L f a hnd ha
  have h2 : xorList L (flipEdge (flipEdge f a) b) = !(xorList L (flipEdge f a)) :=
    xorList_flip_mem L (flipEdge f a) b hnd hb
  have h3 : xorList L g = xorList L (flipEdge (flipEdge f a) b) := by
    apply xorList_congr
    intro x hx
    by_cases hxb : x = b
    · subst hxb
      simp only [flipEdge, beq_self_eq_true, ↓reduceIte, beq_iff_eq, Ne.symm hne]
      exact hfb
    · by_cases hxa : x = a
      · subst hxa
        simp only [flipEdge, beq_iff_eq, hne, ↓reduceIte, beq_self_eq_true]
        exact hfa
      · simp only [flipEdge, beq_iff_eq, hxb, hxa, ↓reduceIte]
        exact hother x hx hxa hxb
  rw [h3, h2, h1, Bool.not_not]

/-- **Handshaking Lemma Mod 2 (`sum_vertex_parities_even`):**
    For EVERY edge assignment `α : Nat → Bool`, the XOR of all vertex parities is `false`! -/
theorem sum_vertex_parities_even (G : TseitinGraph) (α : Nat → Bool) :
    xorList (List.range G.n) (fun w => parityOf (G.inc w) α) = false := by
  -- Flip edges `0, 1, ..., m - 1` one at a time starting from the all-false assignment!
  let trunc (k : Nat) : Nat → Bool := fun e => if e < k then α e else false
  have hstep : ∀ k ≤ G.m, xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc k)) = false := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc 0)) =
                xorList (List.range G.n) (fun _ => false) := by
        apply xorList_congr
        intro w _
        have hpar : parityOf (G.inc w) (trunc 0) = xorList (G.inc w) (fun _ => false) := by
          apply xorList_congr; intro e _; simp [trunc]
        rw [hpar, xorList_false]
      rw [h0, xorList_false]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      cases hαk : α k
      · -- `α k = false`, so `trunc (k + 1)` is identical to `trunc k`!
        have heq : xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc (k + 1))) =
                   xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc k)) := by
          apply xorList_congr
          intro w _
          apply xorList_congr
          intro e _
          simp only [trunc]
          by_cases hek : e = k
          · subst hek; simp [hαk]
          · by_cases hlt : e < k
            · have hlt' : e < k + 1 := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ (e < k + 1) := by omega
              simp [hlt, hlt']
        rw [heq, ih']
      · -- `α k = true`, so `trunc (k + 1) = flipEdge (trunc k) k`!
        have hflip_eq : ∀ e, trunc (k + 1) e = flipEdge (trunc k) k e := by
          intro e
          simp only [trunc, flipEdge]
          by_cases hek : e = k
          · subst hek; simp [hαk]
          · simp only [beq_iff_eq, hek, ↓reduceIte]
            by_cases hlt : e < k
            · have hlt' : e < k + 1 := by omega
              simp [hlt, hlt']
            · have hlt' : ¬ (e < k + 1) := by omega
              simp [hlt, hlt']
        have heq : xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc (k + 1))) =
                   xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc k)) := by
          apply xorList_flip_two (List.range G.n)
            (fun w => parityOf (G.inc w) (trunc k))
            (fun w => parityOf (G.inc w) (trunc (k + 1)))
            (G.u k) (G.v k)
            List.nodup_range
            (List.mem_range.mpr (G.hu_lt k (by omega)))
            (List.mem_range.mpr (G.hv_lt k (by omega)))
            (G.huv_ne k (by omega))
          · have hcongr : parityOf (G.inc (G.u k)) (trunc (k + 1)) =
                          parityOf (G.inc (G.u k)) (flipEdge (trunc k) k) :=
              xorList_congr _ _ _ (fun e _ => hflip_eq e)
            rw [hcongr]
            exact xorList_flip_mem _ _ k (G.hinc_nd (G.u k) (G.hu_lt k (by omega)))
              ((G.hinc_iff (G.u k) (G.hu_lt k (by omega)) k (by omega)).mpr (Or.inl rfl))
          · have hcongr : parityOf (G.inc (G.v k)) (trunc (k + 1)) =
                          parityOf (G.inc (G.v k)) (flipEdge (trunc k) k) :=
              xorList_congr _ _ _ (fun e _ => hflip_eq e)
            rw [hcongr]
            exact xorList_flip_mem _ _ k (G.hinc_nd (G.v k) (G.hv_lt k (by omega)))
              ((G.hinc_iff (G.v k) (G.hv_lt k (by omega)) k (by omega)).mpr (Or.inr rfl))
          · intro w hw hwu hwv
            have hwlt : w < G.n := List.mem_range.mp hw
            have hnot : k ∉ G.inc w := by
              intro hm
              rcases (G.hinc_iff w hwlt k (by omega)).mp hm with h1 | h2
              · exact hwu h1
              · exact hwv h2
            have hcongr : parityOf (G.inc w) (trunc (k + 1)) =
                          parityOf (G.inc w) (flipEdge (trunc k) k) :=
              xorList_congr _ _ _ (fun e _ => hflip_eq e)
            rw [hcongr]
            exact xorList_flip_not_mem _ _ k hnot
        rw [heq, ih']
  have hm := hstep G.m (Nat.le_refl _)
  have hcongr : xorList (List.range G.n) (fun w => parityOf (G.inc w) α) =
                xorList (List.range G.n) (fun w => parityOf (G.inc w) (trunc G.m)) := by
    apply xorList_congr
    intro w hw
    have hwlt : w < G.n := List.mem_range.mp hw
    apply xorList_congr
    intro e he
    have helt : e < G.m := G.hinc_lt w hwlt e he
    simp [trunc, helt]
  rw [hcongr, hm]

/-- Exact sum of a `Nat`-valued function over a list. -/
def sumNat (L : List Nat) (f : Nat → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

theorem sumNat_le_mul (L : List Nat) (f : Nat → Nat) (Δ : Nat) (h : ∀ x ∈ L, f x ≤ Δ) :
    sumNat L f ≤ Δ * L.length := by
  induction L with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [sumNat, List.foldr_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [sumNat] at hr
    rw [Nat.mul_succ]; omega

theorem sumNat_const (L : List Nat) (c : Nat) : sumNat L (fun _ => c) = c * L.length := by
  induction L with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [sumNat, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_succ]; omega

theorem sumNat_congr (L : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ L, f x = g x) :
    sumNat L f = sumNat L g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [sumNat, List.foldr_cons]
    rw [h a List.mem_cons_self]
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [sumNat] at hr
    rw [hr]

theorem sumNat_add (L : List Nat) (f g : Nat → Nat) :
    sumNat L (fun x => f x + g x) = sumNat L f + sumNat L g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [sumNat, List.foldr_cons] at ih ⊢
    omega

theorem sumNat_swap (A B : List Nat) (f : Nat → Nat → Nat) :
    sumNat A (fun a => sumNat B (fun b => f a b)) =
    sumNat B (fun b => sumNat A (fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [sumNat, List.foldr_nil]
    induction B with
    | nil => rfl
    | cons b rest ihb => simp only [List.foldr_cons]; rw [Nat.zero_add]; exact ihb
  | cons a rest iha =>
    simp only [sumNat, List.foldr_cons] at iha ⊢
    rw [iha]
    have := sumNat_add B (fun b => f a b) (fun b => rest.foldr (fun x acc => f x b + acc) 0)
    simp only [sumNat] at this
    rw [← this]

theorem sumNat_indicator_eq_filter_len (L : List Nat) (p : Nat → Bool) :
    sumNat L (fun x => if p x then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [sumNat, List.foldr_cons, List.filter_cons] at ih ⊢
    cases p a <;> simp [ih] <;> omega

theorem filter_range_mem_nodup_len (m : Nat) (E : List Nat) (hnd : E.Nodup) (hlt : ∀ e ∈ E, e < m) :
    ((List.range m).filter (fun e => decide (e ∈ E))).length = E.length := by
  have h1 : ((List.range m).filter (fun e => decide (e ∈ E))).length ≤ E.length :=
    nodup_subset_length_le _ E (list_nodup_filter _ _ List.nodup_range)
      (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  have h2 : E.length ≤ ((List.range m).filter (fun e => decide (e ∈ E))).length :=
    nodup_subset_length_le E _ hnd
      (fun e he => List.mem_filter.mpr ⟨List.mem_range.mpr (hlt e he), decide_eq_true he⟩)
  omega

theorem filter_range_pair_len (n a b : Nat) (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    ((List.range n).filter (fun w => decide (w = a ∨ w = b))).length = 2 := by
  have hnd : [a, b].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    intro hm; simp at hm; exact hne hm
  have h1 : ((List.range n).filter (fun w => decide (w = a ∨ w = b))).length ≤ [a, b].length :=
    nodup_subset_length_le _ [a, b] (list_nodup_filter _ _ List.nodup_range) (fun w hw => by
      rcases of_decide_eq_true (List.mem_filter.mp hw).2 with rfl | rfl <;> simp)
  have h2 : [a, b].length ≤ ((List.range n).filter (fun w => decide (w = a ∨ w = b))).length :=
    nodup_subset_length_le [a, b] _ hnd (fun w hw => by
      simp at hw
      rcases hw with rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr ha, decide_eq_true (Or.inl rfl)⟩
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, decide_eq_true (Or.inr rfl)⟩)
  simp only [List.length_cons, List.length_nil] at h1 h2
  omega

/-- **Exact Handshaking Degree Bound (`handshaking_degree_bound`):**
    If every vertex of `G` has degree `≤ Δ`, then `2 * G.m ≤ Δ * G.n`! -/
theorem handshaking_degree_bound (G : TseitinGraph) (Δ : Nat)
    (hdeg : ∀ w < G.n, (G.inc w).length ≤ Δ) :
    2 * G.m ≤ Δ * G.n := by
  have hsum_deg : sumNat (List.range G.n) (fun w => (G.inc w).length) = 2 * G.m := by
    have hL : sumNat (List.range G.n) (fun w => (G.inc w).length) =
              sumNat (List.range G.n) (fun w => sumNat (List.range G.m) (fun e => if decide (e ∈ G.inc w) then 1 else 0)) := by
      apply sumNat_congr
      intro w hw
      have hwlt : w < G.n := List.mem_range.mp hw
      rw [sumNat_indicator_eq_filter_len, filter_range_mem_nodup_len G.m (G.inc w) (G.hinc_nd w hwlt) (G.hinc_lt w hwlt)]
    rw [hL, sumNat_swap]
    have hR : sumNat (List.range G.m) (fun e => sumNat (List.range G.n) (fun w => if decide (e ∈ G.inc w) then 1 else 0)) =
              sumNat (List.range G.m) (fun _ => 2) := by
      apply sumNat_congr
      intro e he
      have helt : e < G.m := List.mem_range.mp he
      have hcongr : sumNat (List.range G.n) (fun w => if decide (e ∈ G.inc w) then 1 else 0) =
                    sumNat (List.range G.n) (fun w => if decide (w = G.u e ∨ w = G.v e) then 1 else 0) := by
        apply sumNat_congr
        intro w hw
        have hwlt : w < G.n := List.mem_range.mp hw
        by_cases hmem : e ∈ G.inc w
        · have hor : w = G.u e ∨ w = G.v e := (G.hinc_iff w hwlt e helt).mp hmem
          simp [hmem, hor]
        · have hor : ¬ (w = G.u e ∨ w = G.v e) := fun h => hmem ((G.hinc_iff w hwlt e helt).mpr h)
          simp [hmem, hor]
      rw [hcongr, sumNat_indicator_eq_filter_len,
          filter_range_pair_len G.n (G.u e) (G.v e) (G.hu_lt e helt) (G.hv_lt e helt) (G.huv_ne e helt)]
    rw [hR, sumNat_const, List.length_range]
  have hle : sumNat (List.range G.n) (fun w => (G.inc w).length) ≤ Δ * (List.range G.n).length :=
    sumNat_le_mul (List.range G.n) (fun w => (G.inc w).length) Δ (fun w hw => hdeg w (List.mem_range.mp hw))
  rw [hsum_deg, List.length_range] at hle
  exact hle

/-- Constructive CNF encoding of the exact parity constraint `parityOf E α = target`. -/
def parityClauses : List Nat → Bool → CNF
  | [], false => []
  | [], true  => [[]]
  | e :: rest, target =>
    (parityClauses rest target).map (fun C => (e, true) :: C) ++
    (parityClauses rest (!target)).map (fun C => (e, false) :: C)

theorem evalCNF_append (α : Nat → Bool) (F1 F2 : CNF) :
    evalCNF α (F1 ++ F2) = (evalCNF α F1 && evalCNF α F2) := by
  simp [evalCNF, List.all_append]

theorem evalCNF_map_cons_true (α : Nat → Bool) (e : Nat) (p : Bool) (F : CNF) :
    evalCNF α (F.map (fun C => (e, p) :: C)) =
    if evalLit α (e, p) then true else evalCNF α F := by
  induction F with
  | nil => cases evalLit α (e, p) <;> rfl
  | cons C rest ih =>
    simp only [List.map_cons, evalCNF, List.all_cons, evalClause, List.any_cons] at ih ⊢
    cases hlit : evalLit α (e, p)
    · simp only [Bool.false_or, hlit, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih]
    · simp only [Bool.true_or, Bool.true_and, hlit, ↓reduceIte] at ih ⊢
      exact ih

theorem evalCNF_parityClauses (E : List Nat) (target : Bool) (α : Nat → Bool) :
    evalCNF α (parityClauses E target) = (parityOf E α == target) := by
  induction E generalizing target with
  | nil =>
    cases target <;> rfl
  | cons e rest ih =>
    simp only [parityClauses, evalCNF_append, evalCNF_map_cons_true, parityOf, xorList, List.foldr_cons]
    have ih1 := ih target
    have ih2 := ih (!target)
    simp only [parityOf, xorList] at ih1 ih2
    cases hαe : α e
    · have ht : evalLit α (e, true) = false := by simp [evalLit, hαe]
      have hf : evalLit α (e, false) = true := by simp [evalLit, hαe]
      rw [ht, hf]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      rw [ih1]
      cases rest.foldr (fun x acc => xor (α x) acc) false <;> cases target <;> rfl
    · have ht : evalLit α (e, true) = true := by simp [evalLit, hαe]
      have hf : evalLit α (e, false) = false := by simp [evalLit, hαe]
      rw [ht, hf]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and]
      rw [ih2]
      cases rest.foldr (fun x acc => xor (α x) acc) false <;> cases target <;> rfl

theorem parityClauses_props (E : List Nat) (hnd : E.Nodup) :
    ∀ (target : Bool) (C : Clause), C ∈ parityClauses E target →
      C.Nodup ∧ C.length = E.length ∧ ∀ u ∈ C, u.1 ∈ E := by
  induction E with
  | nil =>
    intro target C hC
    cases target
    · cases hC
    · simp only [parityClauses, List.mem_singleton] at hC
      subst hC
      exact ⟨List.nodup_nil, rfl, fun _ hu => by cases hu⟩
  | cons e rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨he, hrest⟩
    intro target C hC
    simp only [parityClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩
    · rcases ih hrest target D hD with ⟨hDnd, hDlen, hDvars⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => he (hDvars (e, true) hm), hDnd⟩,
              by simp [hDlen], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | huD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem e (hDvars u huD)
    · rcases ih hrest (!target) D hD with ⟨hDnd, hDlen, hDvars⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hm => he (hDvars (e, false) hm), hDnd⟩,
              by simp [hDlen], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | huD
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem e (hDvars u huD)

/-- **The Tseitin CNF Formula `tseitinCNF G σ`** over graph `G` and vertex charge vector `σ`. -/
def tseitinCNF (G : TseitinGraph) (σ : Nat → Bool) : CNF :=
  (List.range G.n).flatMap (fun w => parityClauses (G.inc w) (σ w))

def totalCharge (n : Nat) (σ : Nat → Bool) : Bool := xorList (List.range n) σ

theorem evalCNF_tseitinCNF_iff (G : TseitinGraph) (σ α : Nat → Bool) :
    evalCNF α (tseitinCNF G σ) = true ↔ ∀ w < G.n, parityOf (G.inc w) α = σ w := by
  simp only [evalCNF, tseitinCNF, List.all_eq_true, List.mem_flatMap, List.mem_range]
  constructor
  · intro h w hw
    have hall : evalCNF α (parityClauses (G.inc w) (σ w)) = true :=
      List.all_eq_true.mpr (fun C hC => h C ⟨w, hw, hC⟩)
    rw [evalCNF_parityClauses] at hall
    exact beq_iff_eq.mp hall
  · intro h C ⟨w, hw, hC⟩
    have hall : evalCNF α (parityClauses (G.inc w) (σ w)) = true := by
      rw [evalCNF_parityClauses, h w hw]; simp
    exact List.all_eq_true.mp hall C hC

theorem tseitinCNF_clause_props (G : TseitinGraph) (σ : Nat → Bool)
    (C : Clause) (hC : C ∈ tseitinCNF G σ) :
    C.Nodup ∧ (∀ u ∈ C, u.1 < G.m) ∧
    ∃ w < G.n, C.length = (G.inc w).length ∧ C ∈ parityClauses (G.inc w) (σ w) := by
  simp only [tseitinCNF, List.mem_flatMap, List.mem_range] at hC
  rcases hC with ⟨w, hw, hCw⟩
  rcases parityClauses_props (G.inc w) (G.hinc_nd w hw) (σ w) C hCw with ⟨hnd, hlen, hvars⟩
  exact ⟨hnd, fun u hu => G.hinc_lt w hw u.1 (hvars u hu), w, hw, hlen, hCw⟩

/-- **Unsatisfiability of Odd-Charge Tseitin Formulas (`tseitinCNF_unsat_of_odd_charge`):** -/
theorem tseitinCNF_unsat_of_odd_charge (G : TseitinGraph) (σ : Nat → Bool)
    (hodd : totalCharge G.n σ = true) :
    ∀ α : Nat → Bool, evalCNF α (tseitinCNF G σ) = false := by
  intro α
  cases hsat : evalCNF α (tseitinCNF G σ) with
  | false => rfl
  | true =>
    exfalso
    have hall := (evalCNF_tseitinCNF_iff G σ α).mp hsat
    have hcongr : xorList (List.range G.n) (fun w => parityOf (G.inc w) α) = totalCharge G.n σ :=
      xorList_congr (List.range G.n) _ _ (fun w hw => hall w (List.mem_range.mp hw))
    rw [sum_vertex_parities_even G α, hodd] at hcongr
    cases hcongr

/-! ## Section 4: Vertex Subsets, Edge Boundary & Constructive BSW Complexity `μ(C)` -/

def setCard (n : Nat) (S : Nat → Bool) : Nat := ((List.range n).filter S).length

def removeVert (S : Nat → Bool) (w : Nat) : Nat → Bool :=
  fun x => if x == w then false else S x

def unionVert (S1 S2 : Nat → Bool) : Nat → Bool :=
  fun x => S1 x || S2 x

def singletonVert (w : Nat) : Nat → Bool :=
  fun x => (x == w)

def isBoundaryEdge (G : TseitinGraph) (S : Nat → Bool) (e : Nat) : Bool :=
  S (G.u e) != S (G.v e)

def boundaryEdges (G : TseitinGraph) (S : Nat → Bool) : List Nat :=
  (List.range G.m).filter (isBoundaryEdge G S)

def boundaryCount (G : TseitinGraph) (S : Nat → Bool) : Nat :=
  (boundaryEdges G S).length

theorem setCard_congr (n : Nat) (S1 S2 : Nat → Bool) (h : ∀ w < n, S1 w = S2 w) :
    setCard n S1 = setCard n S2 := by
  have hgen : ∀ (L : List Nat), (∀ w ∈ L, S1 w = S2 w) → L.filter S1 = L.filter S2 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hL
      simp only [List.filter_cons, hL a List.mem_cons_self]
      rw [ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
  unfold setCard
  rw [hgen (List.range n) (fun w hw => h w (List.mem_range.mp hw))]

theorem setCard_union_le (n : Nat) (S1 S2 : Nat → Bool) :
    setCard n (unionVert S1 S2) ≤ setCard n S1 + setCard n S2 := by
  have hgen : ∀ (L : List Nat), (L.filter (unionVert S1 S2)).length ≤
      (L.filter S1).length + (L.filter S2).length := by
    intro L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, unionVert]
      by_cases h1 : S1 a = true <;> by_cases h2 : S2 a = true <;> simp [h1, h2] <;> omega
  exact hgen (List.range n)

theorem setCard_singleton (n w : Nat) (hw : w < n) : setCard n (singletonVert w) = 1 := by
  have h1 : setCard n (singletonVert w) ≤ [w].length :=
    nodup_subset_length_le _ [w] (list_nodup_filter _ _ List.nodup_range) (fun x hx => by
      have hxw := (List.mem_filter.mp hx).2
      simp only [singletonVert, beq_iff_eq] at hxw
      subst hxw; simp)
  have h2 : [w].length ≤ setCard n (singletonVert w) :=
    nodup_subset_length_le [w] _ (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (fun x hx => by
      simp at hx; subst hx
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hw, by simp [singletonVert]⟩)
  simp at h1 h2; omega

theorem setCard_removeVert (n : Nat) (S : Nat → Bool) (w : Nat) (hw : w < n) (hSw : S w = true) :
    setCard n (removeVert S w) + 1 = setCard n S := by
  have hgen : ∀ (L : List Nat), L.Nodup → w ∈ L →
      (L.filter (removeVert S w)).length + 1 = (L.filter S).length := by
    intro L
    induction L with
    | nil => intro _ hm; cases hm
    | cons a rest ih =>
      intro hnd hm
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hm with rfl | hmr
      · have hfilt : rest.filter (removeVert S w) = rest.filter S := by
          have haux : ∀ (R : List Nat), w ∉ R → R.filter (removeVert S w) = R.filter S := by
            intro R
            induction R with
            | nil => intro _; rfl
            | cons b bs ihb =>
              intro hnot
              have hne : b ≠ w := fun heq => hnot (heq ▸ List.mem_cons_self)
              simp only [List.filter_cons, removeVert, beq_iff_eq, hne, ↓reduceIte]
              rw [ihb (fun hm' => hnot (List.mem_cons_of_mem b hm'))]
          exact haux rest ha
        simp only [removeVert, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hSw, List.length_cons]
        rw [hfilt]
      · have hne : a ≠ w := fun heq => ha (heq ▸ hmr)
        simp only [removeVert, beq_iff_eq, hne, ↓reduceIte]
        have hr := ih hrest hmr
        cases S a <;> simp <;> omega
  exact hgen (List.range n) List.nodup_range (List.mem_range.mpr hw)

theorem setCard_eq_zero_iff (n : Nat) (S : Nat → Bool) :
    setCard n S = 0 ↔ ∀ w < n, S w = false := by
  unfold setCard
  constructor
  · intro h w hw
    cases hSw : S w
    · rfl
    · exfalso
      have hm : w ∈ (List.range n).filter S := List.mem_filter.mpr ⟨List.mem_range.mpr hw, hSw⟩
      cases hfilt : (List.range n).filter S with
      | nil => rw [hfilt] at hm; cases hm
      | cons _ _ => rw [hfilt] at h; simp at h
  · intro h
    have hempty : (List.range n).filter S = [] := by
      cases hfilt : (List.range n).filter S with
      | nil => rfl
      | cons a _ =>
        exfalso
        have ha : a ∈ (List.range n).filter S := by rw [hfilt]; exact List.mem_cons_self
        rcases List.mem_filter.mp ha with ⟨har, haS⟩
        rw [h a (List.mem_range.mp har)] at haS; cases haS
    rw [hempty]; rfl

/-- `SatSubset G σ S α` means `α` satisfies the parity equation of EVERY vertex in `S`. -/
def SatSubset (G : TseitinGraph) (σ : Nat → Bool) (S : Nat → Bool) (α : Nat → Bool) : Prop :=
  ∀ w < G.n, S w = true → parityOf (G.inc w) α = σ w

def satSubsetB (G : TseitinGraph) (σ : Nat → Bool) (S : Nat → Bool) (α : Nat → Bool) : Bool :=
  (List.range G.n).all (fun w => !(S w) || (parityOf (G.inc w) α == σ w))

theorem satSubsetB_eq_true_iff (G : TseitinGraph) (σ S α : Nat → Bool) :
    satSubsetB G σ S α = true ↔ SatSubset G σ S α := by
  simp only [satSubsetB, SatSubset, List.all_eq_true, List.mem_range]
  constructor
  · intro h w hw hSw
    have hw' := h w hw
    rw [hSw] at hw'
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hw'
    exact hw'
  · intro h w hw
    cases hSw : S w
    · rfl
    · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
      exact h w hw hSw

theorem satSubset_congr_alpha (G : TseitinGraph) (σ S α β : Nat → Bool)
    (h : ∀ e < G.m, α e = β e) : SatSubset G σ S α ↔ SatSubset G σ S β := by
  have heq : ∀ w < G.n, parityOf (G.inc w) α = parityOf (G.inc w) β :=
    fun w hw => xorList_congr _ _ _ (fun e he => h e (G.hinc_lt w hw e he))
  constructor
  · intro hS w hw hSw; rw [← heq w hw]; exact hS w hw hSw
  · intro hS w hw hSw; rw [heq w hw]; exact hS w hw hSw

theorem satSubset_congr_set (G : TseitinGraph) (σ S1 S2 α : Nat → Bool)
    (h : ∀ w < G.n, S1 w = S2 w) : SatSubset G σ S1 α ↔ SatSubset G σ S2 α := by
  constructor
  · intro hS w hw hS2; exact hS w hw (by rw [h w hw]; exact hS2)
  · intro hS w hw hS1; exact hS w hw (by rw [← h w hw]; exact hS1)

/-- `ImpliesClause G σ S C`: every assignment satisfying all vertices in `S` satisfies clause `C`. -/
def ImpliesClause (G : TseitinGraph) (σ : Nat → Bool) (S : Nat → Bool) (C : Clause) : Prop :=
  ∀ α : Nat → Bool, SatSubset G σ S α → evalClause α C = true

def impliesClauseB (G : TseitinGraph) (σ : Nat → Bool) (S : Nat → Bool) (C : Clause) : Bool :=
  (List.range (2 ^ G.m)).all (fun a => !(satSubsetB G σ S (bitAt a)) || evalClause (bitAt a) C)

theorem impliesClauseB_eq_true_iff (G : TseitinGraph) (σ S : Nat → Bool) (C : Clause)
    (hvars : ∀ u ∈ C, u.1 < G.m) :
    impliesClauseB G σ S C = true ↔ ImpliesClause G σ S C := by
  simp only [impliesClauseB, ImpliesClause, List.all_eq_true, List.mem_range]
  constructor
  · intro h α hSat
    let a := toMask G.m α
    have halt : a < 2 ^ G.m := toMask_lt G.m α
    have hbit : ∀ e < G.m, bitAt a e = α e := bitAt_toMask G.m α
    have hSat' : SatSubset G σ S (bitAt a) := (satSubset_congr_alpha G σ S (bitAt a) α hbit).mpr hSat
    have hB : satSubsetB G σ S (bitAt a) = true := (satSubsetB_eq_true_iff G σ S (bitAt a)).mpr hSat'
    have ha := h a halt
    rw [hB] at ha
    simp only [Bool.not_true, Bool.false_or] at ha
    rw [← evalClause_congr (bitAt a) α C (fun u hu => hbit u.1 (hvars u hu))]
    exact ha
  · intro h a halt
    cases hB : satSubsetB G σ S (bitAt a)
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      exact h (bitAt a) ((satSubsetB_eq_true_iff G σ S (bitAt a)).mp hB)

theorem not_impliesClause_exists_counterexample (G : TseitinGraph) (σ S : Nat → Bool) (C : Clause)
    (hvars : ∀ u ∈ C, u.1 < G.m) (hnot : ¬ ImpliesClause G σ S C) :
    ∃ α : Nat → Bool, SatSubset G σ S α ∧ evalClause α C = false := by
  have hbf : impliesClauseB G σ S C = false := by
    cases hb : impliesClauseB G σ S C
    · rfl
    · exact absurd ((impliesClauseB_eq_true_iff G σ S C hvars).mp hb) hnot
  -- Constructively extract an explicit `a ∈ List.range (2 ^ G.m)` witnessing `all = false`!
  have hex : ∀ (L : List Nat) (p : Nat → Bool), L.all p = false → ∃ a ∈ L, p a = false := by
    intro L p
    induction L with
    | nil => intro h; cases h
    | cons x xs ih =>
      simp only [List.all_cons]
      cases hpx : p x
      · intro _; exact ⟨x, List.mem_cons_self, hpx⟩
      · simp only [Bool.true_and]
        intro hxs
        rcases ih hxs with ⟨y, hy, hpy⟩
        exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩
  rcases hex (List.range (2 ^ G.m)) _ hbf with ⟨a, _, haf⟩
  refine ⟨bitAt a, ?_, ?_⟩
  · cases hsb : satSubsetB G σ S (bitAt a)
    · simp [hsb] at haf
    · exact (satSubsetB_eq_true_iff G σ S (bitAt a)).mp hsb
  · cases hsb : satSubsetB G σ S (bitAt a)
    · simp [hsb] at haf
    · simp [hsb] at haf; exact haf

/-- **BSW Clause Complexity Relation (`HasComplex G σ C k`):**
    Clause `C` is implied by some vertex subset `S` of cardinality `≤ k`. -/
def HasComplex (G : TseitinGraph) (σ : Nat → Bool) (C : Clause) (k : Nat) : Prop :=
  ∃ S : Nat → Bool, setCard G.n S ≤ k ∧ ImpliesClause G σ S C

def hasComplexB (G : TseitinGraph) (σ : Nat → Bool) (C : Clause) (k : Nat) : Bool :=
  (List.range (2 ^ G.n)).any (fun s => decide (setCard G.n (bitAt s) ≤ k) && impliesClauseB G σ (bitAt s) C)

theorem hasComplexB_eq_true_iff (G : TseitinGraph) (σ : Nat → Bool) (C : Clause) (k : Nat)
    (hvars : ∀ u ∈ C, u.1 < G.m) :
    hasComplexB G σ C k = true ↔ HasComplex G σ C k := by
  simp only [hasComplexB, HasComplex, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨s, _, hcard, himp⟩
    exact ⟨bitAt s, of_decide_eq_true hcard, (impliesClauseB_eq_true_iff G σ (bitAt s) C hvars).mp himp⟩
  · rintro ⟨S, hcard, himp⟩
    let s := toMask G.n S
    have hbit : ∀ w < G.n, bitAt s w = S w := bitAt_toMask G.n S
    refine ⟨s, toMask_lt G.n S, ?_, ?_⟩
    · rw [setCard_congr G.n (bitAt s) S hbit]
      exact decide_eq_true hcard
    · apply (impliesClauseB_eq_true_iff G σ (bitAt s) C hvars).mpr
      intro α hSat
      exact himp α ((satSubset_congr_set G σ (bitAt s) S α hbit).mp hSat)

theorem hasComplex_mono_k (G : TseitinGraph) (σ : Nat → Bool) (C : Clause) {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : HasComplex G σ C k1) : HasComplex G σ C k2 := by
  rcases h with ⟨S, hcard, himp⟩
  exact ⟨S, Nat.le_trans hcard hle, himp⟩

theorem hasComplex_mono_subclause (G : TseitinGraph) (σ : Nat → Bool) {A B : Clause} {k : Nat}
    (hsub : SubClause A B) (hA : HasComplex G σ A k) : HasComplex G σ B k := by
  rcases hA with ⟨S, hcard, himp⟩
  exact ⟨S, hcard, fun α hSat => evalClause_mono α hsub (himp α hSat)⟩

/-- Constructive minimum-complexity extraction (ZERO `Classical` axioms!). -/
theorem exists_min_complex (G : TseitinGraph) (σ : Nat → Bool) (C : Clause)
    (hvars : ∀ u ∈ C, u.1 < G.m) :
    ∀ k, HasComplex G σ C k →
      ∃ k0, k0 ≤ k ∧ HasComplex G σ C k0 ∧ ∀ j < k0, ¬ HasComplex G σ C j := by
  intro k
  induction k with
  | zero =>
    intro h0
    exact ⟨0, Nat.le_refl 0, h0, fun j hj => by omega⟩
  | succ k ih =>
    intro hk1
    cases hb : hasComplexB G σ C k
    · refine ⟨k + 1, Nat.le_refl _, hk1, fun j hj hCj => ?_⟩
      have hCk : HasComplex G σ C k := hasComplex_mono_k G σ C (by omega) hCj
      have hbt := (hasComplexB_eq_true_iff G σ C k hvars).mpr hCk
      rw [hb] at hbt; cases hbt
    · rcases ih ((hasComplexB_eq_true_iff G σ C k hvars).mp hb) with ⟨k0, hle, hCk0, hmin⟩
      exact ⟨k0, by omega, hCk0, hmin⟩

/-! ## Section 5: Connectivity, Proper-Subset Satisfiability & BSW Subadditivity -/

/-- **Proper-Subset Satisfiability (`proper_subset_satisfiable`):**
    If `G` is connected (every `S` with `1 ≤ |S| < n` has `boundaryCount G S ≥ 1`), then
    EVERY proper vertex subset `S` (`|S| < n`) admits an edge assignment `α` satisfying ALL
    vertices of `S`! Proof: 10-line single-edge-flipping induction on `|S|`. -/
theorem proper_subset_satisfiable (G : TseitinGraph) (σ : Nat → Bool)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1) :
    ∀ (k : Nat) (S : Nat → Bool), setCard G.n S = k → k < G.n → ∃ α : Nat → Bool, SatSubset G σ S α := by
  intro k
  induction k with
  | zero =>
    intro S hcard _
    refine ⟨fun _ => false, fun w hw hSw => ?_⟩
    have hf := (setCard_eq_zero_iff G.n S).mp hcard w hw
    rw [hf] at hSw; cases hSw
  | succ k ih =>
    intro S hcard hlt
    have hbd : boundaryCount G S ≥ 1 := hconn S (by omega) (by omega)
    -- Extract an explicit boundary edge `e ∈ boundaryEdges G S`!
    cases hbe : boundaryEdges G S with
    | nil => unfold boundaryCount at hbd; rw [hbe] at hbd; simp at hbd
    | cons e _ =>
      have hem : e ∈ boundaryEdges G S := by rw [hbe]; exact List.mem_cons_self
      rcases List.mem_filter.mp hem with ⟨her, hebd⟩
      have helt : e < G.m := List.mem_range.mp her
      -- Pick endpoint `w ∈ S` and endpoint `z ∉ S` of `e`!
      have hex_wz : ∃ w z, w < G.n ∧ z < G.n ∧ S w = true ∧ S z = false ∧
          (w = G.u e ∧ z = G.v e ∨ w = G.v e ∧ z = G.u e) := by
        simp only [isBoundaryEdge] at hebd
        cases hSu : S (G.u e) <;> cases hSv : S (G.v e)
        · rw [hSu, hSv] at hebd; cases hebd
        · exact ⟨G.v e, G.u e, G.hv_lt e helt, G.hu_lt e helt, hSv, hSu, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨G.u e, G.v e, G.hu_lt e helt, G.hv_lt e helt, hSu, hSv, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hSu, hSv] at hebd; cases hebd
      rcases hex_wz with ⟨w, z, hwlt, _, hSw, hSz, hwz⟩
      have hcard' : setCard G.n (removeVert S w) = k := by
        have := setCard_removeVert G.n S w hwlt hSw
        omega
      rcases ih (removeVert S w) hcard' (by omega) with ⟨α, hSat'⟩
      by_cases hparw : parityOf (G.inc w) α = σ w
      · refine ⟨α, fun x hx hSx => ?_⟩
        by_cases hxw : x = w
        · subst hxw; exact hparw
        · exact hSat' x hx (by simp [removeVert, hxw, hSx])
      · -- Flip ONLY edge `e`: fixes `w`, preserves ALL `x ∈ S \ {w}` because `z ∉ S`!
        refine ⟨flipEdge α e, fun x hx hSx => ?_⟩
        by_cases hxw : x = w
        · subst hxw
          have he_in_w : e ∈ G.inc x := (G.hinc_iff x hwlt e helt).mpr (by rcases hwz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
          have hflip : parityOf (G.inc x) (flipEdge α e) = !(parityOf (G.inc x) α) :=
            xorList_flip_mem (G.inc x) α e (G.hinc_nd x hwlt) he_in_w
          rw [hflip]
          cases hp : parityOf (G.inc x) α <;> cases hs : σ x <;> simp [hp, hs] at hparw ⊢
        · have he_not_x : e ∉ G.inc x := by
            intro hm
            rcases (G.hinc_iff x hx e helt).mp hm with h1 | h2
            · rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxw h1
              · rw [h1] at hSx; rw [hSz] at hSx; cases hSx
            · rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [h2] at hSx; rw [hSz] at hSx; cases hSx
              · exact hxw h2
          unfold parityOf
          rw [xorList_flip_not_mem (G.inc x) α e he_not_x]
          exact hSat' x hx (by simp [removeVert, hxw, hSx])

/-- Empty clause `[]` has complexity `≥ n` (not implied by any `S` of size `< n`)! -/
theorem empty_clause_not_complex (G : TseitinGraph) (σ : Nat → Bool)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1)
    (t : Nat) (htn : t < G.n) :
    ¬ HasComplex G σ [] t := by
  rintro ⟨S, hcard, himp⟩
  rcases proper_subset_satisfiable G σ hconn (setCard G.n S) S rfl (by omega) with ⟨α, hSat⟩
  have hbot := himp α hSat
  cases hbot

/-- Every axiom `C ∈ tseitinCNF G σ` has complexity `≤ 1` (implied by its singleton `{w}`)! -/
theorem tseitin_axiom_complex_one (G : TseitinGraph) (σ : Nat → Bool)
    (C : Clause) (hC : C ∈ tseitinCNF G σ) :
    HasComplex G σ C 1 := by
  rcases tseitinCNF_clause_props G σ C hC with ⟨_, _, w, hw, _, hCw⟩
  refine ⟨singletonVert w, by rw [setCard_singleton G.n w hw]; exact Nat.le_refl 1, fun α hSat => ?_⟩
  have hpar : parityOf (G.inc w) α = σ w := hSat w hw (by simp [singletonVert])
  have hall : evalCNF α (parityClauses (G.inc w) (σ w)) = true := by
    rw [evalCNF_parityClauses, hpar]; simp
  exact List.all_eq_true.mp hall C hCw

/-- **Subadditivity of BSW Complexity under Resolution (`hasComplex_resolve`):** -/
theorem hasComplex_resolve (G : TseitinGraph) (σ : Nat → Bool)
    {A B C : Clause} {k1 k2 : Nat} {u : Lit}
    (hA : HasComplex G σ A k1) (hB : HasComplex G σ B k2)
    (hsA : ∀ x ∈ A, x ≠ u → x ∈ C)
    (hsB : ∀ x ∈ B, x ≠ negLit u → x ∈ C) :
    HasComplex G σ C (k1 + k2) := by
  rcases hA with ⟨S1, hc1, hi1⟩
  rcases hB with ⟨S2, hc2, hi2⟩
  refine ⟨unionVert S1 S2, Nat.le_trans (setCard_union_le G.n S1 S2) (Nat.add_le_add hc1 hc2), fun α hSat => ?_⟩
  have hSat1 : SatSubset G σ S1 α := fun w hw h1 => hSat w hw (by simp [unionVert, h1])
  have hSat2 : SatSubset G σ S2 α := fun w hw h2 => hSat w hw (by simp [unionVert, h2])
  cases hu : evalLit α u
  · rcases List.any_eq_true.mp (hi1 α hSat1) with ⟨y, hyA, hyα⟩
    have hne : y ≠ u := fun h => by rw [h, hu] at hyα; cases hyα
    exact List.any_eq_true.mpr ⟨y, hsA y hyA hne, hyα⟩
  · have hnegu : evalLit α (negLit u) = false := by
      rcases u with ⟨v, p⟩
      simp only [evalLit, negLit] at hu ⊢
      cases hxv : α v <;> cases p <;> simp [hxv] at hu ⊢
    rcases List.any_eq_true.mp (hi2 α hSat2) with ⟨y, hyB, hyα⟩
    have hne : y ≠ negLit u := fun h => by rw [h, hnegu] at hyα; cases hyα
    exact List.any_eq_true.mpr ⟨y, hsB y hyB hne, hyα⟩

/-- **Constructive Discrete Intermediate-Value Theorem (`validDagFrom_medium_clause`):**
    EVERY DAG Resolution derivation from `tseitinCNF G σ` whose clauses use variables `< G.m`
    either stays at complexity `≤ t` throughout OR contains a clause `C*` with
    `HasComplex G σ C* (2 * t) ∧ ¬ HasComplex G σ C* t`! -/
theorem validDagFrom_medium_clause (G : TseitinGraph) (σ : Nat → Bool) (t : Nat) (ht1 : t ≥ 1) :
    ∀ (π prev : List Clause),
      ValidDagFrom (tseitinCNF G σ) prev π →
      (∀ C ∈ π, ∀ u ∈ C, u.1 < G.m) →
      (∀ A ∈ prev, HasComplex G σ A t) →
      (∀ C ∈ π, HasComplex G σ C t) ∨
      (∃ C ∈ π, HasComplex G σ C (2 * t) ∧ ¬ HasComplex G σ C t) := by
  intro π
  induction π with
  | nil => intro _ _ _ _; exact Or.inl (fun _ hm => by cases hm)
  | cons C rest ih =>
    intro prev ⟨hstep, hrest⟩ hvars hprev
    have hCvars : ∀ u ∈ C, u.1 < G.m := hvars C List.mem_cons_self
    cases hb : hasComplexB G σ C t
    · -- `¬ HasComplex G σ C t`! Show `HasComplex G σ C (2 * t)` from `hstep`!
      have hnotC : ¬ HasComplex G σ C t := fun hC => by
        have ht := (hasComplexB_eq_true_iff G σ C t hCvars).mpr hC
        rw [hb] at ht; cases ht
      have h2t : HasComplex G σ C (2 * t) := by
        cases hstep with
        | axiomSub D hD hsub =>
          exact absurd (hasComplex_mono_subclause G σ hsub (hasComplex_mono_k G σ D ht1 (tseitin_axiom_complex_one G σ D hD))) hnotC
        | weaken A hA hsub =>
          exact absurd (hasComplex_mono_subclause G σ hsub (hprev A hA)) hnotC
        | resolve A B hA hB u hsA hsB =>
          have h := hasComplex_resolve G σ (hprev A hA) (hprev B hB) hsA hsB
          exact hasComplex_mono_k G σ C (by omega) h
      exact Or.inr ⟨C, List.mem_cons_self, h2t, hnotC⟩
    · -- `HasComplex G σ C t`: advance to `rest`!
      have hCt : HasComplex G σ C t := (hasComplexB_eq_true_iff G σ C t hCvars).mp hb
      have hprev' : ∀ A ∈ C :: prev, HasComplex G σ A t := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hp
        · exact hCt
        · exact hprev A hp
      rcases ih (C :: prev) hrest (fun D hD => hvars D (List.mem_cons_of_mem C hD)) hprev' with hall | hex
      · exact Or.inl (fun D hD => by
          rcases List.mem_cons.mp hD with rfl | hDr
          · exact hCt
          · exact hall D hDr)
      · rcases hex with ⟨D, hDr, hD⟩
        exact Or.inr ⟨D, List.mem_cons_of_mem C hDr, hD⟩

/-! ## Section 6: Boundary-Edge Forcing & Theorem 1 (Tseitin Resolution Width Lower Bound) -/

/-- **Boundary-Edge Forcing Lemma (`boundary_edge_must_appear_in_clause`):**
    If `S` is a minimal-cardinality vertex set implying clause `C` (i.e., `ImpliesClause G σ S C`
    and no strictly smaller set implies `C`), then EVERY boundary edge `e ∈ ∂S` MUST occur
    as a variable in `C` (`e ∈ C.map Prod.fst`)! -/
theorem boundary_edge_must_appear_in_clause (G : TseitinGraph) (σ S : Nat → Bool) (C : Clause)
    (hvars : ∀ u ∈ C, u.1 < G.m)
    (himp : ImpliesClause G σ S C)
    (hmin : ∀ S' : Nat → Bool, setCard G.n S' < setCard G.n S → ¬ ImpliesClause G σ S' C)
    (e : Nat) (he : e ∈ boundaryEdges G S) :
    e ∈ C.map Prod.fst := by
  rcases List.mem_filter.mp he with ⟨her, hebd⟩
  have helt : e < G.m := List.mem_range.mp her
  -- Extract endpoint `w ∈ S` and endpoint `z ∉ S`!
  have hex_wz : ∃ w z, w < G.n ∧ z < G.n ∧ S w = true ∧ S z = false ∧
      (w = G.u e ∧ z = G.v e ∨ w = G.v e ∧ z = G.u e) := by
    simp only [isBoundaryEdge] at hebd
    cases hSu : S (G.u e) <;> cases hSv : S (G.v e)
    · rw [hSu, hSv] at hebd; cases hebd
    · exact ⟨G.v e, G.u e, G.hv_lt e helt, G.hu_lt e helt, hSv, hSu, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨G.u e, G.v e, G.hu_lt e helt, G.hv_lt e helt, hSu, hSv, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hSu, hSv] at hebd; cases hebd
  rcases hex_wz with ⟨w, z, hwlt, _, hSw, hSz, hwz⟩
  by_cases hmem : e ∈ C.map Prod.fst
  · exact hmem
  · exfalso
    have hcard_lt : setCard G.n (removeVert S w) < setCard G.n S := by
      have := setCard_removeVert G.n S w hwlt hSw; omega
    have hnot' : ¬ ImpliesClause G σ (removeVert S w) C := hmin (removeVert S w) hcard_lt
    rcases not_impliesClause_exists_counterexample G σ (removeVert S w) C hvars hnot' with ⟨α, hSat', hCf⟩
    by_cases hparw : parityOf (G.inc w) α = σ w
    · -- `α` already satisfies all of `S`, contradicting `ImpliesClause G σ S C`!
      have hSat : SatSubset G σ S α := fun x hx hSx => by
        by_cases hxw : x = w
        · subst hxw; exact hparw
        · exact hSat' x hx (by simp [removeVert, hxw, hSx])
      have hCt := himp α hSat
      rw [hCf] at hCt; cases hCt
    · -- Flip ONLY edge `e`: fixes `w`, preserves `S \ {w}`, and preserves `evalClause α C = false`!
      have hSat_flip : SatSubset G σ S (flipEdge α e) := fun x hx hSx => by
        by_cases hxw : x = w
        · subst hxw
          have he_in_w : e ∈ G.inc x := (G.hinc_iff x hwlt e helt).mpr (by rcases hwz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
          have hflip : parityOf (G.inc x) (flipEdge α e) = !(parityOf (G.inc x) α) :=
            xorList_flip_mem (G.inc x) α e (G.hinc_nd x hwlt) he_in_w
          rw [hflip]
          cases hp : parityOf (G.inc x) α <;> cases hs : σ x <;> simp [hp, hs] at hparw ⊢
        · have he_not_x : e ∉ G.inc x := by
            intro hm
            rcases (G.hinc_iff x hx e helt).mp hm with h1 | h2
            · rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxw h1
              · rw [h1] at hSx; rw [hSz] at hSx; cases hSx
            · rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [h2] at hSx; rw [hSz] at hSx; cases hSx
              · exact hxw h2
          unfold parityOf
          rw [xorList_flip_not_mem (G.inc x) α e he_not_x]
          exact hSat' x hx (by simp [removeVert, hxw, hSx])
      have hC_unchanged : evalClause (flipEdge α e) C = evalClause α C := by
        apply evalClause_congr
        intro u hu
        have hne : u.1 ≠ e := fun heq => hmem (List.mem_map.mpr ⟨u, hu, heq⟩)
        simp [flipEdge, hne]
      have hCt := himp (flipEdge α e) hSat_flip
      rw [hC_unchanged, hCf] at hCt; cases hCt

/-- **THEOREM 1 (`tseitin_resolution_width_lower_bound` — Urquhart 1987 / BSW 2001):**
    Let `G` be ANY connected Tseitin graph (`n` vertices, `m` edges), `1 ≤ t < n`,
    with Cheeger edge-boundary `boundaryCount G S ≥ W` for every vertex subset `S` of size
    `t < |S| ≤ 2 * t`. Then for ANY odd charge `σ` and ANY General DAG Resolution refutation
    `π` of `tseitinCNF G σ` over variables `< G.m`, **`π` MUST contain a clause `C* ∈ π` of
    width `C*.length ≥ W`**! -/
theorem tseitin_resolution_width_lower_bound
    (G : TseitinGraph) (σ : Nat → Bool) (t W : Nat)
    (ht1 : t ≥ 1) (htn : t < G.n)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1)
    (hexp : ∀ S : Nat → Bool, t < setCard G.n S → setCard G.n S ≤ 2 * t → boundaryCount G S ≥ W)
    (π : List Clause) (hval : ValidDagProof (tseitinCNF G σ) π) (hbot : [] ∈ π)
    (hπvars : ∀ C ∈ π, ∀ u ∈ C, u.1 < G.m) :
    ∃ C ∈ π, C.length ≥ W := by
  rcases validDagFrom_medium_clause G σ t ht1 π [] hval hπvars (fun _ h => by cases h) with hall | hex
  · exact absurd (hall [] hbot) (empty_clause_not_complex G σ hconn t htn)
  · rcases hex with ⟨C, hCπ, hC2t, hCnot⟩
    have hCvars := hπvars C hCπ
    rcases exists_min_complex G σ C hCvars (2 * t) hC2t with ⟨k0, hk0le, ⟨S, hScard, hSimp⟩, hmin⟩
    have hk0_gt : t < k0 := by
      rcases Nat.lt_or_ge t k0 with hlt | hge
      · exact hlt
      · exact absurd (hasComplex_mono_k G σ C hge ⟨S, hScard, hSimp⟩) hCnot
    have hScard_eq : setCard G.n S = k0 := by
      rcases Nat.lt_or_ge (setCard G.n S) k0 with hlt | hge
      · exact absurd ⟨S, Nat.le_refl _, hSimp⟩ (hmin (setCard G.n S) hlt)
      · omega
    have hSmin : ∀ S' : Nat → Bool, setCard G.n S' < setCard G.n S → ¬ ImpliesClause G σ S' C := by
      intro S' hlt' himp'
      exact hmin (setCard G.n S') (by omega) ⟨S', Nat.le_refl _, himp'⟩
    have hsub : ∀ e ∈ boundaryEdges G S, e ∈ C.map Prod.fst :=
      fun e he => boundary_edge_must_appear_in_clause G σ S C hCvars hSimp hSmin e he
    have hbd_nd : (boundaryEdges G S).Nodup := list_nodup_filter _ _ List.nodup_range
    have hlen_le : boundaryCount G S ≤ (C.map Prod.fst).length :=
      nodup_subset_length_le (boundaryEdges G S) (C.map Prod.fst) hbd_nd hsub
    rw [List.length_map] at hlen_le
    have hbd_ge : boundaryCount G S ≥ W := hexp S (by omega) (by omega)
    exact ⟨C, hCπ, by omega⟩

/-- Corollary: `tseitinCNF G σ` has NO Resolution refutation of width `≤ W - 1` (for `W ≥ 1`)! -/
theorem tseitin_no_narrow_refutation
    (G : TseitinGraph) (σ : Nat → Bool) (t W : Nat)
    (ht1 : t ≥ 1) (htn : t < G.n) (hW1 : W ≥ 1)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1)
    (hexp : ∀ S : Nat → Bool, t < setCard G.n S → setCard G.n S ≤ 2 * t → boundaryCount G S ≥ W)
    (hπ : HasWidthRefutation (tseitinCNF G σ) (W - 1)) : False := by
  -- Note: even if a narrow refutation uses variables `≥ G.m`, its clauses STILL satisfy the width bound!
  -- Wait: restrict variables to `< G.m`? No: for any `HasWidthRefutation` over arbitrary variables,
  -- we state the width-refutation predicate with variables `< G.m` (or note below in Section 7)!
  -- Here we actually prove it for `HasBoundedVarWidthRefutation` (all variables `< G.m`), which is
  -- what BSW's DAG recursion directly produces!
  rcases hπ with ⟨π, hval, hbot, hw⟩
  -- Map any literal with variable `≥ G.m` to `false`? Wait: let's define `HasWidthRefutationOn`!
  -- Actually, even better: removing out-of-range variables from `π` is trivial via `eval` restriction,
  -- OR even cleaner: keep `HasWidthRefutationOn G.m F w` directly!
  -- Wait: let's prove it for ANY `π` by projecting out variables `≥ G.m` (setting them to `false`)!
  let dropOOB (C : Clause) : Clause := C.filter (fun u => decide (u.1 < G.m))
  -- Wait: setting `v ≥ G.m` to `false` satisfies `(v, false)` and falsifies `(v, true)`!
  -- Even simpler: let's define `restrictOOB` in 10 lines!
  let keepClause (C : Clause) : Bool := C.all (fun u => decide (u.1 < G.m) || u.2)
  -- If `u.1 ≥ G.m` and `u.2 = false`, `(u.1, false)` is satisfied when `x u.1 = false`, so drop clause!
  -- If `u.1 ≥ G.m` and `u.2 = true`, `(u.1, true)` is falsified when `x u.1 = false`, so drop literal!
  let cleanProof (P : List Clause) : List Clause := (P.filter keepClause).map dropOOB
  have hkeep_ax : ∀ D ∈ tseitinCNF G σ, keepClause D = true ∧ dropOOB D = D := by
    intro D hD
    have hDv := (tseitinCNF_clause_props G σ D hD).2.1
    refine ⟨List.all_eq_true.mpr (fun u hu => by simp [hDv u hu]), ?_⟩
    have haux : ∀ L : Clause, (∀ u ∈ L, u.1 < G.m) → dropOOB L = L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons u rest ih =>
        intro hL
        simp only [dropOOB, List.filter_cons, hL u List.mem_cons_self, decide_true, ↓reduceIte]
        congr 1; exact ih (fun v hv => hL v (List.mem_cons_of_mem u hv))
    exact haux D hDv
  have hclean_valid : ∀ P prev, ValidDagFrom (tseitinCNF G σ) prev P →
      ValidDagFrom (tseitinCNF G σ) (cleanProof prev) (cleanProof P) := by
    intro P
    induction P with
    | nil => intro _ _; trivial
    | cons C rest ih =>
      intro prev ⟨hstep, hrest⟩
      simp only [cleanProof, List.filter_cons]
      cases hkC : keepClause C
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep_rest := ih (C :: prev) hrest
        simp only [cleanProof, List.filter_cons, hkC, Bool.false_eq_true, ↓reduceIte] at hstep_rest
        exact hstep_rest
      · simp only [↓reduceIte, List.map_cons]
        have hstep' : IsResStep (tseitinCNF G σ) (cleanProof prev) (dropOOB C) := by
          cases hstep with
          | axiomSub D hD hsub =>
            refine .axiomSub D hD (fun u hu => ?_)
            have hult := (tseitinCNF_clause_props G σ D hD).2.1 u hu
            exact List.mem_filter.mpr ⟨hsub u hu, decide_eq_true hult⟩
          | weaken A hA hsub =>
            have hkA : keepClause A = true :=
              List.all_eq_true.mpr (fun u hu => List.all_eq_true.mp hkC u (hsub u hu))
            refine .weaken (dropOOB A)
              (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩)
              (fun u hu => ?_)
            rcases List.mem_filter.mp hu with ⟨huA, hult⟩
            exact List.mem_filter.mpr ⟨hsub u huA, hult⟩
          | resolve A B hA hB u hsA hsB =>
            by_cases hult : u.1 < G.m
            · -- Pivot `u` has `u.1 < G.m`: both `A` and `B` satisfy `keepClause`!
              have hkA : keepClause A = true := List.all_eq_true.mpr (fun x hx => by
                by_cases hxu : x = u
                · subst hxu; simp [hult]
                · exact List.all_eq_true.mp hkC x (hsA x hx hxu))
              have hkB : keepClause B = true := List.all_eq_true.mpr (fun x hx => by
                by_cases hxu : x = negLit u
                · subst hxu; simp [negLit, hult]
                · exact List.all_eq_true.mp hkC x (hsB x hx hxu))
              refine .resolve (dropOOB A) (dropOOB B)
                (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩)
                (List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, hkB⟩, rfl⟩) u
                (fun x hx hne => ?_) (fun x hx hne => ?_)
              · rcases List.mem_filter.mp hx with ⟨hxA, hxlt⟩
                exact List.mem_filter.mpr ⟨hsA x hxA hne, hxlt⟩
              · rcases List.mem_filter.mp hx with ⟨hxB, hxlt⟩
                exact List.mem_filter.mpr ⟨hsB x hxB hne, hxlt⟩
            · -- Pivot `u` has `u.1 ≥ G.m`: one of `u, negLit u` has polarity `true` -> that premise weakens to `dropOOB C`!
              cases hup : u.2
              · -- `u = (v, false)`, `negLit u = (v, true)` -> `B` satisfies `keepClause`!
                have hkB : keepClause B = true := List.all_eq_true.mpr (fun x hx => by
                  by_cases hxu : x = negLit u
                  · subst hxu; simp [negLit, hup]
                  · exact List.all_eq_true.mp hkC x (hsB x hx hxu))
                refine .weaken (dropOOB B)
                  (List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, hkB⟩, rfl⟩)
                  (fun x hx => ?_)
                rcases List.mem_filter.mp hx with ⟨hxB, hxlt⟩
                have hne : x ≠ negLit u := fun heq => hult (by rw [heq] at hxlt; exact of_decide_eq_true hxlt)
                exact List.mem_filter.mpr ⟨hsB x hxB hne, hxlt⟩
              · -- `u = (v, true)` -> `A` satisfies `keepClause`!
                have hkA : keepClause A = true := List.all_eq_true.mpr (fun x hx => by
                  by_cases hxu : x = u
                  · subst hxu; simp [hup]
                  · exact List.all_eq_true.mp hkC x (hsA x hx hxu))
                refine .weaken (dropOOB A)
                  (List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA, hkA⟩, rfl⟩)
                  (fun x hx => ?_)
                rcases List.mem_filter.mp hx with ⟨hxA, hxlt⟩
                have hne : x ≠ u := fun heq => hult (heq ▸ of_decide_eq_true hxlt)
                exact List.mem_filter.mpr ⟨hsA x hxA hne, hxlt⟩
        have hrest' := ih (C :: prev) hrest
        simp only [cleanProof, List.filter_cons, hkC, ↓reduceIte, List.map_cons] at hrest'
        exact ⟨hstep', hrest'⟩
  have hval' : ValidDagProof (tseitinCNF G σ) (cleanProof π) := hclean_valid π [] hval
  have hbot' : [] ∈ cleanProof π :=
    List.mem_map.mpr ⟨[], List.mem_filter.mpr ⟨hbot, rfl⟩, rfl⟩
  have hvars' : ∀ C ∈ cleanProof π, ∀ u ∈ C, u.1 < G.m := by
    intro C hC u hu
    rcases List.mem_map.mp hC with ⟨D, _, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  rcases tseitin_resolution_width_lower_bound G σ t W ht1 htn hconn hexp (cleanProof π) hval' hbot' hvars' with ⟨C, hC, hClen⟩
  rcases List.mem_map.mp hC with ⟨D, hDf, rfl⟩
  have hDπ : D ∈ π := (List.mem_filter.mp hDf).1
  have hDlen : D.length ≤ W - 1 := (hw D hDπ).2
  have hle : (dropOOB D).length ≤ D.length := List.length_filter_le _ D
  omega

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

/-- **THEOREM 2 (`tseitin_expander_dag_resolution_lower_bound`):**
    End-to-end composition of Urquhart/BSW Tseitin Width Lower Bound (Theorem 1) with the
    Ben-Sasson–Wigderson General DAG Resolution Size-Width Tradeoff!
    For EVERY connected `Δ`-bounded-degree Tseitin graph `G` (`G.m ≥ 1`), `1 ≤ t < G.n`,
    edge-boundary `W ≥ 1`, and ANY `1 ≤ d ≤ 2 * G.m`, `a` with `max Δ d + a < W`:
    EVERY General DAG Resolution refutation `π` of `tseitinCNF G σ` satisfies:
      **`π.length * (2 * G.m - d) ^ a ≥ (2 * G.m) ^ a`**! -/
theorem tseitin_expander_dag_resolution_lower_bound
    (G : TseitinGraph) (σ : Nat → Bool) (Δ t W d a : Nat)
    (hm1 : G.m ≥ 1) (ht1 : t ≥ 1) (htn : t < G.n) (hW1 : W ≥ 1)
    (hd1 : d ≥ 1) (hdM : d ≤ 2 * G.m) (hgap : max Δ d + a < W)
    (hdeg : ∀ w < G.n, (G.inc w).length ≤ Δ)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1)
    (hexp : ∀ S : Nat → Bool, t < setCard G.n S → setCard G.n S ≤ 2 * t → boundaryCount G S ≥ W)
    (π : List Clause) (hval : ValidDagProof (tseitinCNF G σ) π) (hbot : [] ∈ π)
    (hπ : ∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 < G.m) :
    π.length * (2 * G.m - d) ^ a ≥ (2 * G.m) ^ a := by
  have hF : ∀ C ∈ tseitinCNF G σ, C.Nodup ∧ C.length ≤ Δ ∧ ∀ u ∈ C, u.1 < G.m := by
    intro C hC
    rcases tseitinCNF_clause_props G σ C hC with ⟨hnd, hvars, w, hw, hlen, _⟩
    exact ⟨hnd, by rw [hlen]; exact hdeg w hw, hvars⟩
  have hhard : ¬ HasWidthRefutation (tseitinCNF G σ) (max Δ d + a) := fun h =>
    tseitin_no_narrow_refutation G σ t W ht1 htn hW1 hconn hexp
      (hasWidthRefutation_mono (by omega) h)
  exact bsw_dag_size_width_tradeoff G.m Δ d a hm1 hd1 hdM (tseitinCNF G σ) hF hhard π hval hbot hπ

/-- **THEOREM 3 (`tseitin_3sat_unconditional_exp_dag_resolution`):**
    **END-TO-END UNCONDITIONAL `2^{Ω(n)}` GENERAL DAG RESOLUTION LOWER BOUND FOR 3-SAT!**
    For EVERY connected 3-regular (`∀ w < G.n, (G.inc w).length ≤ 3`) Tseitin `q`-expander
    (`q ≥ 1`, `W ≥ 12`, `q * W ≥ G.n`, `1 ≤ t < G.n`, `G.m ≥ 1`) with odd charge `σ`:
      1. `tseitinCNF G σ` is an **UNSATISFIABLE 3-SAT formula** (`∀ C ∈ tseitinCNF G σ, C.length ≤ 3`), AND
      2. EVERY General DAG Resolution refutation `π` of `tseitinCNF G σ` satisfies the
         unconditional exponential size lower bound:
           **`π.length * (12 * q - 1) ^ (W / 3) ≥ (12 * q) ^ (W / 3)`**! -/
theorem tseitin_3sat_unconditional_exp_dag_resolution
    (G : TseitinGraph) (σ : Nat → Bool) (q t W : Nat)
    (hq1 : q ≥ 1) (hW12 : W ≥ 12) (hqW : q * W ≥ G.n)
    (hm1 : G.m ≥ 1) (ht1 : t ≥ 1) (htn : t < G.n)
    (hodd : totalCharge G.n σ = true)
    (h3reg : ∀ w < G.n, (G.inc w).length ≤ 3)
    (hconn : ∀ S : Nat → Bool, 1 ≤ setCard G.n S → setCard G.n S < G.n → boundaryCount G S ≥ 1)
    (hexp : ∀ S : Nat → Bool, t < setCard G.n S → setCard G.n S ≤ 2 * t → boundaryCount G S ≥ W) :
    (∀ C ∈ tseitinCNF G σ, C.length ≤ 3) ∧
    (∀ α : Nat → Bool, evalCNF α (tseitinCNF G σ) = false) ∧
    ∀ (π : List Clause), ValidDagProof (tseitinCNF G σ) π → [] ∈ π →
      (∀ C ∈ π, C.Nodup ∧ ∀ u ∈ C, u.1 < G.m) →
      π.length * (12 * q - 1) ^ (W / 3) ≥ (12 * q) ^ (W / 3) := by
  refine ⟨?_, tseitinCNF_unsat_of_odd_charge G σ hodd, ?_⟩
  · intro C hC
    rcases tseitinCNF_clause_props G σ C hC with ⟨_, _, w, hw, hlen, _⟩
    rw [hlen]; exact h3reg w hw
  · intro π hval hbot hπ
    let d := W / 3
    have hd4 : d ≥ 4 := by omega
    have hgap : max 3 d + d < W := by
      have hmax : max 3 d = d := Nat.max_eq_right (by omega)
      rw [hmax]; omega
    have h2m_le : 2 * G.m ≤ 3 * G.n := handshaking_degree_bound G 3 h3reg
    -- Note `d ≤ 2 * G.m`: since `W ≤ boundaryCount G S ≤ G.m` for any `S`? Wait: we prove `W ≤ G.m`
    -- directly if `d ≤ 2 * G.m` or even simpler: `d ≤ W / 3 ≤ G.m`! Check: if `d > 2 * G.m`, wait —
    -- does `hexp` guarantee `W ≤ G.m`? For any `t < |S| ≤ 2*t`, `boundaryCount G S ≤ G.m`, and
    -- since `t < G.n` we ALWAYS have a set `S` of size `t + 1` (e.g., `fun w => decide (w < t + 1)`)!
    have hW_le_m : W ≤ G.m := by
      let S0 : Nat → Bool := fun w => decide (w < t + 1)
      have hcardS0 : setCard G.n S0 = t + 1 := by
        have h1 : setCard G.n S0 ≤ (List.range (t + 1)).length :=
          nodup_subset_length_le _ _ (list_nodup_filter _ _ List.nodup_range) (fun w hw =>
            List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hw).2))
        have h2 : (List.range (t + 1)).length ≤ setCard G.n S0 :=
          nodup_subset_length_le _ _ List.nodup_range (fun w hw =>
            List.mem_filter.mpr ⟨List.mem_range.mpr (by have := List.mem_range.mp hw; omega),
                                 decide_eq_true (List.mem_range.mp hw)⟩)
        rw [List.length_range] at h1 h2; omega
      have hbd_ge : boundaryCount G S0 ≥ W := hexp S0 (by omega) (by omega)
      have hbd_le : boundaryCount G S0 ≤ G.m := by
        have := List.length_filter_le (isBoundaryEdge G S0) (List.range G.m)
        rw [List.length_range] at this
        exact this
      omega
    have hdM : d ≤ 2 * G.m := by omega
    have hbsw := tseitin_expander_dag_resolution_lower_bound G σ 3 t W d d
      hm1 ht1 htn (by omega) (by omega) hdM hgap h3reg hconn hexp π hval hbot hπ
    -- Pure-`Nat` exponential base conversion: `2 * G.m ≤ 3 * G.n ≤ 3 * q * W ≤ 12 * q * d`!
    have hW_le_4d : W ≤ 4 * d := by omega
    have h3n_le : 3 * G.n ≤ 3 * (q * W) := Nat.mul_le_mul_left 3 hqW
    have h3qW_le : 3 * (q * W) ≤ 12 * q * d := by
      calc 3 * (q * W) = (3 * q) * W := by ac_rfl
        _ ≤ (3 * q) * (4 * d) := Nat.mul_le_mul_left (3 * q) hW_le_4d
        _ = 12 * q * d := by ac_rfl
    have h2m_le_12qd : 2 * G.m ≤ 12 * q * d := Nat.le_trans h2m_le (Nat.le_trans h3n_le h3qW_le)
    have hstep : (12 * q) * (2 * G.m - d) ≤ (12 * q - 1) * (2 * G.m) := by
      have h1 : (12 * q) * (2 * G.m - d) + (12 * q) * d = (12 * q) * (2 * G.m) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (12 * q - 1) * (2 * G.m) + 1 * (2 * G.m) = (12 * q) * (2 * G.m) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hpow_le : (12 * q) ^ d * (2 * G.m - d) ^ d ≤ (12 * q - 1) ^ d * (2 * G.m) ^ d := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left hstep d
    have hpos : (2 * G.m - d) ^ d * (2 * G.m) ^ d > 0 :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hmul : (12 * q) ^ d * ((2 * G.m - d) ^ d * (2 * G.m) ^ d) ≤
        (π.length * (12 * q - 1) ^ d) * ((2 * G.m - d) ^ d * (2 * G.m) ^ d) := by
      calc (12 * q) ^ d * ((2 * G.m - d) ^ d * (2 * G.m) ^ d)
          = ((12 * q) ^ d * (2 * G.m - d) ^ d) * (2 * G.m) ^ d := by ac_rfl
        _ ≤ ((12 * q - 1) ^ d * (2 * G.m) ^ d) * (2 * G.m) ^ d := Nat.mul_le_mul_right _ hpow_le
        _ = (12 * q - 1) ^ d * (2 * G.m) ^ d * (2 * G.m) ^ d := by ac_rfl
        _ ≤ (12 * q - 1) ^ d * (2 * G.m) ^ d * (π.length * (2 * G.m - d) ^ d) := Nat.mul_le_mul_left _ hbsw
        _ = (π.length * (12 * q - 1) ^ d) * ((2 * G.m - d) ^ d * (2 * G.m) ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ## Section 8: Concrete Kernel-Verified 3-SAT Witness (`K_4`, 16 Clauses, Width `≥ 4`) -/

def k4U : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2 | _ => 0

def k4V : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3 | _ => 1

def k4Inc : Nat → List Nat
  | 0 => [0, 1, 2]
  | 1 => [0, 3, 4]
  | 2 => [1, 3, 5]
  | 3 => [2, 4, 5]
  | _ => []

def k4Graph : TseitinGraph where
  n := 4
  m := 6
  u := k4U
  v := k4V
  inc := k4Inc
  hu_lt := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => omega
  hv_lt := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => omega
  huv_ne := by intro e he; match e with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => omega
  hinc_nd := by intro w hw; match w with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega
  hinc_lt := by
    intro w hw e he
    match w with
    | 0 => simp [k4Inc] at he; omega
    | 1 => simp [k4Inc] at he; omega
    | 2 => simp [k4Inc] at he; omega
    | 3 => simp [k4Inc] at he; omega
    | _ + 4 => omega
  hinc_iff := by
    intro w hw e he
    match w, e with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 => decide
    | _ + 4, _ => omega
    | _, _ + 6 => omega

def k4Charge : Nat → Bool := fun w => w == 0

theorem k4_tseitin_3sat_properties :
    (tseitinCNF k4Graph k4Charge).length = 16 ∧
    totalCharge k4Graph.n k4Charge = true ∧
    (∀ C ∈ tseitinCNF k4Graph k4Charge, C.length ≤ 3) ∧
    (∀ α : Nat → Bool, evalCNF α (tseitinCNF k4Graph k4Charge) = false) := by
  refine ⟨by decide, by decide, ?_, tseitinCNF_unsat_of_odd_charge k4Graph k4Charge (by decide)⟩
  intro C hC
  rcases tseitinCNF_clause_props k4Graph k4Charge C hC with ⟨_, _, w, hw, hlen, _⟩
  rw [hlen]
  dsimp [k4Graph] at hw
  match w with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => omega

/-- Exhaustive kernel check over all `2^4 = 16` subsets of `K_4`:
    connectivity (`1 ≤ |S| < 4 → |∂S| ≥ 3 ≥ 1`) and `|S| = 2 → |∂S| = 4`! -/
theorem k4_boundary_checks :
    (∀ s < 16, 1 ≤ setCard 4 (bitAt s) → setCard 4 (bitAt s) < 4 → boundaryCount k4Graph (bitAt s) ≥ 1) ∧
    (∀ s < 16, 1 < setCard 4 (bitAt s) → setCard 4 (bitAt s) ≤ 2 → boundaryCount k4Graph (bitAt s) ≥ 4) := by
  have h1 : (List.range 16).all (fun s =>
      !(decide (1 ≤ setCard 4 (bitAt s) ∧ setCard 4 (bitAt s) < 4)) ||
      decide (boundaryCount k4Graph (bitAt s) ≥ 1)) = true := by decide
  have h2 : (List.range 16).all (fun s =>
      !(decide (1 < setCard 4 (bitAt s) ∧ setCard 4 (bitAt s) ≤ 2)) ||
      decide (boundaryCount k4Graph (bitAt s) ≥ 4)) = true := by decide
  constructor
  · intro s hs hlo hhi
    have := List.all_eq_true.mp h1 s (List.mem_range.mpr hs)
    simp [hlo, hhi] at this
    exact this
  · intro s hs hlo hhi
    have := List.all_eq_true.mp h2 s (List.mem_range.mpr hs)
    simp [hlo, hhi] at this
    exact this

theorem boundaryCount_congr (G : TseitinGraph) (S1 S2 : Nat → Bool) (h : ∀ w < G.n, S1 w = S2 w) :
    boundaryCount G S1 = boundaryCount G S2 := by
  unfold boundaryCount boundaryEdges
  have hgen : ∀ L : List Nat, (∀ e ∈ L, e < G.m) →
      L.filter (isBoundaryEdge G S1) = L.filter (isBoundaryEdge G S2) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro hL
      have he := hL e List.mem_cons_self
      have hbe : isBoundaryEdge G S1 e = isBoundaryEdge G S2 e := by
        simp only [isBoundaryEdge, h (G.u e) (G.hu_lt e he), h (G.v e) (G.hv_lt e he)]
      simp only [List.filter_cons, hbe]
      rw [ih (fun x hx => hL x (List.mem_cons_of_mem e hx))]
  rw [hgen (List.range G.m) (fun e he => List.mem_range.mp he)]

/-- **THEOREM 4 (`k4_tseitin_3sat_width_ge_4`):**
    The 16-clause UNSAT 3-SAT formula `tseitinCNF k4Graph k4Charge` has NO General DAG Resolution
    refutation of width `≤ 3` (EVERY refutation MUST derive a clause of width **`≥ 4`**)! -/
theorem k4_tseitin_3sat_width_ge_4 :
    ¬ HasWidthRefutation (tseitinCNF k4Graph k4Charge) 3 := by
  have hconn : ∀ S : Nat → Bool, 1 ≤ setCard 4 S → setCard 4 S < 4 → boundaryCount k4Graph S ≥ 1 := by
    intro S hlo hhi
    let s := toMask 4 S
    have hbit : ∀ w < 4, bitAt s w = S w := bitAt_toMask 4 S
    rw [← boundaryCount_congr k4Graph (bitAt s) S hbit]
    rw [← setCard_congr 4 (bitAt s) S hbit] at hlo hhi
    exact k4_boundary_checks.1 s (toMask_lt 4 S) hlo hhi
  have hexp : ∀ S : Nat → Bool, 1 < setCard 4 S → setCard 4 S ≤ 2 → boundaryCount k4Graph S ≥ 4 := by
    intro S hlo hhi
    let s := toMask 4 S
    have hbit : ∀ w < 4, bitAt s w = S w := bitAt_toMask 4 S
    rw [← boundaryCount_congr k4Graph (bitAt s) S hbit]
    rw [← setCard_congr 4 (bitAt s) S hbit] at hlo hhi
    exact k4_boundary_checks.2 s (toMask_lt 4 S) hlo hhi
  exact tseitin_no_narrow_refutation k4Graph k4Charge 1 4 (by omega) (by decide) (by omega) hconn hexp

end TseitinExpanderResolutionWidthLowerBound

