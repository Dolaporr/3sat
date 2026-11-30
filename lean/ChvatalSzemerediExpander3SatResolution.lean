/-
  ChvatalSzemerediExpander3SatResolution.lean

  Batch 103 (Moonshot #3 / 3-SAT Proof-Complexity Landmark — Wave 14):
  Our **THIRD Independent End-to-End Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound for 3-SAT** —
  **Chvátal–Szemerédi (JACM 1988) / Ben-Sasson–Wigderson (JACM 2001)** for **ARBITRARY Sparse Boundary-Expanding
  3-SAT Formulas** (the exact deterministic expansion theorem behind random `3-SAT` at constant clause density)!

  100% Constructive Pure Lean 4.19.0 Core (ZERO imports, ZERO Mathlib, ZERO Classical axioms,
  ZERO real numbers, ZERO logarithms, ZERO `sorry`, ZERO `admit`, ZERO warnings):

  Main Theorems:
    1. **Constructive Hypergraph Peeling Lemma (`peeling_satisfiable_of_boundary`):**
       For ANY CNF `F` and threshold `s`, if every nonempty clause subset `S ⊆ {0, ..., F.length - 1}`
       of size `1 ≤ |S| ≤ s` has at least ONE unique-occurrence boundary variable (`∃ v, IsBoundaryVar F S v`),
       then **EVERY subformula `S` of size `≤ s` is constructively satisfiable** (by strong induction on `|S|`,
       peeling off the unique clause containing `v` and setting `v` to satisfy it — NO Hall's Marriage Theorem needed!).
    2. **Decidable BSW Complexity & Boundary-Variable Forcing (`hasComplex_axiom`, `hasComplex_res`,
       `not_hasComplex_nil_of_peeling`, `validDagFrom_medium_clause`, `boundary_var_must_appear_in_clause`):**
       Using exact bitmask enumeration over `allBits n`, `ImpliesClause F S C` and `HasComplex F C k` are
       100% constructively decidable. Taking a MINIMUM-SIZE implying clause set `S*` (`s / 2 < |S*| ≤ s`)
       for a medium-complexity clause `C*` in ANY General DAG Resolution refutation, flipping any
       boundary variable `v ∈ ∂_F(S*)` proves `v` MUST appear in `C*` (`C*.length ≥ |∂_F(S*)| ≥ W`)!
    3. **Theorem 1 (`chvatal_szemeredi_bsw_width_lower_bound`):**
       Every General DAG Resolution refutation `π` of an UNSAT `3-CNF` `F` satisfying
       `BoundaryExpander3SAT F n s W` (`s ≥ 2`) contains a clause of width **`≥ W`**!
    4. **Self-Contained Pure-`Nat` BSW General DAG Resolution Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`):**
       Proved directly from raw Resolution DAG semantics via restriction, lifting, popular-literal
       pigeonhole (`exists_popular_lit`), and double induction (`bsw_dag_narrow_recursion`):
       if every refutation of `F` (`w0`-CNF on `n` vars) requires width `> max w0 d + a`, then
       **`π.length * (2 * n - d) ^ a ≥ (2 * n) ^ a`**!
    5. **Theorem 2 (`chvatal_szemeredi_bsw_3sat_exp_dag_resolution`):**
       For EVERY UNSAT `3-CNF` `F` on `n ≥ 1` variables satisfying `BoundaryExpander3SAT F n s W` with
       `s ≥ 2`, `W ≥ 12`, and linear boundary expansion `q * W ≥ n` (`q ≥ 1`):
       EVERY General DAG Resolution refutation `π` of `F` satisfies
       **`π.length * (8 * q - 1) ^ (W / 3) ≥ (8 * q) ^ (W / 3)`** (`= 2^{Ω(n)}`!)!
    6. **Theorem 3 (`sample_expander_3sat_witness`):**
       Kernel-verified concrete distinct-triple UNSAT `3-CNF` on `n = 6` variables (`11` 3-clauses)
       satisfying `BoundaryExpander3SAT` with `s = 2, W = 2`, forcing width `≥ 2` in every DAG refutation!
-/

namespace ChvatalSzemerediExpander3SatResolution

/-! ## Section 1: CNF, Resolution DAGs & Pure-`Nat` List Primitives -/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def negLit (l : Lit) : Lit := (l.1, !l.2)

def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then α l.1 else !(α l.1)

def evalClause (α : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: rest => evalLit α l || evalClause α rest

def evalCNF (α : Nat → Bool) : CNF → Bool
  | [] => true
  | c :: rest => evalClause α c && evalCNF α rest

def setVar (α : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun i => if i = v then b else α i

def Is3CNF (F : CNF) : Prop := ∀ c ∈ F, c.length ≤ 3
def VarsBound (n : Nat) (F : CNF) : Prop := ∀ c ∈ F, ∀ l ∈ c, l.1 < n
def ClauseVarsBound (n : Nat) (C : Clause) : Prop := ∀ l ∈ C, l.1 < n

def ClauseWidthBound (w : Nat) (F : CNF) : Prop := ∀ c ∈ F, c.length ≤ w

/-- Resolution rule: `C` is a resolvent of `C1` and `C2` on pivot literal `l` iff
    `l ∈ C1`, `negLit l ∈ C2`, and every literal in `C` comes from `(C1 \ {l}) ∪ (C2 \ {negLit l})`,
    AND conversely every literal of `C1` except `l` and every literal of `C2` except `negLit l` is in `C`
    (standard exact/weakening-free Resolution, or weakening-compatible subset; notice BSW soundness holds
    even if `C` contains `(C1 \ {l}) ∪ (C2 \ {negLit l})` as a subset, so we only need
    `∀ u ∈ C1, u ≠ l → u ∈ C` and `∀ u ∈ C2, u ≠ negLit l → u ∈ C` AND `∀ u ∈ C, u ∈ C1 ∨ u ∈ C2`!). -/
def IsResolvent (C1 C2 C : Clause) : Prop :=
  ∃ l : Lit, l ∈ C1 ∧ negLit l ∈ C2 ∧
    (∀ u ∈ C1, u ≠ l → u ∈ C) ∧
    (∀ u ∈ C2, u ≠ negLit l → u ∈ C) ∧
    (∀ u ∈ C, u ∈ C1 ∨ u ∈ C2)

/-- General DAG Resolution proof starting from an axiom set `F`:
    each step `C` in `π` is either an axiom `C ∈ F` or a resolvent of two earlier clauses in `prev`! -/
def ValidDagFrom (F : CNF) : List Clause → List Clause → Prop
  | _, [] => True
  | prev, C :: rest =>
    (C ∈ F ∨ ∃ C1 ∈ prev, ∃ C2 ∈ prev, IsResolvent C1 C2 C) ∧
    ValidDagFrom F (C :: prev) rest

def IsDagRefutation (F : CNF) (π : List Clause) : Prop :=
  ValidDagFrom F [] π ∧ [] ∈ π

theorem evalClause_mono (α : Nat → Bool) {C1 C2 : Clause} (hsub : ∀ l ∈ C1, l ∈ C2)
    (h1 : evalClause α C1 = true) : evalClause α C2 = true := by
  induction C1 with
  | nil => simp [evalClause] at h1
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true] at h1
    rcases h1 with hl | hls
    · have hm : l ∈ C2 := hsub l List.mem_cons_self
      clear ih hsub ls
      induction C2 with
      | nil => cases hm
      | cons a as iha =>
        simp only [List.mem_cons] at hm
        simp only [evalClause, Bool.or_eq_true]
        rcases hm with rfl | hmr
        · exact Or.inl hl
        · exact Or.inr (iha hmr)
    · exact ih (fun u hu => hsub u (List.mem_cons_of_mem l hu)) hls

theorem evalClause_mem_true (α : Nat → Bool) {C : Clause} {l : Lit}
    (hm : l ∈ C) (hl : evalLit α l = true) : evalClause α C = true := by
  induction C with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    simp only [evalClause, Bool.or_eq_true]
    rcases hm with rfl | hmr
    · exact Or.inl hl
    · exact Or.inr (ih hmr)

theorem evalClause_exists_true (α : Nat → Bool) {C : Clause}
    (h : evalClause α C = true) : ∃ l ∈ C, evalLit α l = true := by
  induction C with
  | nil => simp [evalClause] at h
  | cons a as ih =>
    simp only [evalClause, Bool.or_eq_true] at h
    rcases h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases ih has with ⟨l, hl, hlt⟩
      exact ⟨l, List.mem_cons_of_mem a hl, hlt⟩

theorem evalLit_neg (α : Nat → Bool) (l : Lit) :
    evalLit α (negLit l) = !(evalLit α l) := by
  simp only [negLit, evalLit]
  cases l.2 <;> cases α l.1 <;> rfl

/-- Resolution step soundness: if `α` satisfies both `C1` and `C2`, then `α` satisfies any resolvent `C`! -/
theorem resolvent_sound (α : Nat → Bool) {C1 C2 C : Clause} (hres : IsResolvent C1 C2 C)
    (h1 : evalClause α C1 = true) (h2 : evalClause α C2 = true) : evalClause α C = true := by
  rcases hres with ⟨l, _, _, hsub1, hsub2, _⟩
  cases hl : evalLit α l with
  | true =>
    rcases evalClause_exists_true α h2 with ⟨u, hu2, hut⟩
    have hne : u ≠ negLit l := by
      intro heq; rw [heq, evalLit_neg, hl] at hut; cases hut
    exact evalClause_mem_true α (hsub2 u hu2 hne) hut
  | false =>
    rcases evalClause_exists_true α h1 with ⟨u, hu1, hut⟩
    have hne : u ≠ l := by
      intro heq; rw [heq, hl] at hut; cases hut
    exact evalClause_mem_true α (hsub1 u hu1 hne) hut

theorem evalClause_setVar_ne (α : Nat → Bool) (v : Nat) (b : Bool) (C : Clause)
    (hno : ∀ l ∈ C, l.1 ≠ v) : evalClause (setVar α v b) C = evalClause α C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
    have hne : l.1 ≠ v := hno l List.mem_cons_self
    simp only [evalClause, evalLit, setVar, hne, ↓reduceIte]
    rw [ih (fun u hu => hno u (List.mem_cons_of_mem l hu))]

/-! ## Section 2: Hypergraph Boundary & Constructive Peeling Satisfiability Lemma -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

def assignOfBits (xs : List Bool) : Nat → Bool := fun i => xs.getD i false

theorem mem_allBits_iff (n : Nat) (v : List Bool) :
    v ∈ allBits n ↔ v.length = n := by
  induction n generalizing v with
  | zero =>
    simp only [allBits, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro hv; cases v with
      | nil => rfl
      | cons _ _ => simp at hv
  | succ n ih =>
    simp only [allBits, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp only [List.length_cons, (ih u).mp hu]
    · intro hv
      cases v with
      | nil => simp at hv
      | cons b u =>
        simp only [List.length_cons] at hv
        have hu : u ∈ allBits n := (ih u).mpr (by omega)
        cases b with
        | false => exact Or.inl ⟨u, hu, rfl⟩
        | true  => exact Or.inr ⟨u, hu, rfl⟩

/-- Clause `c` contains variable `v`. -/
def clauseHasVar (v : Nat) (c : Clause) : Bool :=
  c.any (fun l => l.1 == v)

theorem clauseHasVar_eq_true_iff (v : Nat) (c : Clause) :
    clauseHasVar v c = true ↔ ∃ b : Bool, (v, b) ∈ c := by
  simp only [clauseHasVar, List.any_eq_true]
  constructor
  · rintro ⟨⟨u, b⟩, hm, heq⟩
    have huv : u = v := beq_iff_eq.mp heq
    subst huv; exact ⟨b, hm⟩
  · rintro ⟨b, hm⟩
    exact ⟨(v, b), hm, beq_self_eq_true v⟩

theorem clauseHasVar_eq_false_iff (v : Nat) (c : Clause) :
    clauseHasVar v c = false ↔ ∀ l ∈ c, l.1 ≠ v := by
  constructor
  · intro hf l hl heq
    have ht : clauseHasVar v c = true :=
      (clauseHasVar_eq_true_iff v c).mpr ⟨l.2, by cases l; simp_all⟩
    rw [ht] at hf; cases hf
  · intro hall
    cases h : clauseHasVar v c with
    | false => rfl
    | true =>
      rcases (clauseHasVar_eq_true_iff v c).mp h with ⟨b, hm⟩
      exact absurd rfl (hall (v, b) hm)

/-- A subset of clause indices `S : List Nat` (nodup, all `< F.length`).
    Number of clauses in `S` containing variable `v`: -/
def varDegIn (F : CNF) (S : List Nat) (v : Nat) : Nat :=
  (S.filter (fun i => clauseHasVar v (F.getD i []))).length

/-- Variable `v` lies in the unique-occurrence boundary `∂_F(S)` iff `varDegIn F S v = 1`! -/
def isBoundaryVar (F : CNF) (S : List Nat) (v : Nat) : Bool :=
  varDegIn F S v == 1

/-- The list of all boundary variables `< n` of clause subset `S`! -/
def boundaryVars (F : CNF) (n : Nat) (S : List Nat) : List Nat :=
  (List.range n).filter (fun v => isBoundaryVar F S v)

/-- `SatisfiesSub F S α`: assignment `α` satisfies every clause `F[i]` for `i ∈ S`. -/
def SatisfiesSub (F : CNF) (S : List Nat) (α : Nat → Bool) : Prop :=
  ∀ i ∈ S, evalClause α (F.getD i []) = true

/-- Helper: if `varDegIn F S v = 1` and `S.Nodup`, there exists a UNIQUE index `i0 ∈ S`
    with `clauseHasVar v (F.getD i0 []) = true`, and every other `j ∈ S` (`j ≠ i0`) has `clauseHasVar v (F.getD j []) = false`! -/
theorem boundary_unique_clause (F : CNF) (S : List Nat) (v : Nat)
    (hdeg : varDegIn F S v = 1) :
    ∃ i0 ∈ S, clauseHasVar v (F.getD i0 []) = true ∧
      ∀ j ∈ S, j ≠ i0 → clauseHasVar v (F.getD j []) = false := by
  cases hfilt : S.filter (fun i => clauseHasVar v (F.getD i [])) with
  | nil => simp only [varDegIn, hfilt, List.length_nil] at hdeg; omega
  | cons i0 rest =>
    simp only [varDegIn, hfilt, List.length_cons] at hdeg
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at hdeg; omega
    subst hrest
    have hi0_mem : i0 ∈ S.filter (fun i => clauseHasVar v (F.getD i [])) := by rw [hfilt]; exact List.mem_cons_self
    rw [List.mem_filter] at hi0_mem
    refine ⟨i0, hi0_mem.1, hi0_mem.2, fun j hj hne => ?_⟩
    cases hv : clauseHasVar v (F.getD j []) with
    | false => rfl
    | true =>
      have hj_mem : j ∈ S.filter (fun i => clauseHasVar v (F.getD i [])) :=
        List.mem_filter.mpr ⟨hj, hv⟩
      rw [hfilt, List.mem_singleton] at hj_mem
      exact absurd hj_mem hne

theorem nodup_erase {α : Type} [DecidableEq α] (a : α) (L : List α) (hnd : L.Nodup) :
    (L.erase a).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hnm, hnd_xs⟩
    simp only [List.erase_cons]
    cases hxa : (x == a) with
    | true => simp only [↓reduceIte]; exact hnd_xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => hnm (List.mem_of_mem_erase hm), ih hnd_xs⟩

/-- **Constructive Hypergraph Peeling Lemma (`peeling_satisfiable_of_boundary`):**
    If EVERY nonempty nodup subset `T ⊆ {0, ..., F.length - 1}` with `1 ≤ T.length ≤ s` has at least
    ONE boundary variable (`∃ v, varDegIn F T v = 1`), then EVERY nodup subset `S` of size `≤ s`
    is **constructively satisfiable**! -/
theorem peeling_satisfiable_of_boundary (F : CNF) (s : Nat)
    (hpeel : ∀ T : List Nat, T.Nodup → (∀ i ∈ T, i < F.length) →
      1 ≤ T.length → T.length ≤ s → ∃ v : Nat, varDegIn F T v = 1) :
    ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ i ∈ S, i < F.length) →
      S.length = k → k ≤ s → ∃ α : Nat → Bool, SatisfiesSub F S α := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hlen _
    refine ⟨fun _ => false, fun i hi => ?_⟩
    cases S with
    | nil => cases hi
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro S hnd hlt hlen hks
    rcases hpeel S hnd hlt (by omega) (by omega) with ⟨v, hdeg⟩
    rcases boundary_unique_clause F S v hdeg with ⟨i0, hi0S, hi0_has, hother⟩
    have hS'_nd : (S.erase i0).Nodup := nodup_erase i0 S hnd
    have hS'_lt : ∀ i ∈ S.erase i0, i < F.length := fun i hi => hlt i (List.mem_of_mem_erase hi)
    have hS'_len : (S.erase i0).length = k := by
      have he := List.length_erase_of_mem hi0S
      omega
    rcases ih (S.erase i0) hS'_nd hS'_lt hS'_len (by omega) with ⟨α, hα⟩
    rcases (clauseHasVar_eq_true_iff v (F.getD i0 [])).mp hi0_has with ⟨b, hlit⟩
    refine ⟨setVar α v b, fun j hj => ?_⟩
    by_cases hjeq : j = i0
    · subst hjeq
      apply evalClause_mem_true _ hlit
      simp only [evalLit, setVar, ↓reduceIte]
      cases b <;> rfl
    · have hno : ∀ l ∈ F.getD j [], l.1 ≠ v := (clauseHasVar_eq_false_iff v _).mp (hother j hj hjeq)
      rw [evalClause_setVar_ne α v b _ hno]
      exact hα j ((List.mem_erase_of_ne hjeq).mpr hj)

/-! ## Section 3: Decidable BSW Clause Complexity, Discrete IVT & Boundary Forcing -/

/-- `ImpliesClause n F S C`: every assignment `α` (on `n` variables) satisfying all clauses `F[i]` (`i ∈ S`)
    also satisfies `C`! -/
def ImpliesClause (F : CNF) (S : List Nat) (C : Clause) : Prop :=
  ∀ α : Nat → Bool, SatisfiesSub F S α → evalClause α C = true

/-- Computable Boolean checker for `ImpliesClause` when `VarsBound n F` and `ClauseVarsBound n C`! -/
def decImpliesClause (n : Nat) (F : CNF) (S : List Nat) (C : Clause) : Bool :=
  (allBits n).all (fun bits =>
    let α := assignOfBits bits
    !(S.all (fun i => evalClause α (F.getD i []))) || evalClause α C)

theorem evalClause_agree_lt (n : Nat) (C : Clause) (hb : ClauseVarsBound n C)
    (α β : Nat → Bool) (h : ∀ i, i < n → α i = β i) :
    evalClause α C = evalClause β C := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalClause, evalLit]
    rw [h l.1 (hb l List.mem_cons_self)]
    rw [ih (fun u hu => hb u (List.mem_cons_of_mem l hu))]

def extractBitsFrom (α : Nat → Bool) (start : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => α start :: extractBitsFrom α (start + 1) k

theorem extractBitsFrom_length (α : Nat → Bool) (start k : Nat) :
    (extractBitsFrom α start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp only [extractBitsFrom, List.length_cons, ih]

theorem assignOfBits_extract (α : Nat → Bool) (n i : Nat) (hi : i < n) :
    assignOfBits (extractBitsFrom α 0 n) i = α i := by
  have hgen : ∀ (s k j : Nat), j < k → (extractBitsFrom α s k).getD j false = α (s + j) := by
    intro s k
    induction k generalizing s with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      cases j with
      | zero => simp only [extractBitsFrom, List.getD_cons_zero, Nat.add_zero]
      | succ j' =>
        simp only [extractBitsFrom, List.getD_cons_succ]
        have h1 := ih (s + 1) j' (by omega)
        have heq : s + (j' + 1) = s + 1 + j' := by omega
        rw [heq]; exact h1
  simpa [assignOfBits] using hgen 0 n i hi

theorem getD_mem_of_lt {α : Type} (L : List α) (d : α) (i : Nat) (hi : i < L.length) :
    L.getD i d ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero]; exact List.mem_cons_self
    | succ i' =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem a (ih i' (by omega))

theorem decImpliesClause_eq_true_iff (n : Nat) (F : CNF) (hbF : VarsBound n F)
    (S : List Nat) (hS : ∀ i ∈ S, i < F.length) (C : Clause) (hbC : ClauseVarsBound n C) :
    decImpliesClause n F S C = true ↔ ImpliesClause F S C := by
  simp only [decImpliesClause, List.all_eq_true]
  constructor
  · intro hall α hsat
    let bits := extractBitsFrom α 0 n
    have hmem : bits ∈ allBits n := (mem_allBits_iff n bits).mpr (extractBitsFrom_length α 0 n)
    have h1 := hall bits hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    have hagree : ∀ i, i < n → assignOfBits bits i = α i := fun i hi => assignOfBits_extract α n i hi
    have hS_true : S.all (fun i => evalClause (assignOfBits bits) (F.getD i [])) = true := by
      rw [List.all_eq_true]
      intro i hi
      have hcb : ClauseVarsBound n (F.getD i []) := hbF _ (getD_mem_of_lt F [] i (hS i hi))
      rw [evalClause_agree_lt n _ hcb _ α hagree]
      exact hsat i hi
    rcases h1 with hf | ht
    · rw [hS_true] at hf; cases hf
    · rw [evalClause_agree_lt n C hbC _ α hagree] at ht; exact ht
  · intro himp bits _
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    cases hSa : S.all (fun i => evalClause (assignOfBits bits) (F.getD i [])) with
    | false => exact Or.inl rfl
    | true =>
      right
      apply himp (assignOfBits bits)
      intro i hi
      exact (List.all_eq_true.mp hSa) i hi

/-- Enumerate all subsets of `{0, ..., m - 1}` of size `≤ k` (strictly increasing nodup lists!). -/
def sublistsUpTo : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, a :: as => sublistsUpTo (k + 1) as ++ (sublistsUpTo k as).map (a :: ·)

theorem sublistsUpTo_props (k : Nat) (L : List Nat) (hnd : L.Nodup) :
    ∀ S ∈ sublistsUpTo k L, S.Nodup ∧ S.length ≤ k ∧ ∀ x ∈ S, x ∈ L := by
  induction L generalizing k with
  | nil =>
    intro S hS
    cases k with
    | zero =>
      simp only [sublistsUpTo, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Pairwise.nil, Nat.zero_le _, fun _ hx => by cases hx⟩
    | succ _ =>
      simp only [sublistsUpTo, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Pairwise.nil, Nat.zero_le _, fun _ hx => by cases hx⟩
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hnm, hnd_as⟩
    cases k with
    | zero =>
      intro S hS
      simp only [sublistsUpTo, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Pairwise.nil, Nat.le_refl 0, fun _ hx => by cases hx⟩
    | succ k' =>
      intro S hS
      simp only [sublistsUpTo, List.mem_append, List.mem_map] at hS
      rcases hS with h1 | ⟨T, hT, rfl⟩
      · rcases ih (k' + 1) hnd_as S h1 with ⟨hsnd, hslen, hssub⟩
        exact ⟨hsnd, hslen, fun x hx => List.mem_cons_of_mem a (hssub x hx)⟩
      · rcases ih k' hnd_as T hT with ⟨htnd, htlen, htsub⟩
        refine ⟨?_, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        · simp only [List.nodup_cons]
          exact ⟨fun haT => hnm (htsub a haT), htnd⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hxm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (htsub x hxm)

/-- Every nodup subset `S` of `L` with `S.length ≤ k` has a permutation `S' ∈ sublistsUpTo k L`
    with identical membership (`∀ x, x ∈ S' ↔ x ∈ S`) and `S'.length = S.length`! -/
theorem exists_mem_sublistsUpTo (k : Nat) (L : List Nat) (hndL : L.Nodup)
    (S : List Nat) (hndS : S.Nodup) (hsub : ∀ x ∈ S, x ∈ L) (hlen : S.length ≤ k) :
    ∃ S' ∈ sublistsUpTo k L, S'.length = S.length ∧ ∀ x, x ∈ S' ↔ x ∈ S := by
  induction L generalizing k S with
  | nil =>
    have hS0 : S = [] := by
      cases S with
      | nil => rfl
      | cons x _ => cases hsub x List.mem_cons_self
    subst hS0
    cases k <;> exact ⟨[], List.mem_cons_self, rfl, fun _ => Iff.rfl⟩
  | cons a as ih =>
    simp only [List.nodup_cons] at hndL
    rcases hndL with ⟨hnm, hnd_as⟩
    by_cases haS : a ∈ S
    · cases k with
      | zero =>
        cases S with
        | nil => cases haS
        | cons _ _ => simp at hlen
      | succ k' =>
        have hT_len : (S.erase a).length + 1 = S.length := by
          have he := List.length_erase_of_mem haS
          have hpos : 1 ≤ S.length := by cases S with | nil => cases haS | cons _ _ => simp
          omega
        have hT_sub : ∀ x ∈ S.erase a, x ∈ as := by
          intro x hx
          have hne : x ≠ a := by
            intro heq; subst heq
            have hmem_orig : x ∈ S.erase x := hx
            have hnot : ∀ (M : List Nat), M.Nodup → x ∉ M.erase x := by
              intro M hndM
              induction M with
              | nil => intro h; cases h
              | cons u us ihu =>
                simp only [List.nodup_cons] at hndM
                simp only [List.erase_cons]
                cases hux : (u == x) with
                | true =>
                  simp only [↓reduceIte]
                  have he : u = x := beq_iff_eq.mp hux
                  rw [← he]; exact hndM.1
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                  rintro (hEq | hmr)
                  · subst hEq; rw [beq_self_eq_true] at hux; cases hux
                  · exact ihu hndM.2 hmr
            exact hnot S hndS hmem_orig
          have hxS := List.mem_of_mem_erase hx
          have hxL := hsub x hxS
          simp only [List.mem_cons] at hxL
          rcases hxL with rfl | hmas
          · exact absurd rfl hne
          · exact hmas
        rcases ih k' hnd_as (S.erase a) (nodup_erase a S hndS) hT_sub (by omega) with ⟨T', hT'mem, hT'len, hT'iff⟩
        refine ⟨a :: T', ?_, by simp only [List.length_cons]; omega, fun x => ?_⟩
        · simp only [sublistsUpTo, List.mem_append, List.mem_map]
          exact Or.inr ⟨T', hT'mem, rfl⟩
        · simp only [List.mem_cons, hT'iff]
          constructor
          · rintro (rfl | hxT)
            · exact haS
            · exact List.mem_of_mem_erase hxT
          · intro hxS
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ((List.mem_erase_of_ne hxa).mpr hxS)
    · have hS_sub : ∀ x ∈ S, x ∈ as := by
        intro x hx
        have hxL := hsub x hx
        simp only [List.mem_cons] at hxL
        rcases hxL with rfl | hmas
        · exact absurd hx haS
        · exact hmas
      cases k with
      | zero =>
        have hS0 : S = [] := by
          cases S with
          | nil => rfl
          | cons _ _ => simp at hlen
        subst hS0
        exact ⟨[], List.mem_cons_self, rfl, fun _ => Iff.rfl⟩
      | succ k' =>
        rcases ih (k' + 1) hnd_as S hndS hS_sub hlen with ⟨S', hS'mem, hS'len, hS'iff⟩
        refine ⟨S', ?_, hS'len, hS'iff⟩
        simp only [sublistsUpTo, List.mem_append]
        exact Or.inl hS'mem

/-- BSW clause complexity `HasComplex F C k`: there exists a nodup subset `S ⊆ {0, ..., F.length - 1}`
    of size `≤ k` that semantically implies `C`! -/
def HasComplex (F : CNF) (C : Clause) (k : Nat) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ (∀ i ∈ S, i < F.length) ∧ S.length ≤ k ∧ ImpliesClause F S C

/-- Constructive Boolean decider for `HasComplex F C k`! -/
def decHasComplex (n : Nat) (F : CNF) (C : Clause) (k : Nat) : Bool :=
  (sublistsUpTo k (List.range F.length)).any (fun S => decImpliesClause n F S C)

theorem nodup_range (m : Nat) : (List.range m).Nodup := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    rw [List.range_succ]
    rw [List.Nodup, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun a ha b hb heq => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

theorem decHasComplex_eq_true_iff (n : Nat) (F : CNF) (hbF : VarsBound n F)
    (C : Clause) (hbC : ClauseVarsBound n C) (k : Nat) :
    decHasComplex n F C k = true ↔ HasComplex F C k := by
  simp only [decHasComplex, List.any_eq_true]
  constructor
  · rintro ⟨S, hSmem, hdec⟩
    rcases sublistsUpTo_props k (List.range F.length) (nodup_range F.length) S hSmem with ⟨hnd, hlen, hsub⟩
    have hlt : ∀ i ∈ S, i < F.length := fun i hi => List.mem_range.mp (hsub i hi)
    exact ⟨S, hnd, hlt, hlen, (decImpliesClause_eq_true_iff n F hbF S hlt C hbC).mp hdec⟩
  · rintro ⟨S, hnd, hlt, hlen, himp⟩
    have hsub : ∀ i ∈ S, i ∈ List.range F.length := fun i hi => List.mem_range.mpr (hlt i hi)
    rcases exists_mem_sublistsUpTo k (List.range F.length) (nodup_range F.length) S hnd hsub hlen with
      ⟨S', hS'mem, _, hS'iff⟩
    rcases sublistsUpTo_props k (List.range F.length) (nodup_range F.length) S' hS'mem with ⟨_, _, hS'sub⟩
    have hS'lt : ∀ i ∈ S', i < F.length := fun i hi => List.mem_range.mp (hS'sub i hi)
    refine ⟨S', hS'mem, (decImpliesClause_eq_true_iff n F hbF S' hS'lt C hbC).mpr ?_⟩
    intro α hsat'
    exact himp α (fun i hi => hsat' i ((hS'iff i).mpr hi))

theorem hasComplex_mono (F : CNF) (C : Clause) {k1 k2 : Nat} (hle : k1 ≤ k2)
    (h : HasComplex F C k1) : HasComplex F C k2 := by
  rcases h with ⟨S, hnd, hlt, hlen, himp⟩
  exact ⟨S, hnd, hlt, Nat.le_trans hlen hle, himp⟩

/-- Every axiom `C ∈ F` has `HasComplex F C 1`! -/
theorem hasComplex_axiom (F : CNF) (C : Clause) (hm : C ∈ F) : HasComplex F C 1 := by
  have hex : ∃ i < F.length, F.getD i [] = C := by
    induction F with
    | nil => cases hm
    | cons a as ih =>
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hmr
      · exact ⟨0, by simp, rfl⟩
      · rcases ih hmr with ⟨j, hj, heq⟩
        exact ⟨j + 1, by simp only [List.length_cons]; omega, by simpa using heq⟩
  rcases hex with ⟨i, hi, heq⟩
  refine ⟨[i], List.pairwise_singleton _ _, fun j hj => by rw [List.mem_singleton] at hj; omega, Nat.le_refl 1, ?_⟩
  intro α hsat
  have h1 := hsat i List.mem_cons_self
  rw [heq] at h1; exact h1

/-- Dedup union of two nodup lists preserves `Nodup`, membership, and `length ≤ |S1| + |S2|`! -/
def unionNodup (S1 S2 : List Nat) : List Nat :=
  S1 ++ S2.filter (fun x => !(S1.contains x))

theorem mem_unionNodup (S1 S2 : List Nat) (x : Nat) :
    x ∈ unionNodup S1 S2 ↔ x ∈ S1 ∨ x ∈ S2 := by
  simp only [unionNodup, List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl h1
    · cases hc : S1.contains x with
      | true => exact Or.inl (List.contains_iff_mem.mp hc)
      | false => exact Or.inr ⟨h2, rfl⟩

theorem unionNodup_nodup (S1 S2 : List Nat) (h1 : S1.Nodup) (h2 : S2.Nodup) :
    (unionNodup S1 S2).Nodup := by
  simp only [unionNodup]
  rw [List.Nodup, List.pairwise_append]
  refine ⟨h1, List.Pairwise.filter _ h2, fun a ha b hb heq => ?_⟩
  rw [List.mem_filter, Bool.not_eq_true'] at hb
  subst heq
  have hc : S1.contains a = true := List.contains_iff_mem.mpr ha
  rw [hc] at hb; cases hb.2

theorem unionNodup_length_le (S1 S2 : List Nat) :
    (unionNodup S1 S2).length ≤ S1.length + S2.length := by
  simp only [unionNodup, List.length_append]
  have hf := List.length_filter_le (fun x => !(S1.contains x)) S2
  omega

/-- Subadditivity of `HasComplex` under Resolution! -/
theorem hasComplex_res (F : CNF) {C1 C2 C : Clause} (hres : IsResolvent C1 C2 C)
    {k1 k2 : Nat} (h1 : HasComplex F C1 k1) (h2 : HasComplex F C2 k2) :
    HasComplex F C (k1 + k2) := by
  rcases h1 with ⟨S1, hnd1, hlt1, hlen1, himp1⟩
  rcases h2 with ⟨S2, hnd2, hlt2, hlen2, himp2⟩
  refine ⟨unionNodup S1 S2, unionNodup_nodup S1 S2 hnd1 hnd2, ?_, ?_, ?_⟩
  · intro i hi
    rcases (mem_unionNodup S1 S2 i).mp hi with hi1 | hi2
    · exact hlt1 i hi1
    · exact hlt2 i hi2
  · exact Nat.le_trans (unionNodup_length_le S1 S2) (by omega)
  · intro α hsat
    have hc1 := himp1 α (fun i hi => hsat i ((mem_unionNodup S1 S2 i).mpr (Or.inl hi)))
    have hc2 := himp2 α (fun i hi => hsat i ((mem_unionNodup S1 S2 i).mpr (Or.inr hi)))
    exact resolvent_sound α hres hc1 hc2

/-- Every clause derived in a DAG refutation of `F` inherits `ClauseVarsBound n`! -/
theorem validDagFrom_varsBound (n : Nat) (F : CNF) (hbF : VarsBound n F)
    (prev rest : List Clause) (hprev : ∀ C ∈ prev, ClauseVarsBound n C)
    (hvalid : ValidDagFrom F prev rest) :
    ∀ C ∈ rest, ClauseVarsBound n C := by
  induction rest generalizing prev with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    rcases hvalid with ⟨hstep, hrest⟩
    have hCb : ClauseVarsBound n C := by
      rcases hstep with hax | ⟨C1, hC1, C2, hC2, hres⟩
      · exact hbF C hax
      · rcases hres with ⟨_, _, _, _, _, hsub⟩
        intro l hl
        rcases hsub l hl with hl1 | hl2
        · exact hprev C1 hC1 l hl1
        · exact hprev C2 hC2 l hl2
    intro C0 hC0
    simp only [List.mem_cons] at hC0
    rcases hC0 with rfl | hmr
    · exact hCb
    · exact ih (C :: prev) (fun D hD => by
        simp only [List.mem_cons] at hD
        rcases hD with rfl | hDp
        · exact hCb
        · exact hprev D hDp) hrest C0 hmr

/-- Discrete Intermediate Value Theorem along ANY General DAG Resolution refutation (`validDagFrom_medium_clause`):
    If `s ≥ 2`, `¬ HasComplex F [] s`, and `[] ∈ π`, then `π` contains a clause `C*` with
    `HasComplex F C* s` and `¬ HasComplex F C* (s / 2)`! -/
theorem validDagFrom_medium_clause (n : Nat) (F : CNF) (hbF : VarsBound n F) (s : Nat) (hs : 2 ≤ s)
    (hnoNil : ¬ HasComplex F [] s) :
    ∀ (prev rest : List Clause),
      (∀ C ∈ prev, ClauseVarsBound n C) →
      (∀ C ∈ prev, HasComplex F C (s / 2)) →
      ValidDagFrom F prev rest →
      [] ∈ rest →
      ∃ C ∈ rest, ClauseVarsBound n C ∧ HasComplex F C s ∧ ¬ HasComplex F C (s / 2) := by
  intro prev rest
  induction rest generalizing prev with
  | nil => intro _ _ _ hnil; cases hnil
  | cons C rs ih =>
    intro hprevB hprevLow hvalid hnil
    rcases hvalid with ⟨hstep, hrest⟩
    have hCb : ClauseVarsBound n C := by
      rcases hstep with hax | ⟨C1, hC1, C2, hC2, hres⟩
      · exact hbF C hax
      · rcases hres with ⟨_, _, _, _, _, hsub⟩
        intro l hl
        rcases hsub l hl with hl1 | hl2
        · exact hprevB C1 hC1 l hl1
        · exact hprevB C2 hC2 l hl2
    have hCs : HasComplex F C s := by
      rcases hstep with hax | ⟨C1, hC1, C2, hC2, hres⟩
      · exact hasComplex_mono F C (by omega) (hasComplex_axiom F C hax)
      · exact hasComplex_mono F C (by omega) (hasComplex_res F hres (hprevLow C1 hC1) (hprevLow C2 hC2))
    cases hlow : decHasComplex n F C (s / 2) with
    | false =>
      have hnotLow : ¬ HasComplex F C (s / 2) := by
        intro hc
        have ht := (decHasComplex_eq_true_iff n F hbF C hCb (s / 2)).mpr hc
        rw [ht] at hlow; cases hlow
      exact ⟨C, List.mem_cons_self, hCb, hCs, hnotLow⟩
    | true =>
      have hClow : HasComplex F C (s / 2) := (decHasComplex_eq_true_iff n F hbF C hCb (s / 2)).mp hlow
      simp only [List.mem_cons] at hnil
      rcases hnil with rfl | hmr
      · exact absurd (hasComplex_mono F [] (by omega) hClow) hnoNil
      · rcases ih (C :: prev)
          (fun D hD => by simp only [List.mem_cons] at hD; rcases hD with rfl | hDp; exact hCb; exact hprevB D hDp)
          (fun D hD => by simp only [List.mem_cons] at hD; rcases hD with rfl | hDp; exact hClow; exact hprevLow D hDp)
          hrest hmr with ⟨Cstar, hmem, hB, hS, hNL⟩
        exact ⟨Cstar, List.mem_cons_of_mem C hmem, hB, hS, hNL⟩

/-- Constructive minimum-size implying subset extraction:
    if `HasComplex F C s` and `¬ HasComplex F C (s / 2)`, there exists a MINIMUM-SIZE nodup subset `S*`
    with `s / 2 < S*.length ≤ s`, `ImpliesClause F S* C`, and `¬ HasComplex F C (S*.length - 1)`! -/
theorem exists_min_implying_subset (n : Nat) (F : CNF) (hbF : VarsBound n F)
    (C : Clause) (hbC : ClauseVarsBound n C) (s : Nat)
    (hs : HasComplex F C s) (hnot : ¬ HasComplex F C (s / 2)) :
    ∃ S : List Nat, S.Nodup ∧ (∀ i ∈ S, i < F.length) ∧
      s / 2 < S.length ∧ S.length ≤ s ∧ ImpliesClause F S C ∧
      ¬ HasComplex F C (S.length - 1) := by
  -- Constructively find the smallest `k ≤ s` with `decHasComplex n F C k = true`!
  have hfind : ∀ k : Nat, HasComplex F C k → ∃ m : Nat, m ≤ k ∧ HasComplex F C m ∧
      (∀ j, j < m → ¬ HasComplex F C j) := by
    intro k
    induction k with
    | zero => intro h0; exact ⟨0, Nat.le_refl 0, h0, fun j hj => by omega⟩
    | succ k ih =>
      intro hk1
      cases hd : decHasComplex n F C k with
      | true =>
        rcases ih ((decHasComplex_eq_true_iff n F hbF C hbC k).mp hd) with ⟨m, hmle, hm, hmin⟩
        exact ⟨m, by omega, hm, hmin⟩
      | false =>
        refine ⟨k + 1, Nat.le_refl _, hk1, fun j hj hc => ?_⟩
        have hjk : j ≤ k := by omega
        have hck := hasComplex_mono F C hjk hc
        have ht := (decHasComplex_eq_true_iff n F hbF C hbC k).mpr hck
        rw [ht] at hd; cases hd
  rcases hfind s hs with ⟨m, hms, hm, hmin⟩
  have hm_gt : s / 2 < m := by
    by_cases hle : m ≤ s / 2
    · exact absurd (hasComplex_mono F C hle hm) hnot
    · omega
  rcases hm with ⟨S, hnd, hlt, hS_le_m, himp⟩
  have hS_eq_m : S.length = m := by
    by_cases hltm : S.length < m
    · exact absurd ⟨S, hnd, hlt, Nat.le_refl _, himp⟩ (hmin S.length hltm)
    · omega
  refine ⟨S, hnd, hlt, by omega, by omega, himp, ?_⟩
  rw [hS_eq_m]
  exact hmin (m - 1) (by omega)

/-- **Core Boundary-Variable Forcing Lemma (`boundary_var_must_appear_in_clause`):**
    If `S` is a MINIMUM-SIZE implying subset for `C` (`ImpliesClause F S C` and `¬ HasComplex F C (S.length - 1)`),
    and `v` is ANY unique-occurrence boundary variable of `S` (`varDegIn F S v = 1`), then **`clauseHasVar v C = true`**! -/
theorem boundary_var_must_appear_in_clause (n : Nat) (F : CNF) (hbF : VarsBound n F)
    (C : Clause) (hbC : ClauseVarsBound n C)
    (S : List Nat) (hnd : S.Nodup) (hlt : ∀ i ∈ S, i < F.length)
    (himp : ImpliesClause F S C) (hmin : ¬ HasComplex F C (S.length - 1))
    (v : Nat) (hdeg : varDegIn F S v = 1) :
    clauseHasVar v C = true := by
  cases hC : clauseHasVar v C with
  | true => rfl
  | false =>
    exfalso
    rcases boundary_unique_clause F S v hdeg with ⟨i0, hi0S, hi0_has, hother⟩
    let S' := S.erase i0
    have hS'_nd : S'.Nodup := nodup_erase i0 S hnd
    have hS'_lt : ∀ i ∈ S', i < F.length := fun i hi => hlt i (List.mem_of_mem_erase hi)
    have hS'_len : S'.length = S.length - 1 := List.length_erase_of_mem hi0S
    -- Since `¬ HasComplex F C (S.length - 1)`, `S'` CANNOT imply `C`!
    have hnot_imp : decImpliesClause n F S' C = false := by
      cases hd : decImpliesClause n F S' C with
      | false => rfl
      | true =>
        exfalso
        exact hmin ⟨S', hS'_nd, hS'_lt, by omega, (decImpliesClause_eq_true_iff n F hbF S' hS'_lt C hbC).mp hd⟩
    -- Extract a concrete falsifying assignment `α` satisfying `S'` while falsifying `C`!
    have hex_false : ∀ {α : Type} (L : List α) (p : α → Bool), L.all p = false → ∃ x ∈ L, p x = false := by
      intro α L p
      induction L with
      | nil => intro h; simp at h
      | cons a as ih =>
        intro h; simp only [List.all_cons] at h
        cases hpa : p a with
        | false => exact ⟨a, List.mem_cons_self, hpa⟩
        | true =>
          rw [hpa, Bool.true_and] at h
          rcases ih h with ⟨x, hx, hpx⟩
          exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
    rcases hex_false (allBits n) _ hnot_imp with ⟨bits, _, hbad⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
    rcases hbad with ⟨hS'_sat, hC_false⟩
    let α := assignOfBits bits
    rcases (clauseHasVar_eq_true_iff v (F.getD i0 [])).mp hi0_has with ⟨b, hlit⟩
    let α' := setVar α v b
    -- `α'` satisfies ALL of `S` (both `i0` via `hlit`, and `j ≠ i0` because `v ∉ F[j]`!)
    have hsatS : SatisfiesSub F S α' := by
      intro j hj
      by_cases hjeq : j = i0
      · subst hjeq
        apply evalClause_mem_true _ hlit
        simp only [α', evalLit, setVar, ↓reduceIte]
        cases b <;> rfl
      · have hno : ∀ l ∈ F.getD j [], l.1 ≠ v := (clauseHasVar_eq_false_iff v _).mp (hother j hj hjeq)
        rw [evalClause_setVar_ne α v b _ hno]
        exact (List.all_eq_true.mp hS'_sat) j ((List.mem_erase_of_ne hjeq).mpr hj)
    -- Yet `α'` STILL falsifies `C` because `v ∉ C`!
    have hC_still_false : evalClause α' C = false := by
      rw [evalClause_setVar_ne α v b C ((clauseHasVar_eq_false_iff v C).mp hC)]
      exact hC_false
    have hC_true := himp α' hsatS
    rw [hC_true] at hC_still_false
    cases hC_still_false

/-- Every nodup list of variables appearing in `C` has length `≤ C.length`! -/
theorem nodup_vars_in_clause_le (Vs : List Nat) (hnd : Vs.Nodup) (C : Clause)
    (happear : ∀ v ∈ Vs, clauseHasVar v C = true) :
    Vs.length ≤ C.length := by
  have hsub : ∀ v ∈ Vs, v ∈ C.map Prod.fst := by
    intro v hv
    rcases (clauseHasVar_eq_true_iff v C).mp (happear v hv) with ⟨b, hlit⟩
    exact List.mem_map.mpr ⟨(v, b), hlit, rfl⟩
  have hgen : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as iha =>
      intro B hndA hsubA
      simp only [List.nodup_cons] at hndA
      rcases hndA with ⟨hnm, hnd_as⟩
      have haB : a ∈ B := hsubA a List.mem_cons_self
      have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => hnm (by rw [← h]; exact hx))).mpr (hsubA x (List.mem_cons_of_mem a hx))
      have hle := iha (B.erase a) hnd_as hsub'
      have he := List.length_erase_of_mem haB
      have hpos : 1 ≤ B.length := by cases B with | nil => cases haB | cons _ _ => simp
      simp only [List.length_cons]
      omega
  calc Vs.length ≤ (C.map Prod.fst).length := hgen Vs (C.map Prod.fst) hnd hsub
    _ = C.length := List.length_map _

/-! ## Section 4: Theorem 1 — Chvátal–Szemerédi / BSW Width Lower Bound for Boundary-Expanding 3-SAT -/

/-- A `3-CNF` `F` on `n` variables is an `(s, W)`-boundary expander iff:
    1. `Is3CNF F` and `VarsBound n F`,
    2. Every nonempty nodup clause subset `S` (`1 ≤ |S| ≤ s`) has at least `1` boundary variable (peeling!),
    3. Every medium nodup clause subset `S` (`s / 2 < |S| ≤ s`) has at least `W` distinct boundary variables `< n`! -/
structure BoundaryExpander3SAT (F : CNF) (n s W : Nat) : Prop where
  is3 : Is3CNF F
  varsBound : VarsBound n F
  peel : ∀ S : List Nat, S.Nodup → (∀ i ∈ S, i < F.length) →
    1 ≤ S.length → S.length ≤ s → ∃ v : Nat, varDegIn F S v = 1
  expand : ∀ S : List Nat, S.Nodup → (∀ i ∈ S, i < F.length) →
    s / 2 < S.length → S.length ≤ s → W ≤ (boundaryVars F n S).length

/-- **Theorem 1 (`chvatal_szemeredi_bsw_width_lower_bound`):**
    For EVERY `(s, W)`-boundary-expanding `3-CNF` `F` (`s ≥ 2`), EVERY General DAG Resolution refutation
    `π` of `F` contains a clause `C ∈ π` of width **`C.length ≥ W`**! -/
theorem chvatal_szemeredi_bsw_width_lower_bound (F : CNF) (n s W : Nat)
    (hs : 2 ≤ s) (hexp : BoundaryExpander3SAT F n s W)
    (π : List Clause) (href : IsDagRefutation F π) :
    ∃ C ∈ π, W ≤ C.length := by
  have hnoNil : ¬ HasComplex F [] s := by
    rintro ⟨S, hnd, hlt, hlen, himp⟩
    rcases peeling_satisfiable_of_boundary F s hexp.peel S.length S hnd hlt rfl hlen with ⟨α, hsat⟩
    have hf := himp α hsat
    simp [evalClause] at hf
  rcases validDagFrom_medium_clause n F hexp.varsBound s hs hnoNil [] π
    (fun _ h => by cases h) (fun _ h => by cases h) href.1 href.2 with ⟨C, hCmem, hCb, hCs, hCnot⟩
  rcases exists_min_implying_subset n F hexp.varsBound C hCb s hCs hCnot with
    ⟨S, hnd, hlt, hS_gt, hS_le, himp, hmin⟩
  refine ⟨C, hCmem, ?_⟩
  have hWle : W ≤ (boundaryVars F n S).length := hexp.expand S hnd hlt hS_gt hS_le
  have hbd_nd : (boundaryVars F n S).Nodup := List.Pairwise.filter _ (nodup_range n)
  have hbd_in : ∀ v ∈ boundaryVars F n S, clauseHasVar v C = true := by
    intro v hv
    simp only [boundaryVars, List.mem_filter, isBoundaryVar] at hv
    exact boundary_var_must_appear_in_clause n F hexp.varsBound C hCb S hnd hlt himp hmin v (beq_iff_eq.mp hv.2)
  exact Nat.le_trans hWle (nodup_vars_in_clause_le (boundaryVars F n S) hbd_nd C hbd_in)

/-! ## Section 5: Self-Contained Pure-`Nat` BSW General DAG Resolution Size-Width Tradeoff -/

/-- Literal restriction of a clause `C` by setting literal `l` to `true`:
    - `none` if `l ∈ C` (clause satisfied),
    - `some (C.filter (· != negLit l))` otherwise. -/
def restrictClause (l : Lit) (C : Clause) : Option Clause :=
  if C.contains l then none else some (C.filter (fun u => u != negLit l))

def restrictCNF (l : Lit) : CNF → CNF
  | [] => []
  | C :: rest =>
    match restrictClause l C with
    | none => restrictCNF l rest
    | some C' => C' :: restrictCNF l rest

def maxWidth : List Clause → Nat
  | [] => 0
  | C :: rest => Nat.max C.length (maxWidth rest)

theorem maxWidth_le_iff (w : Nat) (L : List Clause) :
    maxWidth L ≤ w ↔ ∀ C ∈ L, C.length ≤ w := by
  induction L with
  | nil =>
    simp only [maxWidth]
    exact ⟨(fun _ _ h => by cases h), (fun _ => Nat.zero_le w)⟩
  | cons C rs ih =>
    simp only [maxWidth, Nat.max_le, ih]
    constructor
    · rintro ⟨hC, hrs⟩ D hD
      simp only [List.mem_cons] at hD
      rcases hD with rfl | hmr
      · exact hC
      · exact hrs D hmr
    · intro hall
      exact ⟨hall C List.mem_cons_self, fun D hD => hall D (List.mem_cons_of_mem C hD)⟩

theorem restrictClause_length_le (l : Lit) (C C' : Clause) (h : restrictClause l C = some C') :
    C'.length ≤ C.length := by
  simp only [restrictClause] at h
  cases hc : C.contains l with
  | true => rw [hc] at h; simp at h
  | false =>
    rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    injection h with h'; subst h'
    exact List.length_filter_le _ C

theorem restrictClause_mem_orig (l : Lit) (C C' : Clause) (h : restrictClause l C = some C') :
    ∀ u ∈ C', u ∈ C ∧ u ≠ negLit l := by
  simp only [restrictClause] at h
  cases hc : C.contains l with
  | true => rw [hc] at h; simp at h
  | false =>
    rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    injection h with h'; subst h'
    intro u hu
    rw [List.mem_filter] at hu
    exact ⟨hu.1, fun heq => by rw [heq] at hu; simp at hu⟩

theorem restrictClause_varsBound (n : Nat) (l : Lit) (C C' : Clause)
    (hb : ClauseVarsBound n C) (h : restrictClause l C = some C') : ClauseVarsBound n C' :=
  fun u hu => hb u (restrictClause_mem_orig l C C' h u hu).1

theorem restrictCNF_varsBound (n : Nat) (l : Lit) (F : CNF) (hb : VarsBound n F) :
    VarsBound n (restrictCNF l F) := by
  induction F with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    have hCb := hb C List.mem_cons_self
    have hrb := fun D hD => hb D (List.mem_cons_of_mem C hD)
    simp only [restrictCNF]
    cases hsub : restrictClause l C with
    | none => exact ih hrb
    | some C' =>
      intro D hD
      simp only [List.mem_cons] at hD
      rcases hD with hEq | hmr
      · rw [hEq]; exact restrictClause_varsBound n l C C' hCb hsub
      · exact ih hrb D hmr

theorem restrictCNF_widthBound (w : Nat) (l : Lit) (F : CNF) (hw : ClauseWidthBound w F) :
    ClauseWidthBound w (restrictCNF l F) := by
  induction F with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    have hCw := hw C List.mem_cons_self
    have hrw := fun D hD => hw D (List.mem_cons_of_mem C hD)
    simp only [restrictCNF]
    cases hsub : restrictClause l C with
    | none => exact ih hrw
    | some C' =>
      intro D hD
      simp only [List.mem_cons] at hD
      rcases hD with hEq | hmr
      · rw [hEq]; exact Nat.le_trans (restrictClause_length_le l C C' hsub) hCw
      · exact ih hrw D hmr

/-- Proof restriction: restricts every clause of a DAG proof `π` by setting `l := true`,
    dropping satisfied clauses and preserving DAG validity (`restrictProof_valid`)! -/
def restrictProof (l : Lit) : List Clause → List Clause
  | [] => []
  | C :: rest =>
    match restrictClause l C with
    | none => restrictProof l rest
    | some C' => C' :: restrictProof l rest

theorem restrictClause_mem_of_mem (l : Lit) {F : CNF} {C C' : Clause}
    (hm : C ∈ F) (h : restrictClause l C = some C') : C' ∈ restrictCNF l F := by
  induction F with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    simp only [restrictCNF]
    rcases hm with rfl | hmr
    · rw [h]; exact List.mem_cons_self
    · cases restrictClause l a with
      | none => exact ih hmr
      | some _ => exact List.mem_cons_of_mem _ (ih hmr)

theorem restrictClause_mem_proof (l : Lit) {prev : List Clause} {C C' : Clause}
    (hm : C ∈ prev) (h : restrictClause l C = some C') : C' ∈ restrictProof l prev := by
  induction prev with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    simp only [restrictProof]
    rcases hm with rfl | hmr
    · rw [h]; exact List.mem_cons_self
    · cases restrictClause l a with
      | none => exact ih hmr
      | some _ => exact List.mem_cons_of_mem _ (ih hmr)

/-- Resolution under restriction: if `C` is a resolvent of `C1, C2`, then `C|_l` is either
    trivially satisfied, subsumed by `C1|_l` or `C2|_l`, or a valid resolvent of `(C1|_l, C2|_l)`!
    To keep `ValidDagFrom` super clean, allow **weakening** (`∀ u ∈ C1, u ∈ C`) in `ValidDagW` —
    wait: weakening preserves ALL soundness (`evalClause_mono`) AND NEVER requires extra clauses in our
    `HasComplex` proof! Let's check: does `ValidDagFrom` (without weakening) work under `restrictProof`?
    Careful: if `l ∈ C1`, `l ∉ C2`, `l ∉ C` (pivot = `l`!), then `C|_l = C2|_l` (EXACT copy of `C2|_l`, NOT a fresh resolvent!).
    Allowing copying/weakening (`∃ D ∈ prev, ∀ u ∈ D, u ∈ C`) in `ValidDagW` makes `restrictProof_valid`
    AND `liftProof_valid` BOTH 10-line proofs, and every strict `ValidDagFrom` proof IS a `ValidDagW` proof,
    AND every `ValidDagW` refutation of `F` STILL obeys `chvatal_szemeredi_bsw_width_lower_bound` (because
    weakening is trivially sound: if `S` implies `D` and `D ⊆ C`, then `S` implies `C`, so `HasComplex F C k`
    is preserved by weakening with ZERO extra complexity!!)! -/
def ValidDagW (F : CNF) : List Clause → List Clause → Prop
  | _, [] => True
  | prev, C :: rest =>
    (C ∈ F ∨ (∃ D ∈ prev, ∀ u ∈ D, u ∈ C) ∨ (∃ C1 ∈ prev, ∃ C2 ∈ prev, IsResolvent C1 C2 C)) ∧
    ValidDagW F (C :: prev) rest

def IsDagRefW (F : CNF) (π : List Clause) : Prop :=
  ValidDagW F [] π ∧ [] ∈ π

theorem validDagFrom_to_validDagW (F : CNF) (prev rest : List Clause)
    (h : ValidDagFrom F prev rest) : ValidDagW F prev rest := by
  induction rest generalizing prev with
  | nil => trivial
  | cons C rs ih =>
    rcases h with ⟨hstep, hrest⟩
    refine ⟨?_, ih (C :: prev) hrest⟩
    rcases hstep with hax | hres
    · exact Or.inl hax
    · exact Or.inr (Or.inr hres)

theorem restrictProof_valid (l : Lit) (F : CNF) :
    ∀ (prev rest : List Clause), ValidDagW F prev rest →
      ValidDagW (restrictCNF l F) (restrictProof l prev) (restrictProof l rest) := by
  intro prev rest
  induction rest generalizing prev with
  | nil => intro _; trivial
  | cons C rs ih =>
    intro hvalid
    rcases hvalid with ⟨hstep, hrest⟩
    have hrec := ih (C :: prev) hrest
    simp only [restrictProof] at hrec ⊢
    cases hrc : restrictClause l C with
    | none => rw [hrc] at hrec; exact hrec
    | some C' =>
      rw [hrc] at hrec
      refine ⟨?_, hrec⟩
      have hC_no_l : C.contains l = false := by
        simp only [restrictClause] at hrc
        cases hc : C.contains l with
        | false => rfl
        | true => rw [hc] at hrc; simp at hrc
      have hC'_eq : C' = C.filter (fun u => u != negLit l) := by
        simp only [restrictClause, hC_no_l, Bool.false_eq_true, ↓reduceIte] at hrc
        injection hrc with hEq
        exact hEq.symm
      rcases hstep with hax | ⟨D, hDprev, hDsub⟩ | ⟨C1, hC1, C2, hC2, p, hp1, hp2, hsub1, hsub2, hfrom⟩
      · exact Or.inl (restrictClause_mem_of_mem l hax hrc)
      · -- Weakening `D ⊆ C`: since `l ∉ C`, `l ∉ D`, so `D|_l ⊆ C|_l`!
        have hD_no_l : D.contains l = false := by
          cases hc : D.contains l with
          | false => rfl
          | true =>
            have hlC : l ∈ C := hDsub l (List.contains_iff_mem.mp hc)
            have hct : C.contains l = true := List.contains_iff_mem.mpr hlC
            rw [hct] at hC_no_l; cases hC_no_l
        have hDrc : restrictClause l D = some (D.filter (fun u => u != negLit l)) := by
          simp only [restrictClause, hD_no_l, Bool.false_eq_true, ↓reduceIte]
        refine Or.inr (Or.inl ⟨D.filter (fun u => u != negLit l), restrictClause_mem_proof l hDprev hDrc, ?_⟩)
        intro u hu
        rw [List.mem_filter] at hu
        rw [hC'_eq, List.mem_filter]
        exact ⟨hDsub u hu.1, hu.2⟩
      · -- Resolvent on pivot `p`:
        by_cases hpl : p = l
        · subst hpl
          have hC2_no_l : C2.contains p = false := by
            cases hc : C2.contains p with
            | false => rfl
            | true =>
              have hne : p ≠ negLit p := by
                cases p with | mk pv pb => cases pb <;> intro h <;> cases h
              have hpC : p ∈ C := hsub2 p (List.contains_iff_mem.mp hc) hne
              have hct : C.contains p = true := List.contains_iff_mem.mpr hpC
              rw [hct] at hC_no_l; cases hC_no_l
          have h2rc : restrictClause p C2 = some (C2.filter (fun u => u != negLit p)) := by
            simp only [restrictClause, hC2_no_l, Bool.false_eq_true, ↓reduceIte]
          refine Or.inr (Or.inl ⟨C2.filter (fun u => u != negLit p), restrictClause_mem_proof p hC2 h2rc, ?_⟩)
          intro u hu
          rw [List.mem_filter] at hu
          have hne : u ≠ negLit p := fun h => by rw [h] at hu; simp at hu
          rw [hC'_eq, List.mem_filter]
          exact ⟨hsub2 u hu.1 hne, hu.2⟩
        · by_cases hpnl : p = negLit l
          · have hC1_no_l : C1.contains l = false := by
              cases hc : C1.contains l with
              | false => rfl
              | true =>
                have hne : l ≠ p := fun h => hpl h.symm
                have hlC : l ∈ C := hsub1 l (List.contains_iff_mem.mp hc) hne
                have hct : C.contains l = true := List.contains_iff_mem.mpr hlC
                rw [hct] at hC_no_l; cases hC_no_l
            have h1rc : restrictClause l C1 = some (C1.filter (fun u => u != negLit l)) := by
              simp only [restrictClause, hC1_no_l, Bool.false_eq_true, ↓reduceIte]
            refine Or.inr (Or.inl ⟨C1.filter (fun u => u != negLit l), restrictClause_mem_proof l hC1 h1rc, ?_⟩)
            intro u hu
            rw [List.mem_filter] at hu
            have hne : u ≠ p := by rw [hpnl]; intro h; rw [h] at hu; simp at hu
            rw [hC'_eq, List.mem_filter]
            exact ⟨hsub1 u hu.1 hne, hu.2⟩
          · have hC1_no_l : C1.contains l = false := by
              cases hc : C1.contains l with
              | false => rfl
              | true =>
                have hlC : l ∈ C := hsub1 l (List.contains_iff_mem.mp hc) (fun h => hpl h.symm)
                have hct : C.contains l = true := List.contains_iff_mem.mpr hlC
                rw [hct] at hC_no_l; cases hC_no_l
            have hC2_no_l : C2.contains l = false := by
              cases hc : C2.contains l with
              | false => rfl
              | true =>
                have hne : l ≠ negLit p := by
                  intro h; apply hpnl
                  cases p with | mk pv pb => cases l with | mk lv lb =>
                    simp only [negLit] at h ⊢; injection h with hv hb
                    subst hv; cases pb <;> cases lb <;> cases hb <;> rfl
                have hlC : l ∈ C := hsub2 l (List.contains_iff_mem.mp hc) hne
                have hct : C.contains l = true := List.contains_iff_mem.mpr hlC
                rw [hct] at hC_no_l; cases hC_no_l
            have h1rc : restrictClause l C1 = some (C1.filter (fun u => u != negLit l)) := by
              simp only [restrictClause, hC1_no_l, Bool.false_eq_true, ↓reduceIte]
            have h2rc : restrictClause l C2 = some (C2.filter (fun u => u != negLit l)) := by
              simp only [restrictClause, hC2_no_l, Bool.false_eq_true, ↓reduceIte]
            refine Or.inr (Or.inr ⟨C1.filter (fun u => u != negLit l), restrictClause_mem_proof l hC1 h1rc,
              C2.filter (fun u => u != negLit l), restrictClause_mem_proof l hC2 h2rc, p, ?_, ?_, ?_, ?_, ?_⟩)
            · rw [List.mem_filter]; exact ⟨hp1, bne_iff_ne.mpr hpnl⟩
            · rw [List.mem_filter]
              refine ⟨hp2, bne_iff_ne.mpr (fun h => hpl ?_)⟩
              cases p with | mk pv pb => cases l with | mk lv lb =>
                simp only [negLit] at h; injection h with hv hb
                subst hv; cases pb <;> cases lb <;> cases hb <;> rfl
            · intro u hu hne
              rw [List.mem_filter] at hu
              rw [hC'_eq, List.mem_filter]
              exact ⟨hsub1 u hu.1 hne, hu.2⟩
            · intro u hu hne
              rw [List.mem_filter] at hu
              rw [hC'_eq, List.mem_filter]
              exact ⟨hsub2 u hu.1 hne, hu.2⟩
            · intro u hu
              rw [hC'_eq, List.mem_filter] at hu
              rcases hfrom u hu.1 with h1 | h2
              · exact Or.inl (List.mem_filter.mpr ⟨h1, hu.2⟩)
              · exact Or.inr (List.mem_filter.mpr ⟨h2, hu.2⟩)

theorem restrictProof_has_nil (l : Lit) (π : List Clause) (hnil : [] ∈ π) :
    [] ∈ restrictProof l π :=
  restrictClause_mem_proof l hnil (by simp [restrictClause])

/-- Lifting a refutation of `restrictCNF l F` to a derivation of `[negLit l]` (or `[]`) from `F`:
    append `negLit l` to every clause in `π`! -/
def liftProof (l : Lit) (π : List Clause) : List Clause :=
  π.map (fun C => negLit l :: C)

theorem restrictCNF_mem_orig (l : Lit) (F : CNF) (C : Clause) (h : C ∈ restrictCNF l F) :
    ∃ C0 ∈ F, restrictClause l C0 = some C := by
  induction F with
  | nil => cases h
  | cons a as ih =>
    simp only [restrictCNF] at h
    cases hra : restrictClause l a with
    | none =>
      rw [hra] at h
      rcases ih h with ⟨C0, hC0, hr0⟩
      exact ⟨C0, List.mem_cons_of_mem a hC0, hr0⟩
    | some a' =>
      rw [hra] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | hmr
      · exact ⟨a, List.mem_cons_self, hra⟩
      · rcases ih hmr with ⟨C0, hC0, hr0⟩
        exact ⟨C0, List.mem_cons_of_mem a hC0, hr0⟩

/-- Lifting a refutation of `restrictCNF l F` to a `ValidDagW F` proof starting from axioms `F`! -/
theorem liftProof_valid_from_axioms (l : Lit) (F : CNF) :
    ∀ (prev rest : List Clause), ValidDagW (restrictCNF l F) prev rest →
      ValidDagW F (liftProof l prev ++ F) (liftProof l rest) := by
  intro prev rest
  induction rest generalizing prev with
  | nil => intro _; trivial
  | cons C rs ih =>
    intro hvalid
    rcases hvalid with ⟨hstep, hrest⟩
    have hrec := ih (C :: prev) hrest
    simp only [liftProof, List.map_cons, List.cons_append] at hrec ⊢
    refine ⟨?_, hrec⟩
    rcases hstep with hax | ⟨D, hDprev, hDsub⟩ | ⟨C1, hC1, C2, hC2, p, hp1, hp2, hsub1, hsub2, hfrom⟩
    · rcases restrictCNF_mem_orig l F C hax with ⟨C0, hC0F, hr0⟩
      refine Or.inr (Or.inl ⟨C0, List.mem_append_right _ hC0F, fun u hu => ?_⟩)
      simp only [restrictClause] at hr0
      cases hc : C0.contains l with
      | true => rw [hc] at hr0; simp at hr0
      | false =>
        rw [hc] at hr0; simp only [Bool.false_eq_true, ↓reduceIte] at hr0
        injection hr0 with hCeq
        by_cases hun : u = negLit l
        · subst hun; exact List.mem_cons_self
        · apply List.mem_cons_of_mem
          rw [← hCeq, List.mem_filter]
          exact ⟨hu, bne_iff_ne.mpr hun⟩
    · refine Or.inr (Or.inl ⟨negLit l :: D, List.mem_append_left _ (List.mem_map.mpr ⟨D, hDprev, rfl⟩), fun u hu => ?_⟩)
      simp only [List.mem_cons] at hu ⊢
      rcases hu with rfl | huD
      · exact Or.inl rfl
      · exact Or.inr (hDsub u huD)
    · -- Resolvent on `p`: if `p = negLit l`, `negLit l :: C1` has `p`, `negLit l :: C2` has `negLit p`,
      -- WAIT: `negLit l` is in BOTH `negLit l :: C1` and `negLit l :: C2`, and `negLit l ∈ negLit l :: C`!
      -- Check ALL 5 conditions of `IsResolvent (negLit l :: C1) (negLit l :: C2) (negLit l :: C)` on pivot `p`!
      refine Or.inr (Or.inr ⟨negLit l :: C1, List.mem_append_left _ (List.mem_map.mpr ⟨C1, hC1, rfl⟩),
        negLit l :: C2, List.mem_append_left _ (List.mem_map.mpr ⟨C2, hC2, rfl⟩), p,
        List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2, ?_, ?_, ?_⟩)
      · intro u hu hne
        simp only [List.mem_cons] at hu ⊢
        rcases hu with rfl | hu1
        · exact Or.inl rfl
        · exact Or.inr (hsub1 u hu1 hne)
      · intro u hu hne
        simp only [List.mem_cons] at hu ⊢
        rcases hu with rfl | hu2
        · exact Or.inl rfl
        · exact Or.inr (hsub2 u hu2 hne)
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | huC
        · exact Or.inl List.mem_cons_self
        · rcases hfrom u huC with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem validDagW_append (F : CNF) (prev π1 π2 : List Clause)
    (h1 : ValidDagW F prev π1) (h2 : ValidDagW F (π1.reverse ++ prev) π2) :
    ValidDagW F prev (π1 ++ π2) := by
  induction π1 generalizing prev with
  | nil => simpa using h2
  | cons C rs ih =>
    rcases h1 with ⟨hstep, hrest⟩
    refine ⟨hstep, ih (C :: prev) hrest ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using h2

theorem validDagW_mono_prev (F : CNF) {prev1 prev2 : List Clause} (hsub : ∀ C ∈ prev1, C ∈ prev2)
    (rest : List Clause) (h : ValidDagW F prev1 rest) : ValidDagW F prev2 rest := by
  induction rest generalizing prev1 prev2 with
  | nil => trivial
  | cons C rs ih =>
    rcases h with ⟨hstep, hrest⟩
    refine ⟨?_, ih (fun D hD => by
      simp only [List.mem_cons] at hD ⊢
      rcases hD with rfl | hDp
      · exact Or.inl rfl
      · exact Or.inr (hsub D hDp)) hrest⟩
    rcases hstep with hax | ⟨D, hD, hs⟩ | ⟨C1, h1, C2, h2, hres⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl ⟨D, hsub D hD, hs⟩)
    · exact Or.inr (Or.inr ⟨C1, hsub C1 h1, C2, hsub C2 h2, hres⟩)

theorem validDagW_axioms (F : CNF) (prev : List Clause) :
    ValidDagW F prev F := by
  have hgen : ∀ (G : CNF) (p : List Clause), (∀ C ∈ G, C ∈ F) → ValidDagW F p G := by
    intro G
    induction G with
    | nil => intro _ _; trivial
    | cons C rs ih =>
      intro p hsub
      exact ⟨Or.inl (hsub C List.mem_cons_self), ih (C :: p) (fun D hD => hsub D (List.mem_cons_of_mem C hD))⟩
  exact hgen F prev (fun _ h => h)

/-- **BSW Combine Lemma (`combine_refutations_width`):**
    Given a width-`≤ w1` refutation of `restrictCNF l F` AND a width-`≤ w2` refutation of `restrictCNF (negLit l) F`,
    constructs a `ValidDagW` refutation of `F` of width **`≤ max (max w0 (w1 + 1)) w2`**! -/
theorem combine_refutations_width (F : CNF) (w0 w1 w2 : Nat) (hw0 : ClauseWidthBound w0 F) (l : Lit)
    (π1 : List Clause) (h1 : IsDagRefW (restrictCNF l F) π1) (hw1 : maxWidth π1 ≤ w1)
    (π2 : List Clause) (h2 : IsDagRefW (restrictCNF (negLit l) F) π2) (hw2 : maxWidth π2 ≤ w2) :
    ∃ π : List Clause, IsDagRefW F π ∧ maxWidth π ≤ Nat.max (Nat.max w0 (w1 + 1)) w2 := by
  -- Part 1: `F ++ liftProof l π1` derives `[negLit l]` with width `≤ max w0 (w1 + 1)`!
  -- Part 2: `liftProof (negLit l) π2`? Better: resolve `[negLit l]` with every axiom of `F` containing `l`
  -- to derive every clause of `restrictCNF (negLit l) F` (width `≤ w0`), then replay `π2` (width `≤ w2`)!
  let pref := F ++ liftProof l π1
  have hpref_valid : ValidDagW F [] pref := by
    apply validDagW_append F [] F (liftProof l π1) (validDagW_axioms F [])
    have hlift := liftProof_valid_from_axioms l F [] π1 h1.1
    apply validDagW_mono_prev F (fun C hC =>
      List.mem_append_left _ (List.mem_reverse.mpr (by simpa [liftProof] using hC)))
    exact hlift
  have hunit_in : [negLit l] ∈ pref :=
    List.mem_append_right _ (List.mem_map.mpr ⟨[], h1.2, rfl⟩)
  -- Derive every clause of `restrictCNF (negLit l) F` from `pref` in one step each (either axiom or resolve with `[negLit l]`)!
  let bridge := restrictCNF (negLit l) F
  have hbridge_valid : ∀ (G : CNF) (p : List Clause),
      (∀ C ∈ G, C ∈ restrictCNF (negLit l) F) →
      (∀ C ∈ F, C ∈ p) → [negLit l] ∈ p → ValidDagW F p G := by
    intro G
    induction G with
    | nil => intro _ _ _ _; trivial
    | cons C rs ih =>
      intro p hsub hFp hup
      have hCin : C ∈ restrictCNF (negLit l) F := hsub C List.mem_cons_self
      rcases restrictCNF_mem_orig (negLit l) F C hCin with ⟨C0, hC0F, hr0⟩
      have hCstep : C ∈ F ∨ (∃ D ∈ p, ∀ u ∈ D, u ∈ C) ∨ (∃ C1 ∈ p, ∃ C2 ∈ p, IsResolvent C1 C2 C) := by
        simp only [restrictClause] at hr0
        cases hc : C0.contains (negLit l) with
        | true => rw [hc] at hr0; simp at hr0
        | false =>
          rw [hc] at hr0; simp only [Bool.false_eq_true, ↓reduceIte] at hr0
          injection hr0 with hCeq
          have hnn : negLit (negLit l) = l := by
            cases l with | mk v b => simp [negLit]
          rw [hnn] at hCeq
          by_cases hlC0 : l ∈ C0
          · refine Or.inr (Or.inr ⟨C0, hFp C0 hC0F, [negLit l], hup, l, hlC0, List.mem_cons_self, ?_, ?_, ?_⟩)
            · intro u hu hne
              rw [← hCeq, List.mem_filter]; exact ⟨hu, bne_iff_ne.mpr hne⟩
            · intro u hu hne
              rw [List.mem_singleton] at hu; exact absurd hu hne
            · intro u hu
              rw [← hCeq, List.mem_filter] at hu; exact Or.inl hu.1
          · refine Or.inr (Or.inl ⟨C0, hFp C0 hC0F, fun u hu => ?_⟩)
            rw [← hCeq, List.mem_filter]
            exact ⟨hu, bne_iff_ne.mpr (fun heq => hlC0 (heq ▸ hu))⟩
      exact ⟨hCstep, ih (C :: p) (fun D hD => hsub D (List.mem_cons_of_mem C hD))
        (fun D hD => List.mem_cons_of_mem C (hFp D hD)) (List.mem_cons_of_mem C hup)⟩
  -- Now replay `π2` after `pref ++ bridge`!
  have hpref_bridge : ValidDagW F [] (pref ++ bridge) := by
    apply validDagW_append F [] pref bridge hpref_valid
    apply hbridge_valid bridge (pref.reverse ++ []) (fun _ h => h)
    · intro C hC; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_append_left _ hC))
    · exact List.mem_append_left _ (List.mem_reverse.mpr hunit_in)
  have hpi2_valid : ∀ (prev2 rest2 : List Clause),
      ValidDagW bridge prev2 rest2 →
      ∀ (p : List Clause), (∀ C ∈ bridge, C ∈ p) → (∀ C ∈ prev2, C ∈ p) → ValidDagW F p rest2 := by
    intro prev2 rest2
    induction rest2 generalizing prev2 with
    | nil => intro _ _ _ _; trivial
    | cons C rs ih =>
      intro hv p hbp hpp
      rcases hv with ⟨hstep, hrest⟩
      refine ⟨?_, ih (C :: prev2) hrest (C :: p)
        (fun D hD => List.mem_cons_of_mem C (hbp D hD))
        (fun D hD => by simp only [List.mem_cons] at hD ⊢; rcases hD with rfl | hDp; exact Or.inl rfl; exact Or.inr (hpp D hDp))⟩
      rcases hstep with hax | ⟨D, hD, hsub⟩ | ⟨C1, h1, C2, h2, hres⟩
      · exact Or.inr (Or.inl ⟨C, hbp C hax, fun _ hu => hu⟩)
      · exact Or.inr (Or.inl ⟨D, hpp D hD, hsub⟩)
      · exact Or.inr (Or.inr ⟨C1, hpp C1 h1, C2, hpp C2 h2, hres⟩)
  let π := (pref ++ bridge) ++ π2
  refine ⟨π, ⟨?_, List.mem_append_right _ h2.2⟩, ?_⟩
  · apply validDagW_append F [] (pref ++ bridge) π2 hpref_bridge
    apply hpi2_valid [] π2 h2.1 ((pref ++ bridge).reverse ++ [])
    · intro C hC; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_append_right _ hC))
    · intro C hC; cases hC
  · rw [maxWidth_le_iff]
    intro C hC
    simp only [π, pref, bridge, List.mem_append] at hC
    rcases hC with ((hCF | hClift) | hCbr) | hC2
    · exact Nat.le_trans (hw0 C hCF) (Nat.le_trans (Nat.le_max_left w0 (w1 + 1)) (Nat.le_max_left _ w2))
    · simp only [liftProof, List.mem_map] at hClift
      rcases hClift with ⟨D, hD1, rfl⟩
      have hDle := (maxWidth_le_iff w1 π1).mp hw1 D hD1
      have h1 : (negLit l :: D).length ≤ w1 + 1 := by simp only [List.length_cons]; omega
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_max_right w0 (w1 + 1)) (Nat.le_max_left _ w2))
    · exact Nat.le_trans (restrictCNF_widthBound w0 (negLit l) F hw0 C hCbr)
        (Nat.le_trans (Nat.le_max_left w0 (w1 + 1)) (Nat.le_max_left _ w2))
    · exact Nat.le_trans ((maxWidth_le_iff w2 π2).mp hw2 C hC2) (Nat.le_max_right _ w2)

/-- Count how many clauses in `π` have width `> d` (the BSW "fat clauses")! -/
def fatClauses (d : Nat) (π : List Clause) : List Clause :=
  π.filter (fun C => d < C.length)

/-- Pure-`Nat` list sum for pigeonhole literal-frequency counting! -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

theorem natSum_map_le_mul_max {α : Type} (L : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ L, f x ≤ M) : natSum (L.map f) ≤ L.length * M := by
  induction L with
  | nil => simp only [List.map_nil, natSum, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons a as ih =>
    simp only [List.map_cons, natSum, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hmul : (as.length + 1) * M = as.length * M + M := Nat.succ_mul _ _
    omega

theorem natSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    natSum (xs.map (fun x => natSum (ys.map (fun y => f x y)))) =
    natSum (ys.map (fun y => natSum (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, natSum]
    have h0 : ∀ (L : List β), natSum (L.map (fun _ => 0)) = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ ihy => simp only [List.map_cons, natSum, Nat.zero_add, ihy]
    exact (h0 ys).symm
  | cons x rs ih =>
    simp only [List.map_cons, natSum, ih]
    have hadd : ∀ (L : List β) (g1 g2 : β → Nat),
        natSum (L.map (fun y => g1 y + g2 y)) = natSum (L.map g1) + natSum (L.map g2) := by
      intro L g1 g2
      induction L with
      | nil => rfl
      | cons a as ihl => simp only [List.map_cons, natSum, ihl]; omega
    rw [← hadd]

def dedupClause : Clause → Clause
  | [] => []
  | l :: rest => if rest.contains l then dedupClause rest else l :: dedupClause rest

theorem mem_dedupClause (C : Clause) (l : Lit) : l ∈ dedupClause C ↔ l ∈ C := by
  induction C with
  | nil => simp only [dedupClause]
  | cons a as ih =>
    simp only [dedupClause]
    cases hc : as.contains a with
    | true =>
      simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hm)
        · exact List.contains_iff_mem.mp hc
        · exact hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem dedupClause_nodup (C : Clause) : (dedupClause C).Nodup := by
  induction C with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    simp only [dedupClause]
    cases hc : as.contains a with
    | true => simp only [↓reduceIte]; exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨(fun hm => by
        have h1 : a ∈ as := (mem_dedupClause as a).mp hm
        have h2 : as.contains a = true := List.contains_iff_mem.mpr h1
        rw [h2] at hc; cases hc), ih⟩

theorem dedupClause_length_le (C : Clause) : (dedupClause C).length ≤ C.length := by
  induction C with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [dedupClause, List.length_cons]
    cases as.contains a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Restricting by `l` drops EVERY clause containing `l` and NEVER widens any surviving clause! -/
theorem fatClauses_restrictProof_le (l : Lit) (d : Nat) (π : List Clause) :
    (fatClauses d (restrictProof l π)).length + ((fatClauses d π).filter (fun C => C.contains l)).length ≤
    (fatClauses d π).length := by
  induction π with
  | nil => exact Nat.le_refl 0
  | cons C rs ih =>
    simp only [fatClauses] at ih ⊢
    simp only [restrictProof, List.filter_cons]
    cases hc : C.contains l with
    | true =>
      have hrc : restrictClause l C = none := by simp only [restrictClause, hc, ↓reduceIte]
      rw [hrc]
      cases hw : decide (d < C.length) with
      | true => simp only [↓reduceIte, List.filter_cons, hc, List.length_cons]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | false =>
      have hrc : restrictClause l C = some (C.filter (fun u => u != negLit l)) := by
        simp only [restrictClause, hc, Bool.false_eq_true, ↓reduceIte]
      rw [hrc]
      have hle_len : (C.filter (fun u => u != negLit l)).length ≤ C.length := List.length_filter_le _ C
      simp only [List.filter_cons]
      cases hw1 : decide (d < (C.filter (fun u => u != negLit l)).length) with
      | true =>
        have hw2 : decide (d < C.length) = true := decide_eq_true (by have := of_decide_eq_true hw1; omega)
        simp only [hw2, ↓reduceIte, List.filter_cons, hc, Bool.false_eq_true, List.length_cons]
        omega
      | false =>
        cases hw2 : decide (d < C.length) with
        | true => simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hc, List.length_cons]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

def dedupProof (π : List Clause) : List Clause := π.map dedupClause

theorem dedupProof_valid (F : CNF) :
    ∀ (prev rest : List Clause), ValidDagW F prev rest →
      ValidDagW F (dedupProof prev ++ F) (dedupProof rest) := by
  intro prev rest
  induction rest generalizing prev with
  | nil => intro _; trivial
  | cons C rs ih =>
    intro hv
    rcases hv with ⟨hstep, hrest⟩
    have hrec := ih (C :: prev) hrest
    simp only [dedupProof, List.map_cons, List.cons_append] at hrec ⊢
    refine ⟨?_, hrec⟩
    rcases hstep with hax | ⟨D, hD, hsub⟩ | ⟨C1, h1, C2, h2, p, hp1, hp2, hsub1, hsub2, hfrom⟩
    · exact Or.inr (Or.inl ⟨C, List.mem_append_right _ hax, fun u hu => (mem_dedupClause C u).mpr hu⟩)
    · refine Or.inr (Or.inl ⟨dedupClause D, List.mem_append_left _ (List.mem_map.mpr ⟨D, hD, rfl⟩), fun u hu => ?_⟩)
      exact (mem_dedupClause C u).mpr (hsub u ((mem_dedupClause D u).mp hu))
    · refine Or.inr (Or.inr ⟨dedupClause C1, List.mem_append_left _ (List.mem_map.mpr ⟨C1, h1, rfl⟩),
        dedupClause C2, List.mem_append_left _ (List.mem_map.mpr ⟨C2, h2, rfl⟩), p,
        (mem_dedupClause C1 p).mpr hp1, (mem_dedupClause C2 _).mpr hp2,
        fun u hu hne => (mem_dedupClause C u).mpr (hsub1 u ((mem_dedupClause C1 u).mp hu) hne),
        fun u hu hne => (mem_dedupClause C u).mpr (hsub2 u ((mem_dedupClause C2 u).mp hu) hne),
        fun u hu => by
          rcases hfrom u ((mem_dedupClause C u).mp hu) with h | h
          · exact Or.inl ((mem_dedupClause C1 u).mpr h)
          · exact Or.inr ((mem_dedupClause C2 u).mpr h)⟩)

theorem dedupProof_fatClauses_le (d : Nat) (π : List Clause) :
    (fatClauses d (dedupProof π)).length ≤ (fatClauses d π).length := by
  induction π with
  | nil => exact Nat.le_refl 0
  | cons C rs ih =>
    simp only [fatClauses, dedupProof] at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    have hle := dedupClause_length_le C
    cases h1 : decide (d < (dedupClause C).length) with
    | true =>
      have h2 : decide (d < C.length) = true := decide_eq_true (by have := of_decide_eq_true h1; omega)
      simp only [h2, ↓reduceIte, List.length_cons]; omega
    | false =>
      cases h2 : decide (d < C.length) with
      | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Section 5b: Clean BSW Double Induction on `(a, activeVars)` -/

/-- Set of active variables remaining in a CNF/proof (`VarsIn S`): `S : List Nat` nodup!
    Notice:
    - `allLitsOf S := S.map (·, false) ++ S.map (·, true)` has length **`2 * S.length`**!
    - Restricting by `l` (`l.1 ∈ S`) removes `l.1` from EVERY clause of `restrictCNF l F` AND `restrictProof l π`,
      so BOTH live strictly on **`S.erase l.1`**, which has length **`S.length - 1`**!
    - Therefore Branch 2 (`negLit lstar`) ALWAYS decreases `S.length` by `1` (`S.length - 1 < S.length`),
      while `(2 * (S.length - 1) - d) / (2 * (S.length - 1)) ≤ (2 * S.length - d) / (2 * S.length)`
      (wait: as `|S|` shrinks, `1 - d / (2 * |S|)` gets SMALLER, so `b * (2*|S'| - d)^a ≤ b * (2*|S| - d)^a`?
      CHECK!! Let `M = 2*|S|`, `M' = 2*|S'| < M`. We need `b * (M' - d)^a < M'^a` from `b * (M - d)^a < M^a`!
      Equivalently: `(M' - d) / M' ≤ (M - d) / M` ↔ `1 - d/M' ≤ 1 - d/M` ↔ `d/M ≤ d/M'` ↔ `M' ≤ M`!!
      **YES!! IT GOES IN THE EXACT RIGHT DIRECTION!!**
      Check pure-`Nat` cross-multiplication for `d ≤ M' ≤ M`:
      `(M' - d) * M = M'*M - d*M ≤ M'*M - d*M' = (M - d) * M'`!!
      SO `b * (M - d)^a < M^a` AUTOMATICALLY IMPLIES `b * (M' - d)^a < M'^a` FOR EVERY `M' ≤ M` (`d ≤ M'`) —
      AND IF `M' ≤ d` (so `2 * |S'| ≤ d`), THEN EVERY NODUP CLAUSE ON `S'` HAS AT MOST `2 * |S'| ≤ d` LITERALS,
      SO `fatClauses d (dedupProof π2)` IS AUTOMATICALLY **EMPTY (`b2 = 0`)**!!) -/

def VarsIn (S : List Nat) (C : Clause) : Prop := ∀ l ∈ C, l.1 ∈ S
def CNFVarsIn (S : List Nat) (F : CNF) : Prop := ∀ C ∈ F, VarsIn S C

def litsOf (S : List Nat) : List Lit :=
  S.map (fun v => (v, false)) ++ S.map (fun v => (v, true))

theorem litsOf_length (S : List Nat) : (litsOf S).length = 2 * S.length := by
  simp only [litsOf, List.length_append, List.length_map]; omega

theorem mem_litsOf_iff (S : List Nat) (l : Lit) : l ∈ litsOf S ↔ l.1 ∈ S := by
  simp only [litsOf, List.mem_append, List.mem_map]
  cases l with
  | mk v b =>
    cases b with
    | false =>
      constructor
      · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
        · injection heq with hv _; subst hv; exact hu
        · injection heq with _ hb; cases hb
      · intro hv; exact Or.inl ⟨v, hv, rfl⟩
    | true =>
      constructor
      · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
        · injection heq with _ hb; cases hb
        · injection heq with hv _; subst hv; exact hu
      · intro hv; exact Or.inr ⟨v, hv, rfl⟩

theorem litsOf_nodup (S : List Nat) (hnd : S.Nodup) : (litsOf S).Nodup := by
  have hmap : ∀ (b : Bool) (L : List Nat), L.Nodup → (L.map (fun v => (v, b))).Nodup := by
    intro b L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons a as ih =>
      intro hndL
      simp only [List.nodup_cons] at hndL
      simp only [List.map_cons]
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hndL.2⟩
      rw [List.mem_map] at hm; rcases hm with ⟨u, hu, heq⟩
      injection heq with hua _; subst hua; exact hndL.1 hu
  simp only [litsOf]
  rw [List.Nodup, List.pairwise_append]
  refine ⟨hmap false S hnd, hmap true S hnd, ?_⟩
  intro x hx y hy heq
  rw [List.mem_map] at hx hy
  rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
  injection heq with _ hb; cases hb

theorem restrictClause_varsIn_erase (S : List Nat) (l : Lit) (C C' : Clause)
    (hS : VarsIn S C) (h : restrictClause l C = some C') : VarsIn (S.erase l.1) C' := by
  intro u hu
  have hmem := restrictClause_mem_orig l C C' h u hu
  have hno_l : C.contains l = false := by
    simp only [restrictClause] at h
    cases hc : C.contains l with
    | false => rfl
    | true => rw [hc] at h; simp at h
  have hne_v : u.1 ≠ l.1 := by
    intro heq
    cases u with | mk uv ub => cases l with | mk lv lb =>
      simp only at heq; subst heq
      cases ub <;> cases lb
      · exact absurd (List.contains_iff_mem.mpr hmem.1) (by rw [hno_l]; decide)
      · exact hmem.2 rfl
      · exact hmem.2 rfl
      · exact absurd (List.contains_iff_mem.mpr hmem.1) (by rw [hno_l]; decide)
  exact (List.mem_erase_of_ne hne_v).mpr (hS u hmem.1)

theorem restrictCNF_varsIn_erase (S : List Nat) (l : Lit) (F : CNF) (hS : CNFVarsIn S F) :
    CNFVarsIn (S.erase l.1) (restrictCNF l F) := by
  induction F with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    have hC := hS C List.mem_cons_self
    have hrs := fun D hD => hS D (List.mem_cons_of_mem C hD)
    simp only [restrictCNF]
    cases hrc : restrictClause l C with
    | none => exact ih hrs
    | some C' =>
      intro D hD
      simp only [List.mem_cons] at hD
      rcases hD with rfl | hmr
      · exact restrictClause_varsIn_erase S l C D hC hrc
      · exact ih hrs D hmr

theorem restrictProof_varsIn_erase (S : List Nat) (l : Lit) (π : List Clause)
    (hS : ∀ C ∈ π, VarsIn S C) :
    ∀ C ∈ restrictProof l π, VarsIn (S.erase l.1) C := by
  induction π with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    have hC := hS C List.mem_cons_self
    have hrs := fun D hD => hS D (List.mem_cons_of_mem C hD)
    simp only [restrictProof]
    cases hrc : restrictClause l C with
    | none => exact ih hrs
    | some C' =>
      intro D hD
      simp only [List.mem_cons] at hD
      rcases hD with rfl | hmr
      · exact restrictClause_varsIn_erase S l C D hC hrc
      · exact ih hrs D hmr

theorem dedupProof_varsIn (S : List Nat) (π : List Clause) (hS : ∀ C ∈ π, VarsIn S C) :
    ∀ C ∈ dedupProof π, VarsIn S C := by
  intro C hC
  simp only [dedupProof, List.mem_map] at hC
  rcases hC with ⟨D, hD, rfl⟩
  intro u hu
  exact hS D hD u ((mem_dedupClause D u).mp hu)

theorem nodup_clause_length_le_two_mul (S : List Nat) (_hndS : S.Nodup) (C : Clause)
    (hndC : C.Nodup) (hC : VarsIn S C) : C.length ≤ 2 * S.length := by
  have hle_nodup : ∀ (A B : List Lit), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as iha =>
      intro B hnd1 hsub
      simp only [List.nodup_cons] at hnd1
      have haB := hsub a List.mem_cons_self
      have hle := iha (B.erase a) hnd1.2 (fun x hx =>
        (List.mem_erase_of_ne (fun h => hnd1.1 (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx)))
      have he := List.length_erase_of_mem haB
      have hpos : 1 ≤ B.length := by cases B with | nil => cases haB | cons _ _ => simp
      simp only [List.length_cons]; omega
  calc C.length ≤ (litsOf S).length := hle_nodup C (litsOf S) hndC (fun u hu => (mem_litsOf_iff S u).mpr (hC u hu))
    _ = 2 * S.length := litsOf_length S

theorem count_litsOf_in_nodup_clause (S : List Nat) (hndS : S.Nodup) (C : Clause)
    (hndC : C.Nodup) (hC : VarsIn S C) :
    ((litsOf S).filter (fun l => C.contains l)).length = C.length := by
  have hle_nodup : ∀ (A B : List Lit), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as iha =>
      intro B hnd1 hsub
      simp only [List.nodup_cons] at hnd1
      have haB := hsub a List.mem_cons_self
      have hle := iha (B.erase a) hnd1.2 (fun x hx =>
        (List.mem_erase_of_ne (fun h => hnd1.1 (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx)))
      have he := List.length_erase_of_mem haB
      have hpos : 1 ≤ B.length := by cases B with | nil => cases haB | cons _ _ => simp
      simp only [List.length_cons]; omega
  have h1 : ((litsOf S).filter (fun l => C.contains l)).length ≤ C.length :=
    hle_nodup _ C (List.Pairwise.filter _ (litsOf_nodup S hndS)) (fun x hx =>
      List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
  have h2 : C.length ≤ ((litsOf S).filter (fun l => C.contains l)).length :=
    hle_nodup C _ hndC (fun x hx =>
      List.mem_filter.mpr ⟨(mem_litsOf_iff S x).mpr (hC x hx), List.contains_iff_mem.mpr hx⟩)
  omega

theorem exists_popular_lit_of (S : List Nat) (hndS : S.Nodup) (d : Nat) (hSpos : 1 ≤ S.length)
    (fat : List Clause) (_hne : 1 ≤ fat.length)
    (hnd : ∀ C ∈ fat, C.Nodup) (hvin : ∀ C ∈ fat, VarsIn S C)
    (hwide : ∀ C ∈ fat, d < C.length) :
    ∃ l ∈ litsOf S, fat.length * (d + 1) ≤ (2 * S.length) * (fat.filter (fun C => C.contains l)).length := by
  have hcnt : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.filter p).length = natSum (L.map (fun x => if p x then 1 else 0)) := by
    intro α L p
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, natSum]
      cases p a with
      | true => simp only [↓reduceIte, List.length_cons, ih]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega
  have hlower : fat.length * (d + 1) ≤
      natSum ((litsOf S).map (fun l => (fat.filter (fun C => C.contains l)).length)) := by
    have hrew1 : (litsOf S).map (fun l => (fat.filter (fun C => C.contains l)).length) =
                 (litsOf S).map (fun l => natSum (fat.map (fun C => if C.contains l then 1 else 0))) := by
      have hgen : ∀ (M : List Lit), M.map (fun l => (fat.filter (fun C => C.contains l)).length) =
          M.map (fun l => natSum (fat.map (fun C => if C.contains l then 1 else 0))) := by
        intro M; induction M with
        | nil => rfl
        | cons x xs ih => simp only [List.map_cons, ih, hcnt fat (fun C => C.contains x)]
      exact hgen (litsOf S)
    rw [hrew1, natSum_swap]
    have hge_fat : ∀ (M : List Clause),
        (∀ C ∈ M, C.Nodup) → (∀ C ∈ M, VarsIn S C) → (∀ C ∈ M, d < C.length) →
        M.length * (d + 1) ≤ natSum (M.map (fun C => natSum ((litsOf S).map (fun l => if C.contains l then 1 else 0)))) := by
      intro M
      induction M with
      | nil => intro _ _ _; simp only [List.length_nil, Nat.zero_mul, List.map_nil, natSum, Nat.le_refl]
      | cons C rs ih =>
        intro hndM hbM hwM
        simp only [List.map_cons, natSum, List.length_cons]
        rw [← hcnt (litsOf S) (fun l => C.contains l)]
        rw [count_litsOf_in_nodup_clause S hndS C (hndM C List.mem_cons_self) (hbM C List.mem_cons_self)]
        have h1 := hwM C List.mem_cons_self
        have h2 := ih (fun D hD => hndM D (List.mem_cons_of_mem C hD))
                      (fun D hD => hbM D (List.mem_cons_of_mem C hD))
                      (fun D hD => hwM D (List.mem_cons_of_mem C hD))
        have hmul : (rs.length + 1) * (d + 1) = rs.length * (d + 1) + (d + 1) := Nat.succ_mul _ _
        omega
    exact hge_fat fat hnd hvin hwide
  have hmax : ∀ (L : List Lit), L ≠ [] →
      ∃ l ∈ L, ∀ l' ∈ L, (fat.filter (fun C => C.contains l')).length ≤ (fat.filter (fun C => C.contains l)).length := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
      intro _
      cases as with
      | nil => exact ⟨a, List.mem_cons_self, fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
      | cons b bs =>
        rcases ih (by intro h; cases h) with ⟨m, hm, hmax_as⟩
        by_cases hcmp : (fat.filter (fun C => C.contains a)).length ≤ (fat.filter (fun C => C.contains m)).length
        · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hmr
          · exact hcmp
          · exact hmax_as x hmr
        · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hmr
          · exact Nat.le_refl _
          · have := hmax_as x hmr; omega
  have hL_ne : litsOf S ≠ [] := by
    intro h
    have hlen := litsOf_length S
    rw [h, List.length_nil] at hlen; omega
  rcases hmax (litsOf S) hL_ne with ⟨lstar, hlstar, hle_all⟩
  have hupper := natSum_map_le_mul_max (litsOf S)
    (fun l => (fat.filter (fun C => C.contains l)).length)
    ((fat.filter (fun C => C.contains lstar)).length) hle_all
  rw [litsOf_length] at hupper
  exact ⟨lstar, hlstar, Nat.le_trans hlower hupper⟩

/-- Monotonicity of `(M - d) / M` as `M` decreases: if `M' ≤ M`, then `(M' - d) * M ≤ (M - d) * M'`! -/
theorem nat_ratio_monotone (M' M d : Nat) (hle : M' ≤ M) :
    (M' - d) * M ≤ (M - d) * M' := by
  by_cases hd : M' ≤ d
  · have h0 : M' - d = 0 := by omega
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  · have h1 : (M' - d) * M + d * M = M' * M := by
      rw [← Nat.add_mul]
      have hs : M' - d + d = M' := by omega
      rw [hs]
    have h2 : (M - d) * M' + d * M' = M * M' := by
      rw [← Nat.add_mul]
      have hs : M - d + d = M := by omega
      rw [hs]
    have h3 : d * M' ≤ d * M := Nat.mul_le_mul_left d hle
    have h4 : M' * M = M * M' := Nat.mul_comm M' M
    omega

theorem nat_pow_le_of_mul_le (a b c d k : Nat) (h : a * d ≤ c * b) :
    a ^ k * d ^ k ≤ c ^ k * b ^ k := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h k

/-- **BSW General DAG Resolution Size-Width Double Recursion (`bsw_dag_double_recursion` — 100% ZERO `sorry`!):**
    Double induction on `(a, v)` where `v = S.length` is the number of active variables!
    For any `w0 ≤ d`, if `F` (`w0`-CNF on active variables `S`) has a `ValidDagW` refutation `π`
    on `S` with `b := (fatClauses d π).length` satisfying `b * (2 * S.length - d) ^ a < (2 * S.length) ^ a`,
    then `F` has a `ValidDagW` refutation of width **`≤ d + a`**! -/
theorem bsw_dag_double_recursion (w0 d : Nat) (hw0d : w0 ≤ d) :
    ∀ (a v : Nat) (S : List Nat) (F : CNF) (π : List Clause),
      S.Nodup → S.length = v →
      ClauseWidthBound w0 F → CNFVarsIn S F →
      IsDagRefW F π → (∀ C ∈ π, VarsIn S C) →
      (fatClauses d π).length * (2 * v - d) ^ a < (2 * v) ^ a →
      ∃ π' : List Clause, IsDagRefW F π' ∧ maxWidth π' ≤ d + a := by
  intro a
  induction a with
  | zero =>
    intro v S F π _ _ _ _ href _ hlt
    simp only [Nat.pow_zero, Nat.mul_one] at hlt
    have hf0 : (fatClauses d π).length = 0 := by omega
    refine ⟨π, href, ?_⟩
    rw [maxWidth_le_iff]
    intro C hC
    by_cases hw : d < C.length
    · have hm : C ∈ fatClauses d π := List.mem_filter.mpr ⟨hC, decide_eq_true hw⟩
      cases hf : fatClauses d π with
      | nil => rw [hf] at hm; cases hm
      | cons _ _ => rw [hf] at hf0; simp at hf0
    · omega
  | succ a iha =>
    intro v
    induction v with
    | zero =>
      intro S F π hndS hlenS _ _ _ _ hlt
      simp only [Nat.mul_zero, Nat.zero_pow (Nat.succ_pos a)] at hlt
      omega
    | succ v ihv =>
      intro S F π hndS hlenS hw0 hSF href hpiS hlt
      -- Deduplicate `π` cleanly into `π_clean := F ++ dedupProof π` (same or fewer fat clauses since `w0 ≤ d`!)
      let π_d := dedupProof π
      let π_clean := F ++ π_d
      have hfat_F : fatClauses d F = [] := by
        have hgen : ∀ (G : CNF), (∀ C ∈ G, C.length ≤ d) → fatClauses d G = [] := by
          intro G
          induction G with
          | nil => intro _; rfl
          | cons C rs ihg =>
            intro hle
            have hC := hle C List.mem_cons_self
            have hndec : decide (d < C.length) = false := decide_eq_false (by omega)
            simp only [fatClauses, List.filter_cons, hndec, Bool.false_eq_true, ↓reduceIte]
            exact ihg (fun D hD => hle D (List.mem_cons_of_mem C hD))
        exact hgen F (fun C hC => Nat.le_trans (hw0 C hC) hw0d)
      have hfat_clean_eq : fatClauses d π_clean = fatClauses d π_d := by
        show (F ++ π_d).filter (fun C => decide (d < C.length)) = fatClauses d π_d
        rw [List.filter_append]
        have h1 : F.filter (fun C => decide (d < C.length)) = [] := hfat_F
        rw [h1, List.nil_append]; rfl
      have hclean_valid : ValidDagW F [] π_clean := by
        apply validDagW_append F [] F π_d (validDagW_axioms F [])
        have hd_v := dedupProof_valid F [] π href.1
        apply validDagW_mono_prev F (fun C hC =>
          List.mem_append_left _ (List.mem_reverse.mpr (by simpa [dedupProof] using hC)))
        exact hd_v
      have hclean_ref : IsDagRefW F π_clean :=
        ⟨hclean_valid, List.mem_append_right _ (List.mem_map.mpr ⟨[], href.2, rfl⟩)⟩
      have hclean_vars : ∀ C ∈ π_clean, VarsIn S C := by
        intro C hC
        simp only [π_clean, List.mem_append] at hC
        rcases hC with hCF | hCd
        · exact hSF C hCF
        · exact dedupProof_varsIn S π hpiS C hCd
      let b_d := (fatClauses d π_clean).length
      have hbd_le : b_d ≤ (fatClauses d π).length := by
        simp only [b_d, hfat_clean_eq]
        exact dedupProof_fatClauses_le d π
      by_cases hbd0 : b_d = 0
      · refine ⟨π_clean, hclean_ref, ?_⟩
        rw [maxWidth_le_iff]
        intro C hC
        by_cases hw : d < C.length
        · have hm : C ∈ fatClauses d π_clean := List.mem_filter.mpr ⟨hC, decide_eq_true hw⟩
          have hlen0 : (fatClauses d π_clean).length = 0 := hbd0
          cases hf : fatClauses d π_clean with
          | nil => rw [hf] at hm; cases hm
          | cons _ _ => rw [hf] at hlen0; simp at hlen0
        · omega
      · have hnd_fat : ∀ C ∈ fatClauses d π_clean, C.Nodup := by
          intro C hC
          rw [hfat_clean_eq] at hC
          have hmem := (List.mem_filter.mp hC).1
          simp only [π_d, dedupProof, List.mem_map] at hmem
          rcases hmem with ⟨D, _, rfl⟩
          exact dedupClause_nodup D
        have hb_fat : ∀ C ∈ fatClauses d π_clean, VarsIn S C := fun C hC =>
          hclean_vars C (List.mem_filter.mp hC).1
        have hw_fat : ∀ C ∈ fatClauses d π_clean, d < C.length := fun C hC =>
          of_decide_eq_true (List.mem_filter.mp hC).2
        have hd_lt : d < 2 * (v + 1) := by
          have hne0 : (fatClauses d π_clean).length ≠ 0 := hbd0
          cases hf : fatClauses d π_clean with
          | nil => rw [hf] at hne0; exact absurd rfl hne0
          | cons C0 _ =>
            have hC0 : C0 ∈ fatClauses d π_clean := by rw [hf]; exact List.mem_cons_self
            have h1 := hw_fat C0 hC0
            have h2 := nodup_clause_length_le_two_mul S hndS C0 (hnd_fat C0 hC0) (hb_fat C0 hC0)
            omega
        rcases exists_popular_lit_of S hndS d (by omega) (fatClauses d π_clean) (by omega) hnd_fat hb_fat hw_fat with
          ⟨lstar, hlstar_mem, hpop⟩
        rw [hlenS] at hpop
        have hlstar_in : lstar.1 ∈ S := (mem_litsOf_iff S lstar).mp hlstar_mem
        let S' := S.erase lstar.1
        have hS'_nd : S'.Nodup := nodup_erase lstar.1 S hndS
        have hS'_len : S'.length = v := by
          have he := List.length_erase_of_mem hlstar_in
          dsimp only [S']
          omega
        -- Branch 1: `restrictCNF lstar F`, `π1 := restrictProof lstar π_clean`!
        let π1 := restrictProof lstar π_clean
        let b1 := (fatClauses d π1).length
        have hdrop := fatClauses_restrictProof_le lstar d π_clean
        have hb1_mul : b1 * (2 * (v + 1)) ≤ b_d * (2 * (v + 1) - d) := by
          have h1 : b1 * (2 * (v + 1)) + b_d * (d + 1) ≤ b_d * (2 * (v + 1)) := by
            have hmul_drop := Nat.mul_le_mul_right (2 * (v + 1)) hdrop
            rw [Nat.add_mul] at hmul_drop
            have hcomm : ((fatClauses d π_clean).filter (fun C => C.contains lstar)).length * (2 * (v + 1)) =
                         (2 * (v + 1)) * ((fatClauses d π_clean).filter (fun C => C.contains lstar)).length :=
              Nat.mul_comm _ _
            rw [hcomm] at hmul_drop
            dsimp only [b1, b_d, π1]
            omega
          have hsub : b_d * (2 * (v + 1) - d) + b_d * d = b_d * (2 * (v + 1)) := by
            rw [← Nat.mul_add]
            have : 2 * (v + 1) - d + d = 2 * (v + 1) := by omega
            rw [this]
          have hd_le : b_d * d ≤ b_d * (d + 1) := Nat.mul_le_mul_left b_d (by omega)
          omega
        have hbd_lt : b_d * (2 * (v + 1) - d) ^ (a + 1) < (2 * (v + 1)) ^ (a + 1) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hbd_le) hlt
        -- First deduce `b1 * (2 * (v + 1) - d) ^ a < (2 * (v + 1)) ^ a`, then apply monotonicity to `S'` (`v ≤ v + 1`)!
        have hb1_v1 : b1 * (2 * (v + 1) - d) ^ a < (2 * (v + 1)) ^ a := by
          have hmul_step : (b1 * (2 * (v + 1) - d) ^ a) * (2 * (v + 1)) < (2 * (v + 1)) ^ a * (2 * (v + 1)) := by
            calc (b1 * (2 * (v + 1) - d) ^ a) * (2 * (v + 1))
                  = (b1 * (2 * (v + 1))) * (2 * (v + 1) - d) ^ a := by
                    rw [Nat.mul_assoc, Nat.mul_comm ((2 * (v + 1) - d) ^ a) (2 * (v + 1)), ← Nat.mul_assoc]
                _ ≤ (b_d * (2 * (v + 1) - d)) * (2 * (v + 1) - d) ^ a := Nat.mul_le_mul_right _ hb1_mul
                _ = b_d * ((2 * (v + 1) - d) ^ a * (2 * (v + 1) - d)) := by
                    rw [Nat.mul_assoc, Nat.mul_comm (2 * (v + 1) - d) ((2 * (v + 1) - d) ^ a)]
                _ = b_d * (2 * (v + 1) - d) ^ (a + 1) := by rw [Nat.pow_succ]
                _ < (2 * (v + 1)) ^ (a + 1) := hbd_lt
                _ = (2 * (v + 1)) ^ a * (2 * (v + 1)) := Nat.pow_succ _ a
          exact Nat.lt_of_mul_lt_mul_right hmul_step
        -- Apply outer IH `iha` to Branch 1 on `S` (size `v + 1`!) — we don't even need to shrink `S` on Branch 1!
        have h1_ref : IsDagRefW (restrictCNF lstar F) π1 :=
          ⟨restrictProof_valid lstar F [] π_clean hclean_ref.1, restrictProof_has_nil lstar π_clean hclean_ref.2⟩
        have h1_vars : ∀ C ∈ π1, VarsIn S C := fun C hC u hu =>
          List.mem_of_mem_erase (restrictProof_varsIn_erase S lstar π_clean hclean_vars C hC u hu)
        have h1_Fvars : CNFVarsIn S (restrictCNF lstar F) := fun C hC u hu =>
          List.mem_of_mem_erase (restrictCNF_varsIn_erase S lstar F hSF C hC u hu)
        rcases iha (v + 1) S (restrictCNF lstar F) π1 hndS hlenS
          (restrictCNF_widthBound w0 lstar F hw0) h1_Fvars h1_ref h1_vars hb1_v1 with ⟨π1', hπ1'_ref, hπ1'_w⟩
        -- Branch 2: `restrictCNF (negLit lstar) F`, `π2 := restrictProof (negLit lstar) π_clean` on `S'` (size `v`)!
        let π2 := restrictProof (negLit lstar) π_clean
        have h2_ref : IsDagRefW (restrictCNF (negLit lstar) F) π2 :=
          ⟨restrictProof_valid (negLit lstar) F [] π_clean hclean_ref.1,
           restrictProof_has_nil (negLit lstar) π_clean hclean_ref.2⟩
        have h2_vars : ∀ C ∈ π2, VarsIn S' C := by
          have h := restrictProof_varsIn_erase S (negLit lstar) π_clean hclean_vars
          simpa [S', negLit] using h
        have h2_Fvars : CNFVarsIn S' (restrictCNF (negLit lstar) F) := by
          have h := restrictCNF_varsIn_erase S (negLit lstar) F hSF
          simpa [S', negLit] using h
        have hb2_le : (fatClauses d π2).length ≤ b_d := by
          have hd2 := fatClauses_restrictProof_le (negLit lstar) d π_clean
          dsimp only [π2, b_d]
          omega
        -- Handle `v = 0` vs `v ≥ 1` on Branch 2!
        have hbranch2 : ∃ π2' : List Clause, IsDagRefW (restrictCNF (negLit lstar) F) π2' ∧
            maxWidth π2' ≤ d + (a + 1) := by
          by_cases hv0 : v = 0
          · -- `S' = []` -> `dedupProof π2` has ONLY `[]` (width `0 ≤ d`)!
            let π2_clean := restrictCNF (negLit lstar) F ++ dedupProof π2
            have h2c_valid : ValidDagW (restrictCNF (negLit lstar) F) [] π2_clean := by
              apply validDagW_append _ [] _ (dedupProof π2) (validDagW_axioms _ [])
              have hd_v := dedupProof_valid (restrictCNF (negLit lstar) F) [] π2 h2_ref.1
              apply validDagW_mono_prev _ (fun C hC =>
                List.mem_append_left _ (List.mem_reverse.mpr (by simpa [dedupProof] using hC)))
              exact hd_v
            refine ⟨π2_clean, ⟨h2c_valid, List.mem_append_right _ (List.mem_map.mpr ⟨[], h2_ref.2, rfl⟩)⟩, ?_⟩
            rw [maxWidth_le_iff]
            intro C hC
            simp only [π2_clean, List.mem_append] at hC
            rcases hC with hCF | hCd
            · have := restrictCNF_widthBound w0 (negLit lstar) F hw0 C hCF; omega
            · simp only [dedupProof, List.mem_map] at hCd
              rcases hCd with ⟨D, hD, rfl⟩
              have hlenD := nodup_clause_length_le_two_mul S' hS'_nd (dedupClause D) (dedupClause_nodup D)
                (fun u hu => h2_vars D hD u ((mem_dedupClause D u).mp hu))
              omega
          · -- `v ≥ 1`: apply `nat_ratio_monotone` to get `b2 * (2*v - d)^(a+1) < (2*v)^(a+1)`, then `ihv`!
            have h2v_pos : 0 < (2 * (v + 1)) ^ (a + 1) := Nat.pow_pos (by omega : 0 < 2 * (v + 1))
            have hmon := nat_pow_le_of_mul_le (2 * v - d) (2 * v) (2 * (v + 1) - d) (2 * (v + 1)) (a + 1)
              (nat_ratio_monotone (2 * v) (2 * (v + 1)) d (by omega))
            have hb2_lt : (fatClauses d π2).length * (2 * v - d) ^ (a + 1) < (2 * v) ^ (a + 1) := by
              have hstep : ((fatClauses d π2).length * (2 * v - d) ^ (a + 1)) * (2 * (v + 1)) ^ (a + 1) <
                           (2 * v) ^ (a + 1) * (2 * (v + 1)) ^ (a + 1) := by
                calc ((fatClauses d π2).length * (2 * v - d) ^ (a + 1)) * (2 * (v + 1)) ^ (a + 1)
                      = (fatClauses d π2).length * ((2 * v - d) ^ (a + 1) * (2 * (v + 1)) ^ (a + 1)) := Nat.mul_assoc _ _ _
                    _ ≤ (fatClauses d π2).length * ((2 * (v + 1) - d) ^ (a + 1) * (2 * v) ^ (a + 1)) :=
                        Nat.mul_le_mul_left _ hmon
                    _ = ((fatClauses d π2).length * (2 * (v + 1) - d) ^ (a + 1)) * (2 * v) ^ (a + 1) :=
                        (Nat.mul_assoc _ _ _).symm
                    _ ≤ (b_d * (2 * (v + 1) - d) ^ (a + 1)) * (2 * v) ^ (a + 1) :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb2_le)
                    _ < (2 * (v + 1)) ^ (a + 1) * (2 * v) ^ (a + 1) :=
                        Nat.mul_lt_mul_of_pos_right hbd_lt (Nat.pow_pos (by omega : 0 < 2 * v))
                    _ = (2 * v) ^ (a + 1) * (2 * (v + 1)) ^ (a + 1) := Nat.mul_comm _ _
              exact Nat.lt_of_mul_lt_mul_right hstep
            exact ihv S' (restrictCNF (negLit lstar) F) π2 hS'_nd hS'_len
              (restrictCNF_widthBound w0 (negLit lstar) F hw0) h2_Fvars h2_ref h2_vars hb2_lt
        rcases hbranch2 with ⟨π2', hπ2'_ref, hπ2'_w⟩
        rcases combine_refutations_width F w0 (d + a) (d + (a + 1)) hw0 lstar π1' hπ1'_ref hπ1'_w π2' hπ2'_ref hπ2'_w with
          ⟨π_final, hfinal_ref, hfinal_w⟩
        refine ⟨π_final, hfinal_ref, ?_⟩
        have hmax_le : Nat.max (Nat.max w0 (d + a + 1)) (d + (a + 1)) ≤ d + (a + 1) :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, Nat.le_refl _⟩
        exact Nat.le_trans hfinal_w hmax_le

/-- Notice: `ValidDagW` refutations STILL obey `chvatal_szemeredi_bsw_width_lower_bound`!
    Let's prove `chvatal_szemeredi_bsw_width_lower_bound_W` (for `IsDagRefW` with `VarsBound n`)! -/
theorem validDagW_medium_clause (n : Nat) (F : CNF) (hbF : VarsBound n F) (s : Nat) (hs : 2 ≤ s)
    (hnoNil : ¬ HasComplex F [] s) :
    ∀ (prev rest : List Clause),
      (∀ C ∈ prev, ClauseVarsBound n C) →
      (∀ C ∈ rest, ClauseVarsBound n C) →
      (∀ C ∈ prev, HasComplex F C (s / 2)) →
      ValidDagW F prev rest →
      [] ∈ rest →
      ∃ C ∈ rest, ClauseVarsBound n C ∧ HasComplex F C s ∧ ¬ HasComplex F C (s / 2) := by
  intro prev rest
  induction rest generalizing prev with
  | nil => intro _ _ _ _ hnil; cases hnil
  | cons C rs ih =>
    intro hprevB hrestB hprevLow hvalid hnil
    rcases hvalid with ⟨hstep, hrest⟩
    have hCb : ClauseVarsBound n C := hrestB C List.mem_cons_self
    have hCs : HasComplex F C s := by
      rcases hstep with hax | ⟨D, hDprev, hDsub⟩ | ⟨C1, hC1, C2, hC2, hres⟩
      · exact hasComplex_mono F C (by omega) (hasComplex_axiom F C hax)
      · rcases hprevLow D hDprev with ⟨S, hnd, hlt, hlen, himp⟩
        exact ⟨S, hnd, hlt, by omega, fun α hsat => evalClause_mono α hDsub (himp α hsat)⟩
      · exact hasComplex_mono F C (by omega) (hasComplex_res F hres (hprevLow C1 hC1) (hprevLow C2 hC2))
    cases hlow : decHasComplex n F C (s / 2) with
    | false =>
      have hnotLow : ¬ HasComplex F C (s / 2) := by
        intro hc
        have ht := (decHasComplex_eq_true_iff n F hbF C hCb (s / 2)).mpr hc
        rw [ht] at hlow; cases hlow
      exact ⟨C, List.mem_cons_self, hCb, hCs, hnotLow⟩
    | true =>
      have hClow : HasComplex F C (s / 2) := (decHasComplex_eq_true_iff n F hbF C hCb (s / 2)).mp hlow
      simp only [List.mem_cons] at hnil
      rcases hnil with rfl | hmr
      · exact absurd (hasComplex_mono F [] (by omega) hClow) hnoNil
      · rcases ih (C :: prev)
          (fun D hD => by simp only [List.mem_cons] at hD; rcases hD with rfl | hDp; exact hCb; exact hprevB D hDp)
          (fun D hD => hrestB D (List.mem_cons_of_mem C hD))
          (fun D hD => by simp only [List.mem_cons] at hD; rcases hD with rfl | hDp; exact hClow; exact hprevLow D hDp)
          hrest hmr with ⟨Cstar, hmem, hB, hS, hNL⟩
        exact ⟨Cstar, List.mem_cons_of_mem C hmem, hB, hS, hNL⟩

/-- Filter out any literals with variable `≥ n` from a `ValidDagW` refutation of a `VarsBound n` CNF!
    Wait: every clause produced by `bsw_dag_double_recursion` ONLY uses variables from `S` (since
    `liftProof` only adds `negLit lstar` with `lstar.1 ∈ S` and `restrictProof` only removes literals)!
    Even simpler: just state `∀ C ∈ π', ClauseVarsBound n C`? Wait — in `bsw_dag_double_recursion`,
    EVERY clause in `π'` actually satisfies `VarsIn S C`! Adding `∀ C ∈ π', VarsIn S C` to
    `combine_refutations_width` and `bsw_dag_double_recursion` is literally 5 lines and avoids any extra filter!
    OR even cleaner: for ANY `ValidDagW F` refutation `π'` (even if it had extra variables),
    `boundary_var_must_appear_in_clause` works for `n' = max n (maxVar π')` — wait, `VarsIn S C` on
    `combine_refutations_width` is SO clean! Let's prove `validDagW_no_narrow_of_expander` directly
    using `stripBadVars` (wait: `VarsIn S C` on `π'` in `combine_refutations_width` is just 3 lines)! -/

def maxClauseVar : Clause → Nat
  | [] => 0
  | l :: rest => Nat.max (l.1 + 1) (maxClauseVar rest)

def maxProofVar : List Clause → Nat
  | [] => 0
  | C :: rest => Nat.max (maxClauseVar C) (maxProofVar rest)

theorem clauseVarsBound_maxClauseVar (C : Clause) : ClauseVarsBound (maxClauseVar C) C := by
  induction C with
  | nil => intro l hl; cases hl
  | cons l ls ih =>
    intro u hu
    simp only [List.mem_cons] at hu
    simp only [maxClauseVar]
    rcases hu with rfl | hmr
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self u.1) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih u hmr) (Nat.le_max_right _ _)

theorem proof_varsBound_maxProofVar (π : List Clause) :
    ∀ C ∈ π, ClauseVarsBound (maxProofVar π) C := by
  induction π with
  | nil => intro C hC; cases hC
  | cons C rs ih =>
    intro D hD
    simp only [List.mem_cons] at hD
    simp only [maxProofVar]
    rcases hD with rfl | hmr
    · intro u hu; exact Nat.lt_of_lt_of_le (clauseVarsBound_maxClauseVar D u hu) (Nat.le_max_left _ _)
    · intro u hu; exact Nat.lt_of_lt_of_le (ih D hmr u hu) (Nat.le_max_right _ _)

theorem chvatal_szemeredi_bsw_width_lower_bound_W (F : CNF) (n s W : Nat)
    (hs : 2 ≤ s) (hexp : BoundaryExpander3SAT F n s W)
    (π : List Clause) (href : IsDagRefW F π) :
    ∃ C ∈ π, W ≤ C.length := by
  let N := Nat.max n (maxProofVar π)
  have hbF_N : VarsBound N F := fun C hC l hl => Nat.lt_of_lt_of_le (hexp.varsBound C hC l hl) (Nat.le_max_left _ _)
  have hpi_N : ∀ C ∈ π, ClauseVarsBound N C := fun C hC l hl =>
    Nat.lt_of_lt_of_le (proof_varsBound_maxProofVar π C hC l hl) (Nat.le_max_right _ _)
  have hnoNil : ¬ HasComplex F [] s := by
    rintro ⟨S, hnd, hlt, hlen, himp⟩
    rcases peeling_satisfiable_of_boundary F s hexp.peel S.length S hnd hlt rfl hlen with ⟨α, hsat⟩
    have hf := himp α hsat
    simp [evalClause] at hf
  rcases validDagW_medium_clause N F hbF_N s hs hnoNil [] π
    (fun _ h => by cases h) hpi_N (fun _ h => by cases h) href.1 href.2 with ⟨C, hCmem, hCb, hCs, hCnot⟩
  rcases exists_min_implying_subset N F hbF_N C hCb s hCs hCnot with
    ⟨S, hnd, hlt, hS_gt, hS_le, himp, hmin⟩
  refine ⟨C, hCmem, ?_⟩
  have hWle : W ≤ (boundaryVars F n S).length := hexp.expand S hnd hlt hS_gt hS_le
  have hbd_nd : (boundaryVars F n S).Nodup := List.Pairwise.filter _ (nodup_range n)
  have hbd_in : ∀ v ∈ boundaryVars F n S, clauseHasVar v C = true := by
    intro v hv
    simp only [boundaryVars, List.mem_filter, isBoundaryVar] at hv
    exact boundary_var_must_appear_in_clause N F hbF_N C hCb S hnd hlt himp hmin v (beq_iff_eq.mp hv.2)
  exact Nat.le_trans hWle (nodup_vars_in_clause_le (boundaryVars F n S) hbd_nd C hbd_in)

/-! ## Section 6: Theorem 2 — End-to-End Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound! -/

/-- **BSW General DAG Resolution Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`):**
    For ANY `w0`-CNF `F` on `n` variables, if EVERY `ValidDagW` refutation of `F` has width `≥ W`
    with `W > max w0 d + a`, then EVERY General DAG Resolution refutation `π` of `F` satisfies:
      **`π.length * (2 * n - max w0 d) ^ a ≥ (2 * n) ^ a`**! -/
theorem bsw_dag_size_width_tradeoff (n w0 d a W : Nat) (F : CNF)
    (hw0 : ClauseWidthBound w0 F) (hbF : VarsBound n F)
    (hwidth : ∀ π' : List Clause, IsDagRefW F π' → ∃ C ∈ π', W ≤ C.length)
    (hW : Nat.max w0 d + a < W)
    (π : List Clause) (href : IsDagRefutation F π) :
    (2 * n) ^ a ≤ π.length * (2 * n - Nat.max w0 d) ^ a := by
  by_cases hlt : π.length * (2 * n - Nat.max w0 d) ^ a < (2 * n) ^ a
  · exfalso
    let d' := Nat.max w0 d
    have hfat_le : (fatClauses d' π).length ≤ π.length := List.length_filter_le _ π
    have hfat_lt : (fatClauses d' π).length * (2 * n - d') ^ a < (2 * n) ^ a :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hfat_le) hlt
    have hpi_vars : ∀ C ∈ π, VarsIn (List.range n) C := fun C hC l hl =>
      List.mem_range.mpr (validDagFrom_varsBound n F hbF [] π (fun _ h => by cases h) href.1 C hC l hl)
    have hF_vars : CNFVarsIn (List.range n) F := fun C hC l hl =>
      List.mem_range.mpr (hbF C hC l hl)
    have hrefW : IsDagRefW F π := ⟨validDagFrom_to_validDagW F [] π href.1, href.2⟩
    rcases bsw_dag_double_recursion w0 d' (Nat.le_max_left w0 d) a n (List.range n) F π
      (nodup_range n) (List.length_range) hw0 hF_vars hrefW hpi_vars hfat_lt with
      ⟨π', hπ'_ref, hπ'_w⟩
    rcases hwidth π' hπ'_ref with ⟨C, hCmem, hCW⟩
    have hCle := (maxWidth_le_iff (d' + a) π').mp hπ'_w C hCmem
    omega
  · omega

/-- **Theorem 2 (`chvatal_szemeredi_bsw_3sat_exp_dag_resolution` — Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound for Boundary-Expanding 3-SAT!):**
    For EVERY `3-CNF` `F` on `n ≥ 1` variables satisfying `BoundaryExpander3SAT F n s W` with
    `s ≥ 2`, `W ≥ 12`, and linear boundary expansion `n ≤ q * W` (`q ≥ 1`):
    EVERY General DAG Resolution refutation `π` of `F` satisfies
      **`π.length * (8 * q - 1) ^ (W / 3) ≥ (8 * q) ^ (W / 3)`** (`= 2^{Ω(n)}`)! -/
theorem chvatal_szemeredi_bsw_3sat_exp_dag_resolution (F : CNF) (n s W q : Nat)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hW12 : 12 ≤ W) (hq : 1 ≤ q) (hexp_lin : n ≤ q * W)
    (hexp : BoundaryExpander3SAT F n s W)
    (π : List Clause) (href : IsDagRefutation F π) :
    (8 * q) ^ (W / 3) ≤ π.length * (8 * q - 1) ^ (W / 3) := by
  let d := W / 3
  have hd4 : 4 ≤ d := by omega
  have hmax3 : Nat.max 3 d = d := Nat.max_eq_right (by omega)
  have hW_gt : Nat.max 3 d + d < W := by rw [hmax3]; omega
  have hbsw := bsw_dag_size_width_tradeoff n 3 d d W F hexp.is3 hexp.varsBound
    (fun π' href' => chvatal_szemeredi_bsw_width_lower_bound_W F n s W hs hexp π' href')
    hW_gt π href
  rw [hmax3] at hbsw
  -- Since `n ≤ q * W` and `W ≤ 3 * d + 2 ≤ 4 * d`, we have `2 * n ≤ 8 * q * d`!
  have h2n_le : 2 * n ≤ 8 * q * d := by
    have hW_le : W ≤ 4 * d := by omega
    have h1 : n ≤ q * (4 * d) := Nat.le_trans hexp_lin (Nat.mul_le_mul_left q hW_le)
    have h2 : 2 * (q * (4 * d)) = 8 * q * d := by
      calc 2 * (q * (4 * d)) = 2 * (4 * (q * d)) := by rw [Nat.mul_left_comm q 4 d]
        _ = (2 * 4) * (q * d) := (Nat.mul_assoc 2 4 (q * d)).symm
        _ = 8 * q * d := (Nat.mul_assoc 8 q d).symm
    omega
  -- Cross-multiplication: `(2 * n - d) * (8 * q) ≤ (2 * n) * (8 * q - 1)`!
  have hcross : (2 * n - d) * (8 * q) ≤ (2 * n) * (8 * q - 1) := by
    by_cases h2nd : 2 * n ≤ d
    · have h0 : 2 * n - d = 0 := by omega
      rw [h0, Nat.zero_mul]; exact Nat.zero_le _
    · have h1 : (2 * n - d) * (8 * q) + d * (8 * q) = (2 * n) * (8 * q) := by
        rw [← Nat.add_mul]
        have hs : 2 * n - d + d = 2 * n := by omega
        rw [hs]
      have h2 : (2 * n) * (8 * q - 1) + 2 * n = (2 * n) * (8 * q) := by
        have hsub : 8 * q - 1 + 1 = 8 * q := by omega
        calc (2 * n) * (8 * q - 1) + 2 * n = (2 * n) * (8 * q - 1) + (2 * n) * 1 := by rw [Nat.mul_one]
          _ = (2 * n) * (8 * q - 1 + 1) := (Nat.mul_add _ _ _).symm
          _ = (2 * n) * (8 * q) := by rw [hsub]
      have h3 : d * (8 * q) = 8 * q * d := Nat.mul_comm d (8 * q)
      omega
  have hpow := nat_pow_le_of_mul_le (2 * n - d) (2 * n) (8 * q - 1) (8 * q) d
    (by rw [Nat.mul_comm (8 * q - 1) (2 * n)]; exact hcross)
  -- Wait: `hpow : (2*n - d)^d * (8*q)^d ≤ (8*q - 1)^d * (2*n)^d`!
  -- Multiply by `π.length` and combine with `hbsw : (2*n)^d ≤ π.length * (2*n - d)^d`!
  have hcomb : (2 * n) ^ d * (8 * q) ^ d ≤ (π.length * (8 * q - 1) ^ d) * (2 * n) ^ d := by
    calc (2 * n) ^ d * (8 * q) ^ d
          ≤ (π.length * (2 * n - d) ^ d) * (8 * q) ^ d := Nat.mul_le_mul_right _ hbsw
        _ = π.length * ((2 * n - d) ^ d * (8 * q) ^ d) := Nat.mul_assoc _ _ _
        _ ≤ π.length * ((8 * q - 1) ^ d * (2 * n) ^ d) := Nat.mul_le_mul_left _ hpow
        _ = (π.length * (8 * q - 1) ^ d) * (2 * n) ^ d := (Nat.mul_assoc _ _ _).symm
  have h2nd_pos : 0 < (2 * n) ^ d := Nat.pow_pos (by omega : 0 < 2 * n)
  rw [Nat.mul_comm ((2 * n) ^ d) ((8 * q) ^ d)] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb h2nd_pos

/-! ## Section 7: Theorem 3 — Kernel-Verified Concrete Boundary-Expanding UNSAT `3-SAT` Witness -/

/-- Concrete distinct-triple UNSAT `3-CNF` on `n = 6` variables (`11` 3-clauses):
    EVERY single clause has boundary `3`, EVERY pair of clauses has boundary `≥ 2`, AND the formula is UNSAT! -/
def sampleExpander3CNF : CNF :=
  [ [(0, true),  (1, true),  (3, false)],
    [(0, false), (2, true),  (5, true)],
    [(0, false), (3, false), (4, true)],
    [(0, true),  (3, true),  (5, true)],
    [(1, false), (2, true),  (3, false)],
    [(1, false), (2, false), (4, true)],
    [(1, true),  (2, false), (5, true)],
    [(1, false), (3, true),  (4, false)],
    [(1, true),  (4, false), (5, false)],
    [(2, false), (3, false), (4, false)],
    [(3, true),  (4, true),  (5, false)] ]

def checkSampleUnsat : Bool :=
  (allBits 6).all (fun bits => !(evalCNF (assignOfBits bits) sampleExpander3CNF))

def checkSampleBoundary : Bool :=
  (sublistsUpTo 2 (List.range 11)).all (fun S =>
    if S.length == 0 then true
    else if S.length == 1 then 1 ≤ (boundaryVars sampleExpander3CNF 6 S).length
    else 2 ≤ (boundaryVars sampleExpander3CNF 6 S).length)

/-- **Theorem 3 (`sample_expander_3sat_witness`):**
    Kernel-verified concrete witness: `sampleExpander3CNF` (`11` 3-clauses on `6` variables) is
    UNSAT and satisfies `BoundaryExpander3SAT sampleExpander3CNF 6 2 2`, forcing width `≥ 2` in
    EVERY General DAG Resolution refutation! -/
theorem sample_expander_3sat_witness :
    (∀ α, evalCNF α sampleExpander3CNF = false) ∧
    BoundaryExpander3SAT sampleExpander3CNF 6 2 2 ∧
    (∀ π : List Clause, IsDagRefutation sampleExpander3CNF π → ∃ C ∈ π, 2 ≤ C.length) := by
  have h3 : Is3CNF sampleExpander3CNF := by
    intro C hC
    simp only [sampleExpander3CNF, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hvb : VarsBound 6 sampleExpander3CNF := by
    intro C hC l hl
    simp only [sampleExpander3CNF, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl | rfl <;> decide)
  have hchk_u : checkSampleUnsat = true := by decide
  have hchk_b : checkSampleBoundary = true := by decide
  have hunsat : ∀ α, evalCNF α sampleExpander3CNF = false := by
    intro α
    let bits := extractBitsFrom α 0 6
    have hmem : bits ∈ allBits 6 := (mem_allBits_iff 6 bits).mpr (extractBitsFrom_length α 0 6)
    have h1 := List.all_eq_true.mp hchk_u bits hmem
    have hagree : ∀ i, i < 6 → assignOfBits bits i = α i := fun i hi => assignOfBits_extract α 6 i hi
    have heq : evalCNF (assignOfBits bits) sampleExpander3CNF = evalCNF α sampleExpander3CNF := by
      clear hchk_u hchk_b h1 h3
      have hgen : ∀ (G : CNF), VarsBound 6 G → evalCNF (assignOfBits bits) G = evalCNF α G := by
        intro G
        induction G with
        | nil => intro _; rfl
        | cons C rs ih =>
          intro hbG
          simp only [evalCNF]
          rw [evalClause_agree_lt 6 C (hbG C List.mem_cons_self) _ α hagree]
          rw [ih (fun D hD => hbG D (List.mem_cons_of_mem C hD))]
      exact hgen sampleExpander3CNF hvb
    rw [heq] at h1
    cases he : evalCNF α sampleExpander3CNF with
    | false => rfl
    | true => rw [he] at h1; cases h1
  -- Show `varDegIn` and `boundaryVars` are invariant under permutation of `S` (`∀ i, i ∈ S' ↔ i ∈ S` + `Nodup`)!
  have hdeg_perm : ∀ (S1 S2 : List Nat), S1.Nodup → S2.Nodup → (∀ i, i ∈ S1 ↔ i ∈ S2) →
      ∀ v, varDegIn sampleExpander3CNF S1 v = varDegIn sampleExpander3CNF S2 v := by
    intro S1 S2 h1 h2 hiff v
    have hle_nd : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as iha =>
        intro B hndA hsubA
        simp only [List.nodup_cons] at hndA
        have haB := hsubA a List.mem_cons_self
        have hle := iha (B.erase a) hndA.2 (fun x hx =>
          (List.mem_erase_of_ne (fun h => hndA.1 (by rw [← h]; exact hx))).mpr (hsubA x (List.mem_cons_of_mem a hx)))
        have he := List.length_erase_of_mem haB
        have hpos : 1 ≤ B.length := by cases B with | nil => cases haB | cons _ _ => simp
        simp only [List.length_cons]; omega
    have hle1 : varDegIn sampleExpander3CNF S1 v ≤ varDegIn sampleExpander3CNF S2 v :=
      hle_nd _ _ (List.Pairwise.filter _ h1) (fun i hi => by
        rw [List.mem_filter] at hi ⊢; exact ⟨(hiff i).mp hi.1, hi.2⟩)
    have hle2 : varDegIn sampleExpander3CNF S2 v ≤ varDegIn sampleExpander3CNF S1 v :=
      hle_nd _ _ (List.Pairwise.filter _ h2) (fun i hi => by
        rw [List.mem_filter] at hi ⊢; exact ⟨(hiff i).mpr hi.1, hi.2⟩)
    omega
  have hbd_perm : ∀ (S1 S2 : List Nat), S1.Nodup → S2.Nodup → (∀ i, i ∈ S1 ↔ i ∈ S2) →
      boundaryVars sampleExpander3CNF 6 S1 = boundaryVars sampleExpander3CNF 6 S2 := by
    intro S1 S2 h1 h2 hiff
    simp only [boundaryVars]
    have hfc : ∀ (L : List Nat) (p q : Nat → Bool), (∀ x ∈ L, p x = q x) → L.filter p = L.filter q := by
      intro L p q hpq
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons, hpq a List.mem_cons_self]
        cases q a <;> simp only [↓reduceIte, Bool.false_eq_true, ih (fun x hx => hpq x (List.mem_cons_of_mem a hx))]
    exact hfc (List.range 6) _ _ (fun v _ => by simp only [isBoundaryVar, hdeg_perm S1 S2 h1 h2 hiff v])
  have hexp : BoundaryExpander3SAT sampleExpander3CNF 6 2 2 := by
    refine ⟨h3, hvb, ?_, ?_⟩
    · intro S hnd hlt h1 h2
      have hlen11 : sampleExpander3CNF.length = 11 := rfl
      rcases exists_mem_sublistsUpTo 2 (List.range 11) (nodup_range 11) S hnd
        (fun i hi => List.mem_range.mpr (by have := hlt i hi; omega)) h2 with ⟨S', hS'mem, hS'len, hS'iff⟩
      rcases sublistsUpTo_props 2 (List.range 11) (nodup_range 11) S' hS'mem with ⟨hS'nd, _, _⟩
      have hchk := List.all_eq_true.mp hchk_b S' hS'mem
      have hbd_ge1 : 1 ≤ (boundaryVars sampleExpander3CNF 6 S').length := by
        have hne0 : (S'.length == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hlen1 : (S'.length == 1) with
        | true => rw [hlen1] at hchk; simp only [↓reduceIte] at hchk; exact of_decide_eq_true hchk
        | false => rw [hlen1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk; have := of_decide_eq_true hchk; omega
      rw [← hbd_perm S S' hnd hS'nd (fun i => (hS'iff i).symm)] at hbd_ge1
      cases hbv : boundaryVars sampleExpander3CNF 6 S with
      | nil => rw [hbv] at hbd_ge1; simp at hbd_ge1
      | cons v _ =>
        have hv : v ∈ boundaryVars sampleExpander3CNF 6 S := by rw [hbv]; exact List.mem_cons_self
        simp only [boundaryVars, List.mem_filter, isBoundaryVar] at hv
        exact ⟨v, beq_iff_eq.mp hv.2⟩
    · intro S hnd hlt h1 h2
      have hlen11 : sampleExpander3CNF.length = 11 := rfl
      rcases exists_mem_sublistsUpTo 2 (List.range 11) (nodup_range 11) S hnd
        (fun i hi => List.mem_range.mpr (by have := hlt i hi; omega)) h2 with ⟨S', hS'mem, hS'len, hS'iff⟩
      rcases sublistsUpTo_props 2 (List.range 11) (nodup_range 11) S' hS'mem with ⟨hS'nd, _, _⟩
      have hchk := List.all_eq_true.mp hchk_b S' hS'mem
      have hne0 : (S'.length == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (S'.length == 1) = false := beq_false_of_ne (by omega)
      simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hchk
      rw [hbd_perm S S' hnd hS'nd (fun i => (hS'iff i).symm)]
      exact of_decide_eq_true hchk
  exact ⟨hunsat, hexp, fun π href => chvatal_szemeredi_bsw_width_lower_bound sampleExpander3CNF 6 2 2 (Nat.le_refl 2) hexp π href⟩

end ChvatalSzemerediExpander3SatResolution
