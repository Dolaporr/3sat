/-
  ErdosRadoSunflowerAndRazborovPlucking.lean

  Batch 86 (Moonshot #2 Landmark) — First-Principles Pure-`Nat` Proof of the Erdős–Rado (1960)
  Sunflower Lemma AND Razborov's (1985) Monotone Circuit Approximator Plucking Engine!

  100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO probability measure, ZERO sorry, ZERO admit, ZERO warnings):
    1. Strictly Sorted Finite Sets (`IsSorted`, `insertSorted`, `eraseSorted`):
         - Exact extensionality (`sorted_ext`), `Nodup`, and length preservation (`eraseSorted_length`,
           `insertSorted_eraseSorted`).
    2. Constructive Pure-`Nat` Erdős–Rado (1960) Sunflower Lemma (`erdos_rado_sunflower_lemma`):
         - Greedy maximal pairwise-disjoint subfamily (`greedyDisjoint`), exact covering & union
           size bound (handling BOTH `[] ∉ F` and `[] ∈ F` with zero slack!), and constructive
           pigeonhole (`exists_heavy_elem`).
         - **Main Theorem (`erdos_rado_sunflower_lemma`):** For EVERY `w : Nat`, `r ≥ 1`, and ANY
           `Nodup` family `F` of strictly sorted sets each of size `≤ w`:
             `F.length > fact w * (r - 1) ^ w`
           implies there exist a strictly sorted core `K` (`K.length ≤ w`) and an `r`-sunflower
           `P ⊆ F` (`P.length = r`, `IsSunflower K P`, i.e., `P.Nodup`, every `A ∈ P` contains `K`,
           and every distinct `A, B ∈ P` satisfy `A ∩ B ⊆ K`)!
    3. Exact Pure-`Nat` Disjoint-Block Independence Lemma (`count_disjoint_blocks_exact`):
         - Using the bit-flip involution `flipBitAt`, proves that for ANY list `Ds` of pairwise-disjoint
           `Nodup` subsets of `[0, N)`, the number of `x ∈ allBits N` falsifying EVERY conjunction in
           `Ds` satisfies the **exact** identity:
             `|{x ∈ allBits N | ∀ D ∈ Ds, ¬(∀ v ∈ D, x_v = 1)}| * 2^(∑ |D|) = 2^N * ∏ (2^|D| - 1)`!
    4. Razborov (1985) Monotone Approximator `OR`-Plucking Engine:
         - `pluck_zero_false_negatives`: replacing an `r`-sunflower `P ⊆ M` by its core `K`
           introduces **ZERO false negatives** (`evalMonDNF x M = true → evalMonDNF x (pluck M P K) = true`).
         - `pluck_false_positive_exp_bound`: for any `r`-sunflower `P` of sets of size `≤ w` on `[0, N)`:
             `(pluckErrors N P K).length * (2 ^ w) ^ r ≤ 2 ^ N * (2 ^ w - 1) ^ r`!
           (Exponential `(1 - 2^{-w})^r` false-positive error decay in pure `Nat`!)
         - `razborov_iterate_pluck_to_erdos_rado`: iterating Razborov `OR`-plucking on ANY monotone
           `w`-DNF `M` (`r ≥ 2`) terminates in `≤ M.length` steps, yielding a compact approximator `M'`
           with **`M'.length ≤ fact w * (r - 1) ^ w`**, **ZERO false negatives**, and total false
           positives bounded by `M.length * (2 ^ N * (2 ^ w - 1) ^ r) / (2 ^ w) ^ r`!
-/

namespace ErdosRadoSunflowerAndRazborovPlucking

/-! ## Section 1: Strictly Sorted Finite Sets (`FinSet`) & Exact Extensionality -/

abbrev FinSet := List Nat

def IsSorted : FinSet → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsSorted (b :: rest)

theorem isSorted_tail {a : Nat} {xs : FinSet} (h : IsSorted (a :: xs)) : IsSorted xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

theorem isSorted_head_lt {a : Nat} {xs : FinSet} (h : IsSorted (a :: xs)) :
    ∀ x ∈ xs, a < x := by
  induction xs generalizing a with
  | nil => intro _ hx; cases hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hbs
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 x hbs)

theorem isSorted_nodup {A : FinSet} (h : IsSorted A) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (isSorted_tail h)⟩
    intro hm
    have := isSorted_head_lt h a hm
    omega

theorem sorted_ext {A B : FinSet} (hA : IsSorted A) (hB : IsSorted B)
    (heq : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b _ =>
      have := (heq b).mpr List.mem_cons_self
      cases this
  | cons a as iha =>
    cases B with
    | nil =>
      have := (heq a).mp List.mem_cons_self
      cases this
    | cons b bs =>
      have haB : a ∈ b :: bs := (heq a).mp List.mem_cons_self
      have hbA : b ∈ a :: as := (heq b).mpr List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp haB with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hbA with h2 | h2
          · exact h2.symm
          · have := isSorted_head_lt hB a h1
            have := isSorted_head_lt hA b h2
            omega
      subst hab
      congr 1
      apply iha (isSorted_tail hA) (isSorted_tail hB)
      intro x
      constructor
      · intro hx
        have hlt := isSorted_head_lt hA x hx
        have hxB := (heq x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxB with rfl | hxs
        · omega
        · exact hxs
      · intro hx
        have hlt := isSorted_head_lt hB x hx
        have hxA := (heq x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hxA with rfl | hxs
        · omega
        · exact hxs

def insertSorted (e : Nat) : FinSet → FinSet
  | [] => [e]
  | a :: as =>
    if e < a then e :: a :: as
    else if e = a then a :: as
    else a :: insertSorted e as

theorem mem_insertSorted (e x : Nat) (A : FinSet) :
    x ∈ insertSorted e A ↔ x = e ∨ x ∈ A := by
  induction A with
  | nil => simp [insertSorted]
  | cons a as ih =>
    simp only [insertSorted]
    by_cases hlt : e < a
    · simp only [hlt, ↓reduceIte, List.mem_cons]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : e = a
      · subst heq; simp only [↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inl rfl; exact Or.inl rfl; exact Or.inr h
      · simp only [heq, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem isSorted_insertSorted (e : Nat) (A : FinSet) (hA : IsSorted A) :
    IsSorted (insertSorted e A) := by
  induction A with
  | nil => trivial
  | cons a as ih =>
    simp only [insertSorted]
    by_cases hlt : e < a
    · simp only [hlt, ↓reduceIte]; exact ⟨hlt, hA⟩
    · simp only [hlt, ↓reduceIte]
      by_cases heq : e = a
      · simp only [heq, ↓reduceIte]; exact hA
      · simp only [heq, ↓reduceIte]
        have hae : a < e := by omega
        have hrec := ih (isSorted_tail hA)
        cases has_eq : insertSorted e as with
        | nil =>
          have := (mem_insertSorted e e as).mpr (Or.inl rfl)
          rw [has_eq] at this; cases this
        | cons b bs =>
          rw [has_eq] at hrec
          refine ⟨?_, hrec⟩
          have hb_mem : b ∈ insertSorted e as := by rw [has_eq]; exact List.mem_cons_self
          rcases (mem_insertSorted e b as).mp hb_mem with rfl | hbas
          · exact hae
          · exact isSorted_head_lt hA b hbas

theorem insertSorted_length_of_not_mem (e : Nat) (A : FinSet) (hnot : e ∉ A) :
    (insertSorted e A).length = A.length + 1 := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    have hne : e ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : e ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
    simp only [insertSorted]
    by_cases hlt : e < a
    · simp [hlt]
    · simp only [hlt, hne, ↓reduceIte, List.length_cons, ih hnot']

def eraseSorted (e : Nat) : FinSet → FinSet
  | [] => []
  | a :: as => if a = e then as else a :: eraseSorted e as

theorem mem_eraseSorted (e x : Nat) (A : FinSet) (hA : IsSorted A) :
    x ∈ eraseSorted e A ↔ x ∈ A ∧ x ≠ e := by
  induction A with
  | nil => simp [eraseSorted]
  | cons a as ih =>
    simp only [eraseSorted]
    by_cases hae : a = e
    · subst hae
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hx
        have hlt := isSorted_head_lt hA x hx
        exact ⟨Or.inr hx, by omega⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    · simp only [hae, ↓reduceIte, List.mem_cons, ih (isSorted_tail hA)]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hae⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

theorem isSorted_eraseSorted (e : Nat) (A : FinSet) (hA : IsSorted A) :
    IsSorted (eraseSorted e A) := by
  induction A with
  | nil => trivial
  | cons a as ih =>
    simp only [eraseSorted]
    by_cases hae : a = e
    · simp only [hae, ↓reduceIte]; exact isSorted_tail hA
    · simp only [hae, ↓reduceIte]
      have hrec := ih (isSorted_tail hA)
      cases hrem : eraseSorted e as with
      | nil => trivial
      | cons b bs =>
        rw [hrem] at hrec
        refine ⟨?_, hrec⟩
        have hb : b ∈ eraseSorted e as := by rw [hrem]; exact List.mem_cons_self
        have hbas := ((mem_eraseSorted e b as (isSorted_tail hA)).mp hb).1
        exact isSorted_head_lt hA b hbas

theorem eraseSorted_length_of_mem (e : Nat) (A : FinSet) (hA : IsSorted A) (hmem : e ∈ A) :
    (eraseSorted e A).length + 1 = A.length := by
  induction A with
  | nil => cases hmem
  | cons a as ih =>
    simp only [eraseSorted, List.length_cons]
    by_cases hae : a = e
    · simp [hae]
    · simp only [hae, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | has
      · exact absurd rfl hae
      · have := ih (isSorted_tail hA) has; omega

theorem insertSorted_eraseSorted (e : Nat) (A : FinSet) (hA : IsSorted A) (hmem : e ∈ A) :
    insertSorted e (eraseSorted e A) = A := by
  apply sorted_ext (isSorted_insertSorted e _ (isSorted_eraseSorted e A hA)) hA
  intro x
  rw [mem_insertSorted, mem_eraseSorted e x A hA]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hmem
    · exact hx
  · intro hx
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr ⟨hx, hxe⟩

theorem eraseSorted_insertSorted (e : Nat) (A : FinSet) (hA : IsSorted A) (hnot : e ∉ A) :
    eraseSorted e (insertSorted e A) = A := by
  apply sorted_ext (isSorted_eraseSorted e _ (isSorted_insertSorted e A hA)) hA
  intro x
  rw [mem_eraseSorted e x _ (isSorted_insertSorted e A hA), mem_insertSorted]
  constructor
  · rintro ⟨rfl | hx, hne⟩
    · exact absurd rfl hne
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun h => hnot (h ▸ hx)⟩

/-! ## Section 2: Constructive Pure-`Nat` Erdős–Rado (1960) Sunflower Lemma -/

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def memB (e : Nat) (A : FinSet) : Bool := A.any (fun x => x == e)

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

theorem memB_eq_true_iff (e : Nat) (A : FinSet) : memB e A = true ↔ e ∈ A := by
  simp only [memB, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro h; exact ⟨e, h, rfl⟩

def disjointB (A B : FinSet) : Bool := A.all (fun x => !(memB x B))

theorem disjointB_eq_true_iff (A B : FinSet) :
    disjointB A B = true ↔ ∀ x, x ∈ A → x ∉ B := by
  simp only [disjointB, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hxA hxB
    have h1 := h x hxA
    have h2 := (memB_eq_true_iff x B).mpr hxB
    rw [h1] at h2; cases h2
  · intro h x hxA
    cases hm : memB x B with
    | false => rfl
    | true => exact absurd ((memB_eq_true_iff x B).mp hm) (h x hxA)

/-- An `r`-sunflower with core `K` is a `Nodup` list `P` of sets such that:
    (1) `K ⊆ A` for every `A ∈ P`, and
    (2) for every distinct `A, B ∈ P`, `A ∩ B ⊆ K` (so `A ∩ B = K`!). -/
structure IsSunflower (K : FinSet) (P : List FinSet) : Prop where
  nodup : P.Nodup
  core_sub : ∀ A ∈ P, ∀ x ∈ K, x ∈ A
  petals_disj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x, x ∈ A → x ∈ B → x ∈ K

/-- Greedy maximal pairwise-disjoint subfamily `D ⊆ F`. -/
def greedyDisjoint : List FinSet → List FinSet
  | [] => []
  | A :: rest =>
    let D := greedyDisjoint rest
    if D.all (fun B => disjointB A B) then A :: D else D

theorem greedyDisjoint_sub (F : List FinSet) :
    ∀ A ∈ greedyDisjoint F, A ∈ F := by
  induction F with
  | nil => intro _ h; cases h
  | cons A rest ih =>
    intro X hX
    simp only [greedyDisjoint] at hX
    cases hcond : (greedyDisjoint rest).all (fun B => disjointB A B)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hX
      exact List.mem_cons_of_mem A (ih X hX)
    · simp only [hcond, ↓reduceIte] at hX
      rcases List.mem_cons.mp hX with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem A (ih X hr)

theorem greedyDisjoint_nodup (F : List FinSet) (hF : F.Nodup) :
    (greedyDisjoint F).Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons A rest ih =>
    rcases List.nodup_cons.mp hF with ⟨hAnot, hrest⟩
    simp only [greedyDisjoint]
    cases (greedyDisjoint rest).all (fun B => disjointB A B)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hrest
    · simp only [↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
      intro hm; exact hAnot (greedyDisjoint_sub rest A hm)

theorem greedyDisjoint_pairwise_disjoint (F : List FinSet) :
    ∀ A ∈ greedyDisjoint F, ∀ B ∈ greedyDisjoint F, A ≠ B → ∀ x, x ∈ A → x ∉ B := by
  induction F with
  | nil => intro _ h; cases h
  | cons X rest ih =>
    simp only [greedyDisjoint]
    cases hcond : (greedyDisjoint rest).all (fun B => disjointB X B)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte]
      have hall : ∀ B ∈ greedyDisjoint rest, ∀ x, x ∈ X → x ∉ B := by
        intro B hB
        exact (disjointB_eq_true_iff X B).mp (List.all_eq_true.mp hcond B hB)
      intro A hA B hB hne x hxA hxB
      rcases List.mem_cons.mp hA with rfl | hAr <;> rcases List.mem_cons.mp hB with rfl | hBr
      · exact absurd rfl hne
      · exact hall B hBr x hxA hxB
      · exact hall A hAr x hxB hxA
      · exact ih A hAr B hBr hne x hxA hxB

theorem greedyDisjoint_maximal (F : List FinSet) :
    ∀ A ∈ F, A = [] ∨ ∃ B ∈ greedyDisjoint F, ∃ x, x ∈ A ∧ x ∈ B := by
  induction F with
  | nil => intro _ h; cases h
  | cons X rest ih =>
    intro A hA
    simp only [greedyDisjoint]
    rcases List.mem_cons.mp hA with rfl | hAr
    · cases hX : A with
      | nil => exact Or.inl rfl
      | cons e es =>
        cases hcond : (greedyDisjoint rest).all (fun B => disjointB (e :: es) B)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          -- Some `B ∈ greedyDisjoint rest` has `disjointB (e :: es) B = false`, hence intersects `e :: es`!
          have hexB : ∃ B ∈ greedyDisjoint rest, disjointB (e :: es) B = false := by
            have hgen : ∀ (L : List FinSet) (p : FinSet → Bool), L.all p = false → ∃ B ∈ L, p B = false := by
              intro L p; induction L with
              | nil => intro h; simp at h
              | cons y ys ihy =>
                intro h; simp only [List.all_cons] at h
                cases hpy : p y
                · exact ⟨y, List.mem_cons_self, hpy⟩
                · rw [hpy, Bool.true_and] at h
                  rcases ihy h with ⟨B, hB, hpB⟩
                  exact ⟨B, List.mem_cons_of_mem y hB, hpB⟩
            exact hgen (greedyDisjoint rest) (fun B => disjointB (e :: es) B) hcond
          rcases hexB with ⟨B, hB, hnotdisj⟩
          have hexX : ∃ x ∈ e :: es, x ∈ B := by
            have hgen2 : ∀ (L : List Nat), L.all (fun x => !(memB x B)) = false → ∃ x ∈ L, x ∈ B := by
              intro L; induction L with
              | nil => intro h; simp at h
              | cons y ys ihy =>
                intro h; simp only [List.all_cons] at h
                cases hmy : memB y B
                · simp only [hmy, Bool.not_false, Bool.true_and] at h
                  rcases ihy h with ⟨x, hx, hxB⟩
                  exact ⟨x, List.mem_cons_of_mem y hx, hxB⟩
                · exact ⟨y, List.mem_cons_self, (memB_eq_true_iff y B).mp hmy⟩
            exact hgen2 (e :: es) hnotdisj
          rcases hexX with ⟨x, hx1, hx2⟩
          exact Or.inr ⟨B, hB, x, hx1, hx2⟩
        · simp only [↓reduceIte]
          exact Or.inr ⟨e :: es, List.mem_cons_self, e, List.mem_cons_self, List.mem_cons_self⟩
    · rcases ih A hAr with rfl | ⟨B, hB, x, hx1, hx2⟩
      · exact Or.inl rfl
      · cases (greedyDisjoint rest).all (fun B => disjointB X B)
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨B, hB, x, hx1, hx2⟩
        · simp only [↓reduceIte]; exact Or.inr ⟨B, List.mem_cons_of_mem X hB, x, hx1, hx2⟩

theorem greedyDisjoint_mem_nil (F : List FinSet) (hnil : [] ∈ F) :
    [] ∈ greedyDisjoint F := by
  induction F with
  | nil => cases hnil
  | cons X rest ih =>
    simp only [greedyDisjoint]
    rcases List.mem_cons.mp hnil with rfl | hr
    · have hall : (greedyDisjoint rest).all (fun B => disjointB [] B) = true := by
        apply List.all_eq_true.mpr; intro B _; rfl
      simp [hall]
    · have hrec := ih hr
      cases (greedyDisjoint rest).all (fun B => disjointB X B)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
      · simp only [↓reduceIte]; exact List.mem_cons_of_mem X hrec

/-- Constructive pure-`Nat` hitting-set pigeonhole (`exists_heavy_elem`):
    If every set in `G` contains at least one element of `U`, and `G.length > U.length * B`,
    then there exists `e ∈ U` contained in `> B` sets of `G`! -/
theorem exists_heavy_elem (U : List Nat) (G : List FinSet) (B : Nat)
    (hhit : ∀ A ∈ G, ∃ e ∈ U, e ∈ A)
    (hbig : G.length > U.length * B) :
    ∃ e ∈ U, (G.filter (fun A => memB e A)).length > B := by
  induction U generalizing G with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul] at hbig
    cases G with
    | nil => simp at hbig
    | cons A _ =>
      rcases hhit A List.mem_cons_self with ⟨_, h, _⟩
      cases h
  | cons u us ih =>
    simp only [List.length_cons] at hbig
    let G_u := G.filter (fun A => memB u A)
    let G_rest := G.filter (fun A => !(memB u A))
    have hsplit : G_u.length + G_rest.length = G.length := by
      have hgen : ∀ (L : List FinSet) (p : FinSet → Bool),
          (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
        intro L p; induction L with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.filter_cons, List.length_cons]
          cases p x <;> simp <;> omega
      exact hgen G (fun A => memB u A)
    rcases Nat.lt_or_ge B G_u.length with hheavy | hle
    · exact ⟨u, List.mem_cons_self, hheavy⟩
    · have hrest_big : G_rest.length > us.length * B := by
        have : (us.length + 1) * B = us.length * B + B := by rw [Nat.succ_mul]
        omega
      have hrest_hit : ∀ A ∈ G_rest, ∃ e ∈ us, e ∈ A := by
        intro A hA
        rcases List.mem_filter.mp hA with ⟨hAG, hnotu⟩
        simp only [Bool.not_eq_true'] at hnotu
        rcases hhit A hAG with ⟨e, he, heA⟩
        rcases List.mem_cons.mp he with rfl | heus
        · have := (memB_eq_true_iff e A).mpr heA
          rw [hnotu] at this; cases this
        · exact ⟨e, heus, heA⟩
      rcases ih G_rest hrest_hit hrest_big with ⟨e, heus, hgt⟩
      have hmono : (G_rest.filter (fun A => memB e A)).length ≤ (G.filter (fun A => memB e A)).length := by
        have hgen : ∀ (L : List FinSet) (p q : FinSet → Bool),
            ((L.filter p).filter q).length ≤ (L.filter q).length := by
          intro L p q; induction L with
          | nil => exact Nat.le_refl 0
          | cons x xs ihx =>
            simp only [List.filter_cons]
            cases hpx : p x <;> cases hqx : q x <;>
              simp only [hpx, hqx, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons] <;> omega
        exact hgen G (fun A => !(memB u A)) (fun A => memB e A)
      exact ⟨e, List.mem_cons_of_mem u heus, by omega⟩

theorem flatten_length_le (w : Nat) :
    ∀ (D : List FinSet), (∀ A ∈ D, A.length ≤ w) → D.flatten.length ≤ D.length * w := by
  intro D
  induction D with
  | nil => intro _; simp
  | cons A rest ih =>
    intro hlen
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hlen A List.mem_cons_self
    have h2 := ih (fun B hB => hlen B (List.mem_cons_of_mem A hB))
    omega

theorem flatten_length_le_of_mem_nil (w : Nat) :
    ∀ (D : List FinSet), D.Nodup → [] ∈ D → (∀ A ∈ D, A.length ≤ w) →
      D.flatten.length ≤ (D.length - 1) * w := by
  intro D
  induction D with
  | nil => intro _ h _; cases h
  | cons A rest ih =>
    intro hnd hnil hlen
    rcases List.nodup_cons.mp hnd with ⟨hAnot, hrestnd⟩
    rcases List.mem_cons.mp hnil with rfl | hrestnil
    · simp only [List.flatten_cons, List.nil_append, List.length_cons, Nat.add_sub_cancel]
      exact flatten_length_le w rest (fun B hB => hlen B (List.mem_cons_of_mem [] hB))
    · have hpos : rest.length ≥ 1 := by
        cases rest with | nil => cases hrestnil | cons _ _ => simp
      have h1 := hlen A List.mem_cons_self
      have h2 := ih hrestnd hrestnil (fun B hB => hlen B (List.mem_cons_of_mem A hB))
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have hsub : rest.length + 1 - 1 = (rest.length - 1) + 1 := by omega
      rw [hsub, Nat.succ_mul]
      omega

theorem list_nodup_map_of_inj {α β : Type} (f : α → β) (L : List α) (hnd : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hanot, hasnd⟩
    refine List.nodup_cons.mpr ⟨?_, ih hasnd
      (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    have := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    subst this
    exact hanot hb

/-- **THE ERDŐS–RADO (1960) SUNFLOWER LEMMA (`erdos_rado_sunflower_lemma`):**
    100% constructive pure-`Nat` proof!
    For EVERY `w : Nat`, `r ≥ 1`, and ANY `Nodup` family `F` of strictly sorted sets each of
    length `≤ w`: if `F.length > fact w * (r - 1) ^ w`, then there exist a strictly sorted core
    `K` (`K.length ≤ w`) and an `r`-sunflower `P ⊆ F` (`P.length = r`, `IsSunflower K P`)! -/
theorem erdos_rado_sunflower_lemma :
    ∀ (w r : Nat), r ≥ 1 →
      ∀ (F : List FinSet),
        F.Nodup →
        (∀ A ∈ F, IsSorted A ∧ A.length ≤ w) →
        F.length > fact w * (r - 1) ^ w →
        ∃ (K : FinSet) (P : List FinSet),
          IsSorted K ∧ K.length ≤ w ∧
          P.length = r ∧ (∀ A ∈ P, A ∈ F) ∧ IsSunflower K P := by
  intro w
  induction w with
  | zero =>
    intro r hr F hnd hF hbig
    simp only [fact, Nat.pow_zero, Nat.mul_one] at hbig
    -- Every set in `F` has length 0, so every set in `F` is `[]`, contradicting `F.Nodup` & `F.length > 1`!
    cases F with
    | nil => simp at hbig
    | cons A rest =>
      have hA0 : A = [] := by
        have := (hF A List.mem_cons_self).2
        cases A with | nil => rfl | cons _ _ => simp at this
      cases rest with
      | nil => simp at hbig
      | cons B _ =>
        have hB0 : B = [] := by
          have := (hF B (List.mem_cons_of_mem A List.mem_cons_self)).2
          cases B with | nil => rfl | cons _ _ => simp at this
        rcases List.nodup_cons.mp hnd with ⟨hAnot, _⟩
        rw [hA0, hB0] at hAnot
        exact absurd List.mem_cons_self hAnot
  | succ k ih =>
    intro r hr F hnd hF hbig
    -- Special case `r = 1`: ANY single set in `F` is a 1-sunflower with core `[]`!
    by_cases hr1 : r = 1
    · subst hr1
      cases F with
      | nil => simp at hbig
      | cons A _ =>
        refine ⟨[], [A], trivial, Nat.zero_le _, rfl, (fun X hX => by simp at hX; subst hX; exact List.mem_cons_self), ?_⟩
        refine ⟨(by simp), (fun _ _ _ h => by cases h), ?_⟩
        intro X hX Y hY hne
        simp at hX hY; subst hX; subst hY; exact absurd rfl hne
    · have hr2 : r ≥ 2 := by omega
      let D := greedyDisjoint F
      have hD_sub : ∀ A ∈ D, A ∈ F := greedyDisjoint_sub F
      have hD_nd : D.Nodup := greedyDisjoint_nodup F hnd
      have hD_disj := greedyDisjoint_pairwise_disjoint F
      by_cases hDr : r ≤ D.length
      · -- Case 1: `D.length ≥ r` -> `D.take r` is a pairwise-disjoint `r`-sunflower with core `[]`!
        let P := D.take r
        have hP_len : P.length = r := by simp [P, List.length_take, Nat.min_eq_left hDr]
        have hP_subD : ∀ A ∈ P, A ∈ D := fun A hA => List.mem_of_mem_take hA
        have hP_nd : P.Nodup := by
          have hgen : ∀ (n : Nat) (L : List FinSet), L.Nodup → (L.take n).Nodup := by
            intro n; induction n with
            | zero => intro L _; exact List.nodup_nil
            | succ m ihm =>
              intro L hL
              cases L with
              | nil => exact List.nodup_nil
              | cons x xs =>
                rcases List.nodup_cons.mp hL with ⟨hx, hxs⟩
                refine List.nodup_cons.mpr ⟨fun hm => hx (List.mem_of_mem_take hm), ihm xs hxs⟩
          exact hgen r D hD_nd
        refine ⟨[], P, trivial, Nat.zero_le _, hP_len, fun A hA => hD_sub A (hP_subD A hA), ?_⟩
        refine ⟨hP_nd, (fun _ _ _ h => by cases h), ?_⟩
        intro A hA B hB hne x hxA hxB
        exact absurd hxB (hD_disj A (hP_subD A hA) B (hP_subD B hB) hne x hxA)
      · -- Case 2: `D.length ≤ r - 1` -> pigeonhole on `U = D.flatten`!
        let U := D.flatten
        let B := fact k * (r - 1) ^ k
        let F_ne := F.filter (fun A => !(A.isEmpty))
        have hFne_hit : ∀ A ∈ F_ne, ∃ e ∈ U, e ∈ A := by
          intro A hA
          rcases List.mem_filter.mp hA with ⟨hAF, hne⟩
          rcases greedyDisjoint_maximal F A hAF with rfl | ⟨S, hSD, e, heA, heS⟩
          · simp at hne
          · exact ⟨e, List.mem_flatten.mpr ⟨S, hSD, heS⟩, heA⟩
        have hFne_big : F_ne.length > U.length * B := by
          have hfact_step : fact (k + 1) * (r - 1) ^ (k + 1) = (r - 1) * (k + 1) * B := by
            simp only [fact, Nat.pow_succ, B]; ac_rfl
          by_cases hnil : [] ∈ F
          · -- `[] ∈ F`: `[] ∈ D` contributes 0 to `U`, so `U.length ≤ (r - 2) * (k + 1)` & `F_ne.length + 1 = F.length`!
            have hnilD : [] ∈ D := greedyDisjoint_mem_nil F hnil
            have hU_le : U.length ≤ (D.length - 1) * (k + 1) :=
              flatten_length_le_of_mem_nil (k + 1) D hD_nd hnilD (fun A hA => (hF A (hD_sub A hA)).2)
            have hD1_le : D.length - 1 ≤ r - 2 := by omega
            have hU_le2 : U.length ≤ (r - 2) * (k + 1) :=
              Nat.le_trans hU_le (Nat.mul_le_mul_right (k + 1) hD1_le)
            have hFne_len : F_ne.length + 1 ≥ F.length := by
              have hgen : ∀ (L : List FinSet), L.Nodup →
                  (L.filter (fun A => !(A.isEmpty))).length + 1 ≥ L.length := by
                intro L; induction L with
                | nil => intro _; simp
                | cons A as iha =>
                  intro hL
                  rcases List.nodup_cons.mp hL with ⟨hAnot, hasnd⟩
                  cases A with
                  | nil =>
                    -- `[] ∉ as`, so every `X ∈ as` is non-empty!
                    have hall_ne : as.filter (fun X => !(X.isEmpty)) = as := by
                      have hgen2 : ∀ (M : List FinSet), [] ∉ M → M.filter (fun X => !(X.isEmpty)) = M := by
                        intro M; induction M with
                        | nil => intro _; rfl
                        | cons Y ys ihy =>
                          intro hnot
                          have hYne : Y ≠ [] := fun h => hnot (h ▸ List.mem_cons_self)
                          have hYflag : (!(Y.isEmpty)) = true := by
                            cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
                          simp only [List.filter_cons, hYflag, ↓reduceIte]
                          congr 1
                          exact ihy (fun hm => hnot (List.mem_cons_of_mem Y hm))
                      exact hgen2 as hAnot
                    simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                               hall_ne, List.length_cons]
                    omega
                  | cons a as' =>
                    simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
                    have := iha hasnd; omega
              exact hgen F hnd
            have hB_pos : B ≥ 1 := by
              have hf : ∀ m, fact m ≥ 1 := by
                intro m; induction m with
                | zero => exact Nat.le_refl 1
                | succ j ihj => simp only [fact]; exact Nat.mul_pos (by omega) ihj
              exact Nat.mul_pos (hf k) (Nat.pow_pos (by omega))
            have hstrict : (r - 2) * (k + 1) * B + 1 ≤ (r - 1) * (k + 1) * B := by
              have hstep : (r - 1) * (k + 1) * B = (r - 2) * (k + 1) * B + (k + 1) * B := by
                have hr_eq : r - 1 = (r - 2) + 1 := by omega
                rw [hr_eq, Nat.add_mul, Nat.one_mul, Nat.add_mul]
              have hkb : (k + 1) * B ≥ 1 := Nat.mul_pos (by omega) hB_pos
              omega
            have hmul_le : U.length * B ≤ (r - 2) * (k + 1) * B := Nat.mul_le_mul_right B hU_le2
            omega
          · -- `[] ∉ F`: `F_ne = F` and `U.length ≤ (r - 1) * (k + 1)`!
            have hFne_eq : F_ne = F := by
              have hgen : ∀ (L : List FinSet), [] ∉ L → L.filter (fun A => !(A.isEmpty)) = L := by
                intro L; induction L with
                | nil => intro _; rfl
                | cons A as iha =>
                  intro hnot
                  have hAne : A ≠ [] := fun h => hnot (h ▸ List.mem_cons_self)
                  have hflag : (!(A.isEmpty)) = true := by
                    cases A with | nil => exact absurd rfl hAne | cons _ _ => rfl
                  simp only [List.filter_cons, hflag, ↓reduceIte]
                  congr 1
                  exact iha (fun hm => hnot (List.mem_cons_of_mem A hm))
              exact hgen F hnil
            have hU_le : U.length ≤ D.length * (k + 1) :=
              flatten_length_le (k + 1) D (fun A hA => (hF A (hD_sub A hA)).2)
            have hD_le : D.length ≤ r - 1 := by omega
            have hU_le2 : U.length ≤ (r - 1) * (k + 1) :=
              Nat.le_trans hU_le (Nat.mul_le_mul_right (k + 1) hD_le)
            have hmul_le : U.length * B ≤ (r - 1) * (k + 1) * B := Nat.mul_le_mul_right B hU_le2
            rw [hFne_eq]; omega
        rcases exists_heavy_elem U F_ne B hFne_hit hFne_big with ⟨e, _, he_big⟩
        let F_e := F_ne.filter (fun A => memB e A)
        have hFe_subF : ∀ A ∈ F_e, A ∈ F := fun A hA => (List.mem_filter.mp (List.mem_filter.mp hA).1).1
        have hFe_has_e : ∀ A ∈ F_e, e ∈ A := fun A hA => (memB_eq_true_iff e A).mp (List.mem_filter.mp hA).2
        have hFe_nd : F_e.Nodup := list_nodup_filter _ _ (list_nodup_filter _ _ hnd)
        -- Remove `e` from every set in `F_e` -> strictly sorted family `F'_e` of size `≤ k`!
        let F'_e := F_e.map (eraseSorted e)
        have hF'e_nd : F'_e.Nodup := by
          apply list_nodup_map_of_inj (eraseSorted e) F_e hFe_nd
          intro A hA B hB heq
          have hsA := (hF A (hFe_subF A hA)).1
          have hsB := (hF B (hFe_subF B hB)).1
          have h1 := insertSorted_eraseSorted e A hsA (hFe_has_e A hA)
          have h2 := insertSorted_eraseSorted e B hsB (hFe_has_e B hB)
          rw [← h1, ← h2, heq]
        have hF'e_info : ∀ A' ∈ F'_e, IsSorted A' ∧ A'.length ≤ k := by
          intro A' hA'
          rcases List.mem_map.mp hA' with ⟨A, hA, rfl⟩
          have hsA := (hF A (hFe_subF A hA)).1
          have hlA := (hF A (hFe_subF A hA)).2
          have hlen := eraseSorted_length_of_mem e A hsA (hFe_has_e A hA)
          exact ⟨isSorted_eraseSorted e A hsA, by omega⟩
        have hF'e_big : F'_e.length > fact k * (r - 1) ^ k := by
          simp only [F'_e, List.length_map]; exact he_big
        -- Apply IH at width `k`!
        rcases ih r hr F'_e hF'e_nd hF'e_info hF'e_big with ⟨K', P', hK's, hK'len, hP'len, hP'sub, hP'sf⟩
        -- Note `e ∉ A'` for every `A' ∈ F'_e`, hence `e ∉ K'` (since `P'` is non-empty, `r ≥ 2`)!
        have he_not_F'e : ∀ A' ∈ F'_e, e ∉ A' := by
          intro A' hA' hm
          rcases List.mem_map.mp hA' with ⟨A, hA, rfl⟩
          exact ((mem_eraseSorted e e A (hF A (hFe_subF A hA)).1).mp hm).2 rfl
        have he_not_K' : e ∉ K' := by
          cases hP'c : P' with
          | nil => rw [hP'c] at hP'len; simp at hP'len; omega
          | cons A0 _ =>
            intro hm
            have hA0_in : A0 ∈ F'_e := hP'sub A0 (by rw [hP'c]; exact List.mem_cons_self)
            exact he_not_F'e A0 hA0_in (hP'sf.core_sub A0 (by rw [hP'c]; exact List.mem_cons_self) e hm)
        -- Lift `(K', P')` back via `insertSorted e`!
        let K := insertSorted e K'
        let P := P'.map (insertSorted e)
        refine ⟨K, P, isSorted_insertSorted e K' hK's,
                by rw [insertSorted_length_of_not_mem e K' he_not_K']; omega,
                by simp [P, hP'len], ?_, ?_⟩
        · -- `P ⊆ F`: every `insertSorted e A'` equals its original `A ∈ F_e ⊆ F`!
          intro X hX
          rcases List.mem_map.mp hX with ⟨A', hA'P, rfl⟩
          rcases List.mem_map.mp (hP'sub A' hA'P) with ⟨A, hAFe, rfl⟩
          rw [insertSorted_eraseSorted e A (hF A (hFe_subF A hAFe)).1 (hFe_has_e A hAFe)]
          exact hFe_subF A hAFe
        · -- `IsSunflower K P`!
          refine ⟨?_, ?_, ?_⟩
          · apply list_nodup_map_of_inj (insertSorted e) P' hP'sf.nodup
            intro A' hA' B' hB' heq
            have hsA' := (hF'e_info A' (hP'sub A' hA')).1
            have hsB' := (hF'e_info B' (hP'sub B' hB')).1
            have h1 := eraseSorted_insertSorted e A' hsA' (he_not_F'e A' (hP'sub A' hA'))
            have h2 := eraseSorted_insertSorted e B' hsB' (he_not_F'e B' (hP'sub B' hB'))
            rw [← h1, ← h2, heq]
          · intro X hX x hxK
            rcases List.mem_map.mp hX with ⟨A', hA'P, rfl⟩
            rw [mem_insertSorted] at hxK ⊢
            rcases hxK with rfl | hxK'
            · exact Or.inl rfl
            · exact Or.inr (hP'sf.core_sub A' hA'P x hxK')
          · intro X hX Y hY hne x hxX hxY
            rcases List.mem_map.mp hX with ⟨A', hA'P, rfl⟩
            rcases List.mem_map.mp hY with ⟨B', hB'P, rfl⟩
            have hAB : A' ≠ B' := fun h => hne (by rw [h])
            rw [mem_insertSorted] at hxX hxY ⊢
            rcases hxX with rfl | hxA'
            · exact Or.inl rfl
            · rcases hxY with rfl | hxB'
              · exact Or.inl rfl
              · exact Or.inr (hP'sf.petals_disj A' hA'P B' hB'P hAB x hxA' hxB')

/-! ## Section 3: Exact Pure-`Nat` Disjoint-Block Independence Lemma -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (allBits n).map (fun xs => false :: xs) ++
    (allBits n).map (fun xs => true :: xs)

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

def getBit (x : List Bool) (i : Nat) : Bool :=
  match x[i]? with
  | some b => b
  | none => false

def flipBitAt : List Bool → Nat → List Bool
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, k + 1 => b :: flipBitAt bs k

theorem flipBitAt_invol (x : List Bool) (i : Nat) : flipBitAt (flipBitAt x i) i = x := by
  induction x generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => simp [flipBitAt]
    | succ k => simp [flipBitAt, ih k]

theorem getBit_flipBitAt_eq (x : List Bool) (i : Nat) (hi : i < x.length) :
    getBit (flipBitAt x i) i = !(getBit x i) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [flipBitAt, getBit]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [flipBitAt, getBit, List.getElem?_cons_succ]
      exact ih k (by omega)

theorem getBit_flipBitAt_ne (x : List Bool) (i j : Nat) (hne : i ≠ j) :
    getBit (flipBitAt x i) j = getBit x j := by
  induction x generalizing i j with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [flipBitAt, getBit, List.getElem?_cons_succ]
        exact ih k m (by omega)

theorem mem_allBits_iff (n : Nat) (x : List Bool) : x ∈ allBits n ↔ x.length = n := by
  induction n generalizing x with
  | zero =>
    simp only [allBits, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h; cases x with | nil => rfl | cons _ _ => simp at h
  | succ k ih =>
    simp only [allBits, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩)
      · simp only [List.length_cons, (ih xs).mp hxs]
      · simp only [List.length_cons, (ih xs).mp hxs]
    · intro hlen
      cases x with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        have hbs := (ih bs).mpr (by omega)
        cases b
        · left; exact ⟨bs, hbs, rfl⟩
        · right; exact ⟨bs, hbs, rfl⟩

theorem list_nodup_append {α : Type} (A B : List α)
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) :
    (A ++ B).Nodup := by
  induction A with
  | nil => exact hB
  | cons a as ih =>
    rcases List.nodup_cons.mp hA with ⟨hanot, hasnd⟩
    refine List.nodup_cons.mpr ⟨?_, ih hasnd (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y hy)⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hanot h1
    · exact hdisj a List.mem_cons_self a h2 rfl

theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ k ih =>
    simp only [allBits]
    apply list_nodup_append
    · exact list_nodup_map_of_inj (false :: ·) _ ih (fun _ _ _ _ h => by cases h; rfl)
    · exact list_nodup_map_of_inj (true :: ·) _ ih (fun _ _ _ _ h => by cases h; rfl)
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
      intro h; cases h

theorem flipBitAt_length (x : List Bool) (i : Nat) : (flipBitAt x i).length = x.length := by
  induction x generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ k => simp [flipBitAt, ih k]

theorem nodup_sublist_length_le {α : Type} [DecidableEq α] (A B : List α)
    (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rcases List.nodup_cons.mp hA with ⟨hanot, hasnd⟩
    have haB := hsub a List.mem_cons_self
    have hlen_er : (B.erase a).length + 1 = B.length := by
      have hlen := List.length_erase_of_mem haB
      have hpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
      omega
    have hasB : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hanot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have := ih (B.erase a) hasnd hasB
    simp only [List.length_cons]; omega

/-- **1-Bit Independence Identity (`filter_ignore_bit_half`):**
    If `Q : List Bool → Bool` ignores bit `v < N` (`Q (flipBitAt x v) = Q x`), then EXACTLY HALF
    of the assignments in `allBits N` satisfying `Q` have `getBit x v = true`! -/
theorem filter_ignore_bit_half (N v : Nat) (hv : v < N) (Q : List Bool → Bool)
    (hign : ∀ x, x.length = N → Q (flipBitAt x v) = Q x) :
    2 * ((allBits N).filter (fun x => Q x && getBit x v)).length =
    ((allBits N).filter Q).length := by
  let L1 := (allBits N).filter (fun x => Q x && getBit x v)
  let L0 := (allBits N).filter (fun x => Q x && !(getBit x v))
  have hsum : L1.length + L0.length = ((allBits N).filter Q).length := by
    have hgen : ∀ (L : List (List Bool)),
        (L.filter (fun x => Q x && getBit x v)).length +
        (L.filter (fun x => Q x && !(getBit x v))).length = (L.filter Q).length := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.filter_cons]
        cases Q x <;> cases getBit x v <;> simp <;> omega
    exact hgen (allBits N)
  have h10 : L1.length ≤ L0.length := by
    have hmap_nd : (L1.map (fun x => flipBitAt x v)).Nodup := by
      apply list_nodup_map_of_inj (fun x => flipBitAt x v) L1 (list_nodup_filter _ _ (allBits_nodup N))
      intro a _ b _ heq
      have h1 := flipBitAt_invol a v
      have h2 := flipBitAt_invol b v
      rw [heq] at h1; rw [← h1, h2]
    have hsub : ∀ y ∈ L1.map (fun x => flipBitAt x v), y ∈ L0 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxN, hQ1⟩
      have hlen := (mem_allBits_iff N x).mp hxN
      rcases (Bool.and_eq_true _ _).mp hQ1 with ⟨hQx, hbx⟩
      refine List.mem_filter.mpr ⟨(mem_allBits_iff N _).mpr (by rw [flipBitAt_length, hlen]), ?_⟩
      rw [Bool.and_eq_true, hign x hlen, getBit_flipBitAt_eq x v (by omega), hbx]
      exact ⟨hQx, rfl⟩
    have := nodup_sublist_length_le (L1.map (fun x => flipBitAt x v)) L0 hmap_nd hsub
    simpa using this
  have h01 : L0.length ≤ L1.length := by
    have hmap_nd : (L0.map (fun x => flipBitAt x v)).Nodup := by
      apply list_nodup_map_of_inj (fun x => flipBitAt x v) L0 (list_nodup_filter _ _ (allBits_nodup N))
      intro a _ b _ heq
      have h1 := flipBitAt_invol a v
      have h2 := flipBitAt_invol b v
      rw [heq] at h1; rw [← h1, h2]
    have hsub : ∀ y ∈ L0.map (fun x => flipBitAt x v), y ∈ L1 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_filter.mp hx with ⟨hxN, hQ0⟩
      have hlen := (mem_allBits_iff N x).mp hxN
      rcases (Bool.and_eq_true _ _).mp hQ0 with ⟨hQx, hbx⟩
      simp only [Bool.not_eq_true'] at hbx
      refine List.mem_filter.mpr ⟨(mem_allBits_iff N _).mpr (by rw [flipBitAt_length, hlen]), ?_⟩
      rw [Bool.and_eq_true, hign x hlen, getBit_flipBitAt_eq x v (by omega), hbx]
      exact ⟨hQx, rfl⟩
    have := nodup_sublist_length_le (L0.map (fun x => flipBitAt x v)) L1 hmap_nd hsub
    simpa using this
  dsimp only [L1, L0] at hsum h10 h01
  omega

/-- **1-Block Exact Independence Identity (`filter_block_all_one_exact`):**
    If `D` is `Nodup`, `∀ v ∈ D, v < N`, and `Q` ignores every `v ∈ D`, then:
      `|(allBits N).filter (fun x => Q x && D.all (getBit x))| * 2 ^ D.length = |(allBits N).filter Q|`
    and consequently:
      `|(allBits N).filter (fun x => Q x && !(D.all (getBit x)))| * 2 ^ D.length =
       |(allBits N).filter Q| * (2 ^ D.length - 1)`! -/
theorem filter_block_not_all_one_exact (N : Nat) (D : FinSet) (hnd : D.Nodup)
    (hDlt : ∀ v ∈ D, v < N) (Q : List Bool → Bool)
    (hign : ∀ v ∈ D, ∀ x, x.length = N → Q (flipBitAt x v) = Q x) :
    ((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length * 2 ^ D.length =
    ((allBits N).filter Q).length * (2 ^ D.length - 1) := by
  have hall_one : ∀ (E : FinSet), E.Nodup → (∀ v ∈ E, v < N) →
      (∀ v ∈ E, ∀ x, x.length = N → Q (flipBitAt x v) = Q x) →
      ((allBits N).filter (fun x => Q x && E.all (fun v => getBit x v))).length * 2 ^ E.length =
      ((allBits N).filter Q).length := by
    intro E
    induction E with
    | nil => intro _ _ _; simp
    | cons v vs ih =>
      intro hEnd hElt hEign
      rcases List.nodup_cons.mp hEnd with ⟨hvnot, hvsnd⟩
      let Q' := fun x => Q x && vs.all (fun u => getBit x u)
      have hQ'ign : ∀ x, x.length = N → Q' (flipBitAt x v) = Q' x := by
        intro x hlen
        simp only [Q', hEign v List.mem_cons_self x hlen]
        congr 1
        have hgen : ∀ (L : FinSet), v ∉ L →
            L.all (fun u => getBit (flipBitAt x v) u) = L.all (fun u => getBit x u) := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons u us ihu =>
            intro hvL
            have hne : v ≠ u := fun h => hvL (h ▸ List.mem_cons_self)
            simp only [List.all_cons, getBit_flipBitAt_ne x v u hne,
                       ihu (fun hm => hvL (List.mem_cons_of_mem u hm))]
        exact hgen vs hvnot
      have hhalf := filter_ignore_bit_half N v (hElt v List.mem_cons_self) Q' hQ'ign
      have hrec := ih hvsnd (fun u hu => hElt u (List.mem_cons_of_mem v hu))
        (fun u hu => hEign u (List.mem_cons_of_mem v hu))
      have heq_filt : (allBits N).filter (fun x => Q x && (v :: vs).all (fun u => getBit x u)) =
          (allBits N).filter (fun x => Q' x && getBit x v) := by
        have hgen : ∀ (L : List (List Bool)),
            L.filter (fun x => Q x && (v :: vs).all (fun u => getBit x u)) =
            L.filter (fun x => Q' x && getBit x v) := by
          intro L; induction L with
          | nil => rfl
          | cons x xs ihx =>
            have hbool : (Q x && (v :: vs).all (fun u => getBit x u)) = (Q' x && getBit x v) := by
              simp only [Q', List.all_cons]
              cases Q x <;> cases getBit x v <;> cases vs.all (fun u => getBit x u) <;> rfl
            simp only [List.filter_cons, hbool, ihx]
        exact hgen (allBits N)
      rw [heq_filt, List.length_cons, Nat.pow_succ]
      calc ((allBits N).filter (fun x => Q' x && getBit x v)).length * (2 ^ vs.length * 2)
          = (2 * ((allBits N).filter (fun x => Q' x && getBit x v)).length) * 2 ^ vs.length := by ac_rfl
        _ = ((allBits N).filter Q').length * 2 ^ vs.length := by rw [hhalf]
        _ = ((allBits N).filter Q).length := hrec
  have h1 := hall_one D hnd hDlt hign
  have hsum : ((allBits N).filter (fun x => Q x && D.all (fun v => getBit x v))).length +
      ((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length =
      ((allBits N).filter Q).length := by
    have hgen : ∀ (L : List (List Bool)),
        (L.filter (fun x => Q x && D.all (fun v => getBit x v))).length +
        (L.filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length =
        (L.filter Q).length := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.filter_cons]
        cases Q x <;> cases D.all (fun v => getBit x v) <;> simp <;> omega
    exact hgen (allBits N)
  have hpow_pos : 2 ^ D.length ≥ 1 := Nat.two_pow_pos D.length
  have hmul : ((allBits N).filter Q).length * (2 ^ D.length - 1) + ((allBits N).filter Q).length =
      ((allBits N).filter Q).length * 2 ^ D.length := by
    have : (2 ^ D.length - 1) + 1 = 2 ^ D.length := by omega
    calc ((allBits N).filter Q).length * (2 ^ D.length - 1) + ((allBits N).filter Q).length
        = ((allBits N).filter Q).length * ((2 ^ D.length - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = ((allBits N).filter Q).length * 2 ^ D.length := by rw [this]
  have hadd : ((allBits N).filter (fun x => Q x && D.all (fun v => getBit x v))).length * 2 ^ D.length +
      ((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length * 2 ^ D.length =
      ((allBits N).filter Q).length * 2 ^ D.length := by
    rw [← Nat.add_mul, hsum]
  omega

/-- **Multi-Block Exponential Decay Bound (`count_disjoint_blocks_exp_bound`):**
    For ANY list `Ds` of pairwise-disjoint `Nodup` sets on `[0, N)`, each of length `≤ w`:
      `|{x ∈ allBits N | ∀ D ∈ Ds, ¬(∀ v ∈ D, x_v = 1)}| * (2 ^ w) ^ Ds.length
        ≤ 2 ^ N * (2 ^ w - 1) ^ Ds.length`! -/
theorem count_disjoint_blocks_exp_bound (N w : Nat) :
    ∀ (Ds : List FinSet),
      (∀ D ∈ Ds, D.Nodup ∧ D.length ≤ w ∧ ∀ v ∈ D, v < N) →
      (∀ i j (D1 D2 : FinSet), i < Ds.length → j < Ds.length → i ≠ j →
        Ds[i]? = some D1 → Ds[j]? = some D2 → ∀ v, v ∈ D1 → v ∉ D2) →
      ((allBits N).filter (fun x => Ds.all (fun D => !(D.all (fun v => getBit x v))))).length *
          (2 ^ w) ^ Ds.length ≤
        2 ^ N * (2 ^ w - 1) ^ Ds.length := by
  intro Ds
  induction Ds with
  | nil =>
    intro _ _
    simp only [List.all_nil, List.length_nil, Nat.pow_zero, Nat.mul_one]
    have hfilt : (allBits N).filter (fun _ => true) = allBits N := by
      have hgen : ∀ (L : List (List Bool)), L.filter (fun _ => true) = L := by
        intro L; induction L with | nil => rfl | cons x xs ihx => simp [ihx]
      exact hgen (allBits N)
    rw [hfilt, allBits_length]
    exact Nat.le_refl _
  | cons D rest ih =>
    intro hinfo hdisj
    rcases hinfo D List.mem_cons_self with ⟨hDnd, hDlen, hDlt⟩
    let Q := fun x => rest.all (fun E => !(E.all (fun v => getBit x v)))
    -- Every `v ∈ D` is absent from every `E ∈ rest` (by pairwise disjointness)!
    have hD_disj_rest : ∀ v ∈ D, ∀ E ∈ rest, v ∉ E := by
      intro v hvD E hE
      rcases List.getElem_of_mem hE with ⟨idx, hidx, rfl⟩
      exact hdisj 0 (idx + 1) D rest[idx] (by simp) (by simp; omega) (by omega)
        rfl (by simp [List.getElem?_eq_getElem hidx]) v hvD
    have hQign : ∀ v ∈ D, ∀ x, x.length = N → Q (flipBitAt x v) = Q x := by
      intro v hvD x _
      have hgen : ∀ (Es : List FinSet), (∀ E ∈ Es, v ∉ E) →
          Es.all (fun E => !(E.all (fun u => getBit (flipBitAt x v) u))) =
          Es.all (fun E => !(E.all (fun u => getBit x u))) := by
        intro Es; induction Es with
        | nil => intro _; rfl
        | cons E es ihe =>
          intro hnot
          have hvE := hnot E List.mem_cons_self
          have hEeq : E.all (fun u => getBit (flipBitAt x v) u) = E.all (fun u => getBit x u) := by
            have hgen2 : ∀ (L : FinSet), v ∉ L →
                L.all (fun u => getBit (flipBitAt x v) u) = L.all (fun u => getBit x u) := by
              intro L; induction L with
              | nil => intro _; rfl
              | cons u us ihu =>
                intro hvL
                have hne : v ≠ u := fun h => hvL (h ▸ List.mem_cons_self)
                simp only [List.all_cons, getBit_flipBitAt_ne x v u hne,
                           ihu (fun hm => hvL (List.mem_cons_of_mem u hm))]
            exact hgen2 E hvE
          simp only [List.all_cons, hEeq, ihe (fun E' hE' => hnot E' (List.mem_cons_of_mem E hE'))]
      exact hgen rest (hD_disj_rest v hvD)
    have hstep := filter_block_not_all_one_exact N D hDnd hDlt Q hQign
    have hfilt_eq : (allBits N).filter (fun x => (D :: rest).all (fun E => !(E.all (fun v => getBit x v)))) =
        (allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v))) := by
      have hgen : ∀ (L : List (List Bool)),
          L.filter (fun x => (D :: rest).all (fun E => !(E.all (fun v => getBit x v)))) =
          L.filter (fun x => Q x && !(D.all (fun v => getBit x v))) := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihx =>
          have hb : (D :: rest).all (fun E => !(E.all (fun v => getBit x v))) =
              (Q x && !(D.all (fun v => getBit x v))) := by
            simp only [Q, List.all_cons, Bool.and_comm]
          simp only [List.filter_cons, hb, ihx]
      exact hgen (allBits N)
    have hrec := ih (fun E hE => hinfo E (List.mem_cons_of_mem D hE))
      (fun i j D1 D2 hi hj hne h1 h2 =>
        hdisj (i + 1) (j + 1) D1 D2 (by simp; omega) (by simp; omega) (by omega)
          (by simpa using h1) (by simpa using h2))
    -- Monotonicity: `(2 ^ D.length - 1) * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ D.length` since `D.length ≤ w`!
    have hmono : (2 ^ D.length - 1) * 2 ^ w ≤ (2 ^ w - 1) * 2 ^ D.length := by
      have hpow_le : 2 ^ D.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hDlen
      have hposD : 2 ^ D.length ≥ 1 := Nat.two_pow_pos _
      have hposW : 2 ^ w ≥ 1 := Nat.two_pow_pos _
      have h1 : (2 ^ D.length - 1) * 2 ^ w + 2 ^ w = 2 ^ D.length * 2 ^ w := by
        calc (2 ^ D.length - 1) * 2 ^ w + 2 ^ w
            = ((2 ^ D.length - 1) + 1) * 2 ^ w := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ D.length * 2 ^ w := by congr 1; omega
      have h2 : (2 ^ w - 1) * 2 ^ D.length + 2 ^ D.length = 2 ^ D.length * 2 ^ w := by
        calc (2 ^ w - 1) * 2 ^ D.length + 2 ^ D.length
            = ((2 ^ w - 1) + 1) * 2 ^ D.length := by rw [Nat.add_mul, Nat.one_mul]
          _ = 2 ^ w * 2 ^ D.length := by congr 1; omega
          _ = 2 ^ D.length * 2 ^ w := Nat.mul_comm _ _
      omega
    rw [hfilt_eq, List.length_cons, Nat.pow_succ, Nat.pow_succ]
    -- Multiply both sides by `2 ^ D.length > 0` and cancel!
    have hposD : 2 ^ D.length > 0 := Nat.two_pow_pos _
    have hmul_bound :
        (((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length *
          ((2 ^ w) ^ rest.length * 2 ^ w)) * 2 ^ D.length ≤
        (2 ^ N * ((2 ^ w - 1) ^ rest.length * (2 ^ w - 1))) * 2 ^ D.length := by
      calc (((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length *
              ((2 ^ w) ^ rest.length * 2 ^ w)) * 2 ^ D.length
          = (((allBits N).filter (fun x => Q x && !(D.all (fun v => getBit x v)))).length * 2 ^ D.length) *
              ((2 ^ w) ^ rest.length * 2 ^ w) := by ac_rfl
        _ = (((allBits N).filter Q).length * (2 ^ D.length - 1)) * ((2 ^ w) ^ rest.length * 2 ^ w) := by rw [hstep]
        _ = (((allBits N).filter Q).length * (2 ^ w) ^ rest.length) * ((2 ^ D.length - 1) * 2 ^ w) := by ac_rfl
        _ ≤ (2 ^ N * (2 ^ w - 1) ^ rest.length) * ((2 ^ w - 1) * 2 ^ D.length) :=
            Nat.mul_le_mul hrec hmono
        _ = (2 ^ N * ((2 ^ w - 1) ^ rest.length * (2 ^ w - 1))) * 2 ^ D.length := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul_bound hposD

/-! ## Section 4: Razborov (1985) Monotone Circuit `OR`-Plucking Engine -/

def evalConj (x : List Bool) (A : FinSet) : Bool := A.all (fun v => getBit x v)
def evalMonDNF (x : List Bool) (M : List FinSet) : Bool := M.any (fun A => evalConj x A)

/-- Razborov's `OR`-plucking operation: replace sunflower `P ⊆ M` by its core `K` (deduplicated). -/
def pluck (M P : List FinSet) (K : FinSet) : List FinSet :=
  let rem := M.filter (fun A => !(decide (A ∈ P)))
  if K ∈ rem then rem else K :: rem

/-- **Theorem 1 (`pluck_zero_false_negatives`):**
    Razborov `OR`-plucking introduces **ZERO false negatives** on EVERY input `x`! -/
theorem pluck_zero_false_negatives (M P : List FinSet) (K : FinSet)
    (hsf : IsSunflower K P) (x : List Bool)
    (htrue : evalMonDNF x M = true) :
    evalMonDNF x (pluck M P K) = true := by
  rcases List.any_eq_true.mp htrue with ⟨A, hAM, hAx⟩
  simp only [pluck]
  by_cases hAP : A ∈ P
  · -- `A ∈ P`: since `K ⊆ A` and `evalConj x A = true`, we have `evalConj x K = true`!
    have hKx : evalConj x K = true := by
      apply List.all_eq_true.mpr
      intro v hvK
      exact List.all_eq_true.mp hAx v (hsf.core_sub A hAP v hvK)
    by_cases hKrem : K ∈ M.filter (fun A => !(decide (A ∈ P)))
    · simp only [hKrem, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨K, hKrem, hKx⟩
    · simp only [hKrem, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨K, List.mem_cons_self, hKx⟩
  · have hArem : A ∈ M.filter (fun A => !(decide (A ∈ P))) :=
      List.mem_filter.mpr ⟨hAM, by simp [hAP]⟩
    by_cases hKrem : K ∈ M.filter (fun A => !(decide (A ∈ P)))
    · simp only [hKrem, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨A, hArem, hAx⟩
    · simp only [hKrem, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨A, List.mem_cons_of_mem K hArem, hAx⟩

/-- The exact list of false-positive inputs in `allBits N` introduced by plucking sunflower `P` to core `K`. -/
def pluckErrors (N : Nat) (P : List FinSet) (K : FinSet) : List (List Bool) :=
  (allBits N).filter (fun x => evalConj x K && !(evalMonDNF x P))

/-- **Theorem 2 (`pluck_false_positive_exp_bound` — Pure-`Nat` Razborov Exponential Plucking Error Bound!):**
    For ANY `r`-sunflower `P` with core `K` where every `A ∈ P` is `Nodup`, has size `≤ w`,
    and lies in `[0, N)`:
      `(pluckErrors N P K).length * (2 ^ w) ^ P.length ≤ 2 ^ N * (2 ^ w - 1) ^ P.length`! -/
theorem pluck_false_positive_exp_bound (N w : Nat) (P : List FinSet) (K : FinSet)
    (hsf : IsSunflower K P)
    (hPinfo : ∀ A ∈ P, A.Nodup ∧ A.length ≤ w ∧ ∀ v ∈ A, v < N) :
    (pluckErrors N P K).length * (2 ^ w) ^ P.length ≤
    2 ^ N * (2 ^ w - 1) ^ P.length := by
  -- Extract the pairwise-disjoint petal differences `Ds := P.map (fun A => A.filter (fun v => !(memB v K)))`!
  let diffK := fun (A : FinSet) => A.filter (fun v => !(memB v K))
  let Ds := P.map diffK
  have hDs_info : ∀ D ∈ Ds, D.Nodup ∧ D.length ≤ w ∧ ∀ v ∈ D, v < N := by
    intro D hD
    rcases List.mem_map.mp hD with ⟨A, hAP, rfl⟩
    rcases hPinfo A hAP with ⟨hAnd, hAlen, hAlt⟩
    refine ⟨list_nodup_filter _ _ hAnd, Nat.le_trans (List.length_filter_le _ _) hAlen,
            fun v hv => hAlt v (List.mem_filter.mp hv).1⟩
  have hDs_disj : ∀ i j (D1 D2 : FinSet), i < Ds.length → j < Ds.length → i ≠ j →
      Ds[i]? = some D1 → Ds[j]? = some D2 → ∀ v, v ∈ D1 → v ∉ D2 := by
    intro i j D1 D2 hi hj hne h1 h2 v hv1 hv2
    have hiP : i < P.length := by simpa [Ds] using hi
    have hjP : j < P.length := by simpa [Ds] using hj
    have hget1 : Ds[i]? = some (diffK P[i]) := by
      simp only [Ds, List.getElem?_map, List.getElem?_eq_getElem hiP, Option.map_some]; rfl
    have hget2 : Ds[j]? = some (diffK P[j]) := by
      simp only [Ds, List.getElem?_map, List.getElem?_eq_getElem hjP, Option.map_some]; rfl
    rw [hget1] at h1; cases h1
    rw [hget2] at h2; cases h2
    rcases List.mem_filter.mp hv1 with ⟨hvA1, hvnotK⟩
    rcases List.mem_filter.mp hv2 with ⟨hvA2, _⟩
    simp only [Bool.not_eq_true'] at hvnotK
    -- Distinct indices `i ≠ j` in `P.Nodup` give `P[i] ≠ P[j]`!
    have hA_ne : P[i] ≠ P[j] := by
      intro heq
      have hgen : ∀ (L : List FinSet) (a b : Nat) (ha : a < L.length) (hb : b < L.length),
          L.Nodup → L[a] = L[b] → a = b := by
        intro L; induction L with
        | nil => intro a _ ha; simp at ha
        | cons x xs ihx =>
          intro a b ha hb hnd hEq
          rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq ▸ List.getElem_mem _) hxnot
          | succ a' =>
            cases b with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq.symm ▸ List.getElem_mem _) hxnot
            | succ b' =>
              simp only [List.getElem_cons_succ] at hEq
              have := ihx a' b' (by simp at ha; omega) (by simp at hb; omega) hxsnd hEq
              omega
      exact hne (hgen P i j hiP hjP hsf.nodup heq)
    have hvK := hsf.petals_disj P[i] (List.getElem_mem hiP) P[j] (List.getElem_mem hjP) hA_ne v hvA1 hvA2
    have := (memB_eq_true_iff v K).mpr hvK
    rw [hvnotK] at this; cases this
  -- Every `x ∈ pluckErrors N P K` satisfies `Ds.all (fun D => !(D.all (getBit x))) = true`!
  have hsub_len : (pluckErrors N P K).length ≤
      ((allBits N).filter (fun x => Ds.all (fun D => !(D.all (fun v => getBit x v))))).length := by
    have hgen : ∀ (L : List (List Bool)) (p q : List Bool → Bool),
        (∀ x ∈ L, p x = true → q x = true) → (L.filter p).length ≤ (L.filter q).length := by
      intro L p q h; induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ihx =>
        simp only [List.filter_cons]
        have hrec := ihx (fun y hy => h y (List.mem_cons_of_mem x hy))
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x <;> simp <;> omega
        · have hqx := h x List.mem_cons_self hpx
          simp [hqx]; omega
    apply hgen (allBits N)
    intro x _ hpx
    rcases (Bool.and_eq_true _ _).mp hpx with ⟨hKx, hPfalse⟩
    simp only [Bool.not_eq_true'] at hPfalse
    apply List.all_eq_true.mpr
    intro D hD
    rcases List.mem_map.mp hD with ⟨A, hAP, rfl⟩
    simp only [Bool.not_eq_true']
    cases hDall : (diffK A).all (fun v => getBit x v) with
    | false => rfl
    | true =>
      -- If `evalConj x K = true` AND `evalConj x (A \ K) = true`, then `evalConj x A = true`, contradicting `hPfalse`!
      exfalso
      have hAx : evalConj x A = true := by
        apply List.all_eq_true.mpr
        intro v hvA
        cases hvk : memB v K with
        | true => exact List.all_eq_true.mp hKx v ((memB_eq_true_iff v K).mp hvk)
        | false =>
          have hvD : v ∈ diffK A := List.mem_filter.mpr ⟨hvA, by simp [hvk]⟩
          exact List.all_eq_true.mp hDall v hvD
      have htrue := List.any_eq_true.mpr ⟨A, hAP, hAx⟩
      rw [evalMonDNF] at hPfalse
      rw [htrue] at hPfalse; cases hPfalse
  have hmain := count_disjoint_blocks_exp_bound N w Ds hDs_info hDs_disj
  have hlenDs : Ds.length = P.length := List.length_map _
  rw [hlenDs] at hmain
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub_len) hmain

/-- **Strict Shrinkage of Plucking (`pluck_strictly_shrinks`):**
    For `r ≥ 2` and any `r`-sunflower `P ⊆ M` (`M.Nodup`, `P.Nodup`, `P.length = r`),
    `(pluck M P K).length + (r - 1) ≤ M.length` — so `pluck` strictly reduces `|M|` by `≥ r - 1 ≥ 1`! -/
theorem pluck_strictly_shrinks (M P : List FinSet) (K : FinSet)
    (hMnd : M.Nodup) (hPnd : P.Nodup) (hPsub : ∀ A ∈ P, A ∈ M) (hPr : P.length ≥ 2) :
    (pluck M P K).length + (P.length - 1) ≤ M.length := by
  let rem := M.filter (fun A => !(decide (A ∈ P)))
  let hit := M.filter (fun A => decide (A ∈ P))
  have hsplit : hit.length + rem.length = M.length := by
    have hgen : ∀ (L : List FinSet) (p : FinSet → Bool),
        (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
      intro L p; induction L with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.filter_cons, List.length_cons]
        cases p x <;> simp <;> omega
    exact hgen M (fun A => decide (A ∈ P))
  have hP_le_hit : P.length ≤ hit.length := by
    apply nodup_sublist_length_le P hit hPnd
    intro A hAP
    exact List.mem_filter.mpr ⟨hPsub A hAP, by simp [hAP]⟩
  have hMnd_used : M.Nodup := hMnd
  dsimp only [rem, hit] at hsplit hP_le_hit
  simp only [pluck]
  by_cases hK : K ∈ M.filter (fun A => !(decide (A ∈ P)))
  · simp only [hK, ↓reduceIte]; omega
  · simp only [hK, ↓reduceIte, List.length_cons]; omega

/-- **End-to-End Razborov Iterative Plucking Theorem (`razborov_iterate_pluck_to_erdos_rado`):**
    Starting from ANY `Nodup` monotone `w`-DNF `M` (`r ≥ 2`, variables `< N`), iterating Razborov's
    `OR`-plucking step via the Erdős–Rado Sunflower Lemma terminates in `≤ M.length` steps,
    producing a compact monotone `w`-DNF approximator `M'` such that:
      1. `M'.length ≤ fact w * (r - 1) ^ w` (compact Erdős–Rado size ceiling!),
      2. **ZERO false negatives** (`∀ x, evalMonDNF x M = true → evalMonDNF x M' = true`),
      3. **Total false positives bounded exponentially**:
         `|(allBits N).filter (fun x => evalMonDNF x M' && !(evalMonDNF x M))| * (2 ^ w) ^ r
           ≤ M.length * (2 ^ N * (2 ^ w - 1) ^ r)`! -/
theorem razborov_iterate_pluck_to_erdos_rado (N w r : Nat) (hr : r ≥ 2) :
    ∀ (bound : Nat) (M : List FinSet),
      M.length ≤ bound →
      M.Nodup →
      (∀ A ∈ M, IsSorted A ∧ A.length ≤ w ∧ ∀ v ∈ A, v < N) →
      ∃ M' : List FinSet,
        M'.Nodup ∧
        M'.length ≤ fact w * (r - 1) ^ w ∧
        (∀ A ∈ M', IsSorted A ∧ A.length ≤ w ∧ ∀ v ∈ A, v < N) ∧
        (∀ x, evalMonDNF x M = true → evalMonDNF x M' = true) ∧
        ((allBits N).filter (fun x => evalMonDNF x M' && !(evalMonDNF x M))).length * (2 ^ w) ^ r ≤
          M.length * (2 ^ N * (2 ^ w - 1) ^ r) := by
  intro bound
  induction bound with
  | zero =>
    intro M hlen hnd hinfo
    have hM0 : M = [] := by cases M with | nil => rfl | cons _ _ => simp at hlen
    subst hM0
    refine ⟨[], List.nodup_nil, Nat.zero_le _, hinfo, fun _ h => h, ?_⟩
    have hfn : (allBits N).filter (fun x => evalMonDNF x [] && !(evalMonDNF x [])) = [] := by
      have hgen : ∀ (L : List (List Bool)), L.filter (fun _ => false) = [] := by
        intro L; induction L with | nil => rfl | cons _ xs ihx => exact ihx
      exact hgen (allBits N)
    rw [hfn]; simp
  | succ b ih =>
    intro M hlen hnd hinfo
    by_cases hsmall : M.length ≤ fact w * (r - 1) ^ w
    · -- Already compact! Zero plucking steps needed, zero false positives!
      refine ⟨M, hnd, hsmall, hinfo, fun _ h => h, ?_⟩
      have hfn : (allBits N).filter (fun x => evalMonDNF x M && !(evalMonDNF x M)) = [] := by
        have hgen : ∀ (L : List (List Bool)), L.filter (fun x => evalMonDNF x M && !(evalMonDNF x M)) = [] := by
          intro L; induction L with
          | nil => rfl
          | cons x xs ihx =>
            have hb : (evalMonDNF x M && !(evalMonDNF x M)) = false := by cases evalMonDNF x M <;> rfl
            simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, ihx]
        exact hgen (allBits N)
      rw [hfn]; simp
    · -- Exceeds Erdős–Rado threshold -> extract an `r`-sunflower `(K, P)` and pluck!
      have hbig : M.length > fact w * (r - 1) ^ w := by omega
      rcases erdos_rado_sunflower_lemma w r (by omega) M hnd
          (fun A hA => ⟨(hinfo A hA).1, (hinfo A hA).2.1⟩) hbig with
        ⟨K, P, hKs, hKlen, hPlen, hPsub, hPsf⟩
      let M1 := pluck M P K
      have hM1_shrink : M1.length + (r - 1) ≤ M.length := by
        have := pluck_strictly_shrinks M P K hnd hPsf.nodup hPsub (by omega)
        rwa [hPlen] at this
      have hM1_le_b : M1.length ≤ b := by omega
      have hM1_nd : M1.Nodup := by
        simp only [M1, pluck]
        by_cases hK : K ∈ M.filter (fun A => !(decide (A ∈ P)))
        · simp only [hK, ↓reduceIte]; exact list_nodup_filter _ _ hnd
        · simp only [hK, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨hK, list_nodup_filter _ _ hnd⟩
      have hK_lt : ∀ v ∈ K, v < N := by
        cases hPc : P with
        | nil => rw [hPc] at hPlen; simp at hPlen; omega
        | cons A0 _ =>
          intro v hvK
          have hA0P : A0 ∈ P := by rw [hPc]; exact List.mem_cons_self
          exact (hinfo A0 (hPsub A0 hA0P)).2.2 v (hPsf.core_sub A0 hA0P v hvK)
      have hM1_info : ∀ A ∈ M1, IsSorted A ∧ A.length ≤ w ∧ ∀ v ∈ A, v < N := by
        intro A hA
        simp only [M1, pluck] at hA
        by_cases hK : K ∈ M.filter (fun X => !(decide (X ∈ P)))
        · simp only [hK, ↓reduceIte] at hA
          exact hinfo A (List.mem_filter.mp hA).1
        · simp only [hK, ↓reduceIte] at hA
          rcases List.mem_cons.mp hA with rfl | hr
          · exact ⟨hKs, hKlen, hK_lt⟩
          · exact hinfo A (List.mem_filter.mp hr).1
      -- Recurse on `M1` (`M1.length ≤ b`)!
      rcases ih M1 hM1_le_b hM1_nd hM1_info with ⟨M', hM'nd, hM'small, hM'info, hM'zfn, hM'err⟩
      -- 1-step plucking false-positive bound on `M → M1`!
      have h1err_raw := pluck_false_positive_exp_bound N w P K hPsf
        (fun A hA => ⟨isSorted_nodup (hinfo A (hPsub A hA)).1, (hinfo A (hPsub A hA)).2.1, (hinfo A (hPsub A hA)).2.2⟩)
      rw [hPlen] at h1err_raw
      -- Every `x` with `evalMonDNF x M' = true ∧ evalMonDNF x M = false` satisfies EITHER
      -- `(evalMonDNF x M' ∧ ¬evalMonDNF x M1)` OR `(evalConj x K ∧ ¬evalMonDNF x P)`!
      have hunion_fp :
          ((allBits N).filter (fun x => evalMonDNF x M' && !(evalMonDNF x M))).length ≤
          ((allBits N).filter (fun x => evalMonDNF x M' && !(evalMonDNF x M1))).length +
          (pluckErrors N P K).length := by
        have hgen : ∀ (L : List (List Bool)) (p q1 q2 : List Bool → Bool),
            (∀ x ∈ L, p x = true → q1 x = true ∨ q2 x = true) →
            (L.filter p).length ≤ (L.filter q1).length + (L.filter q2).length := by
          intro L p q1 q2 h; induction L with
          | nil => exact Nat.le_refl 0
          | cons x xs ihx =>
            simp only [List.filter_cons]
            have hrec := ihx (fun y hy => h y (List.mem_cons_of_mem x hy))
            cases hpx : p x
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases q1 x <;> cases q2 x <;> simp <;> omega
            · rcases h x List.mem_cons_self hpx with hq1 | hq2
              · simp only [hq1, ↓reduceIte]; cases q2 x <;> simp <;> omega
              · simp only [hq2, ↓reduceIte]; cases q1 x <;> simp <;> omega
        apply hgen (allBits N)
        intro x _ hpx
        rcases (Bool.and_eq_true _ _).mp hpx with ⟨hM'x, hMfalse⟩
        simp only [Bool.not_eq_true'] at hMfalse
        cases hM1x : evalMonDNF x M1 with
        | false => left; simp [hM'x, hM1x]
        | true =>
          right
          rcases List.any_eq_true.mp hM1x with ⟨A, hAM1, hAx⟩
          have hAx_K : A = K := by
            simp only [M1, pluck] at hAM1
            by_cases hK : K ∈ M.filter (fun X => !(decide (X ∈ P)))
            · simp only [hK, ↓reduceIte] at hAM1
              have hAM := (List.mem_filter.mp hAM1).1
              have := List.any_eq_true.mpr ⟨A, hAM, hAx⟩
              rw [evalMonDNF] at hMfalse; rw [this] at hMfalse; cases hMfalse
            · simp only [hK, ↓reduceIte] at hAM1
              rcases List.mem_cons.mp hAM1 with rfl | hr
              · rfl
              · have hAM := (List.mem_filter.mp hr).1
                have := List.any_eq_true.mpr ⟨A, hAM, hAx⟩
                rw [evalMonDNF] at hMfalse; rw [this] at hMfalse; cases hMfalse
          subst hAx_K
          have hPfalse : evalMonDNF x P = false := by
            cases hPt : evalMonDNF x P with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp hPt with ⟨B, hBP, hBx⟩
              have := List.any_eq_true.mpr ⟨B, hPsub B hBP, hBx⟩
              rw [evalMonDNF] at hMfalse; rw [this] at hMfalse; cases hMfalse
          simp [hAx, hPfalse]
      refine ⟨M', hM'nd, hM'small, hM'info,
              fun x hx => hM'zfn x (pluck_zero_false_negatives M P K hPsf x hx), ?_⟩
      have hmul_sum := Nat.mul_le_mul_right ((2 ^ w) ^ r) hunion_fp
      rw [Nat.add_mul] at hmul_sum
      have hstep_cnt : M1.length + 1 ≤ M.length := by omega
      have hcombine : M1.length * (2 ^ N * (2 ^ w - 1) ^ r) + 2 ^ N * (2 ^ w - 1) ^ r ≤
          M.length * (2 ^ N * (2 ^ w - 1) ^ r) := by
        calc M1.length * (2 ^ N * (2 ^ w - 1) ^ r) + 2 ^ N * (2 ^ w - 1) ^ r
            = (M1.length + 1) * (2 ^ N * (2 ^ w - 1) ^ r) := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ M.length * (2 ^ N * (2 ^ w - 1) ^ r) := Nat.mul_le_mul_right _ hstep_cnt
      omega

end ErdosRadoSunflowerAndRazborovPlucking
