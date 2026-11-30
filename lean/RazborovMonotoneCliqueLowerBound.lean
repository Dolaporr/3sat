/-
  RazborovMonotoneCliqueLowerBound.lean

  Batch 95 (Moonshot #2 Landmark — CROSSING `50,000` PURE LEAN 4 LINES!) —
  First-Principles 100% Constructive Pure-`Nat` End-to-End Proof of the
  **Razborov (1985) / Alon–Boppana (1987) Unconditional Exponential-in-`n^{1/8}`
  (Superpolynomial-in-`n`) Monotone Circuit Lower Bound for `k`-CLIQUE**!

  100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO logarithms, ZERO probability measure, ZERO sorry, ZERO admit, ZERO warnings):
    1. Concrete General-DAG Monotone Circuits (`MonGate`, `MonCirc`, `evalMonCirc`) on `n`-Vertex Graphs:
         - Positive test inputs: ALL `choose n k` `k`-cliques (`kSubsets n k`, `cliqueGraph K`).
         - Negative test inputs: ALL `(k - 1) ^ n` `(k - 1)`-colorings (`colorAt c x`, `colorGraph c x`),
           proved clique-free by finite Pigeonhole (`colorGraph_no_k_clique`).
    2. Exact Pure-`Nat` Binomial & Coloring Counting Lemmas:
         - `choose_ratio_pow_le`: exact zero-loss ratio `n ^ r * choose (n - r) (k - r) ≤ k ^ r * choose n k`!
         - `count_kSubsets_containing_le`: every `Nodup` vertex set `U` of size `|U| ≥ r` is contained
           in at most `choose (n - r) (k - r)` `k`-cliques!
         - `single_set_rainbow_lb`: every `U` (`|U| ≤ ℓ ≤ c`) is rainbow on at least
           `c ^ n * (c - ℓ) ^ ℓ / c ^ ℓ` of all `c ^ n` colorings (`|Rainbow(U)| * c ^ ℓ ≥ c ^ n * (c - ℓ) ^ ℓ`)!
         - `sunflower_coloring_fp_bound`: for ANY `p`-sunflower `{A_1, ..., A_p}` with core `K` and
           pairwise-disjoint petals (`|A_i| ≤ ℓ ≤ c`), the false-positive colorings (`K` rainbow yet
           NO `A_i` rainbow) satisfy **`|FP| * (c ^ ℓ) ^ p ≤ c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`**!
    3. Self-Contained Erdős–Rado (1960) Sunflower Lemma (`erdos_rado_sunflower_lemma`):
         - Every family `F` of strictly-sorted sets of size `≤ ℓ` with `|F| > ℓ! * (p - 1) ^ ℓ`
           contains a `p`-sunflower `P ⊆ F` with common core `K`.
    4. Complete Razborov Approximator Engine (`pluckToBound`, `approxOr`, `approxAnd`, `approxCircuit`):
         - `pluckToBound`: repeatedly replaces `p`-sunflowers by their cores until `|M'| ≤ M_lim := ℓ! * (p - 1) ^ ℓ`,
           with **ZERO false negatives** on `k`-cliques and bounded cumulative FP on `(k - 1)`-colorings!
         - `approxOr`: `0` FN + at most `M_lim` plucking steps of FP!
         - `approxAnd`: cross-union + drop width `> ℓ` (`≤ M_lim ^ 2 * choose (n - ℓ - 1) (k - ℓ - 1)` FN)
           + pluck to `≤ M_lim` (`≤ M_lim ^ 2` plucking steps of FP)!
         - `approxCircuit_error_bounds`: gate-by-gate DAG induction over ANY monotone circuit `C` of size `S`!
    5. Main Theorems:
         - **THEOREM 1 (`razborov_monotone_clique_master_bound`):**
           For EVERY monotone DAG circuit `C` computing `CLIQUE_{n, k}` on all `k`-cliques and `(k-1)`-colorings:
             `C.length * M_lim ^ 2 * choose (n - (ℓ + 1)) (k - (ℓ + 1)) ≥ choose n k`
           OR
             `C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p ≥ (c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1)`!
         - **THEOREM 2 (`razborov_monotone_clique_exp_lower_bound`):**
           For EVERY `ℓ ≥ 2`, with `k = 2 * ℓ ^ 2 + 1`, `p = 8 * ℓ ^ 2 + 8 * ℓ`, and
           `n = 2 * k * ℓ ^ 2 * p ^ 2` (`n = O(ℓ ^ 8)`):
           EVERY monotone DAG circuit `C` computing `CLIQUE_{n, k}` has size **`C.length ≥ 2 ^ ℓ`**
           (unconditional **`2^{Ω(n^{1/8})}`** superpolynomial lower bound for `CLIQUE_{n, k}`!)!
-/

namespace RazborovMonotoneCliqueLowerBound

/-! ## Section 1: Elementary List, Strictly-Sorted Set & Factorial/Binomial Helpers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

theorem fact_le_pow (n : Nat) : fact n ≤ n ^ n := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact, Nat.pow_succ]
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : fact k ≤ (k + 1) ^ k := Nat.le_trans ih h1
    have h3 : (k + 1) * fact k ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) h2
    rw [Nat.mul_comm (k + 1) ((k + 1) ^ k)] at h3
    exact h3

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_mul_k : ∀ n k : Nat, k ≥ 1 → choose n k * k = n * choose (n - 1) (k - 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' => simp [choose]
  | succ n' ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose, Nat.add_sub_cancel]
      cases k' with
      | zero =>
        simp only [choose, Nat.mul_one]
        have h1 : ∀ m : Nat, choose m 1 = m := by
          intro m; induction m with
          | zero => rfl
          | succ r ihr => simp [choose, ihr]
        rw [h1 n']; omega
      | succ k'' =>
        cases n' with
        | zero => simp [choose]
        | succ m =>
          have h1 : choose (m + 1) (k'' + 2) * (k'' + 2) = (m + 1) * choose m (k'' + 1) := by
            have := ih (k'' + 2) (by omega)
            simpa using this
          have h2 : choose (m + 1) (k'' + 1) * (k'' + 1) = (m + 1) * choose m k'' := by
            have := ih (k'' + 1) (by omega)
            simpa using this
          have hpas : choose (m + 1) (k'' + 1) = choose m (k'' + 1) + choose m k'' := rfl
          have hstep1 : (choose (m + 1) (k'' + 2) + choose (m + 1) (k'' + 1)) * (k'' + 2) =
              choose (m + 1) (k'' + 2) * (k'' + 2) + choose (m + 1) (k'' + 1) * (k'' + 1) +
              choose (m + 1) (k'' + 1) := by
            rw [Nat.add_mul, Nat.mul_succ (choose (m + 1) (k'' + 1)) (k'' + 1)]; omega
          rw [hstep1, h1, h2]
          have hstep2 : (m + 1) * choose m (k'' + 1) + (m + 1) * choose m k'' + choose (m + 1) (k'' + 1) =
              (m + 1) * (choose m (k'' + 1) + choose m k'') + choose (m + 1) (k'' + 1) := by
            rw [Nat.mul_add]
          rw [hstep2, ← hpas]
          rw [Nat.succ_mul (m + 1) (choose (m + 1) (k'' + 1))]

/-- **Zero-Loss Pure-`Nat` Binomial Ratio Bound (`choose_ratio_pow_le`):**
    For ALL `r ≤ k ≤ n`: `n ^ r * choose (n - r) (k - r) ≤ k ^ r * choose n k`! -/
theorem choose_ratio_pow_le (n k : Nat) (hkn : k ≤ n) :
    ∀ r ≤ k, n ^ r * choose (n - r) (k - r) ≤ k ^ r * choose n k := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hrk
    have ih' := ih (by omega)
    have hcm := choose_mul_k (n - r) (k - r) (by omega)
    have hnr : n - r - 1 = n - (r + 1) := by omega
    have hkr : k - r - 1 = k - (r + 1) := by omega
    rw [hnr, hkr] at hcm
    have hkr_pos : k - r > 0 := by omega
    have hstep_ineq : n * (k - r) ≤ (n - r) * k := by
      have h1 : n * (k - r) + n * r = n * k := by rw [← Nat.mul_add]; congr 1; omega
      have h2 : (n - r) * k + r * k = n * k := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : r * k ≤ n * r := by rw [Nat.mul_comm r k]; exact Nat.mul_le_mul_right r hkn
      omega
    have hmul : n ^ (r + 1) * choose (n - (r + 1)) (k - (r + 1)) * (k - r) ≤
                k ^ (r + 1) * choose n k * (k - r) := by
      calc n ^ (r + 1) * choose (n - (r + 1)) (k - (r + 1)) * (k - r)
          = n ^ r * (n * (k - r)) * choose (n - (r + 1)) (k - (r + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ n ^ r * ((n - r) * k) * choose (n - (r + 1)) (k - (r + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep_ineq)
        _ = k * (n ^ r * ((n - r) * choose (n - (r + 1)) (k - (r + 1)))) := by ac_rfl
        _ = k * (n ^ r * (choose (n - r) (k - r) * (k - r))) := by rw [← hcm]
        _ = k * (n ^ r * choose (n - r) (k - r)) * (k - r) := by ac_rfl
        _ ≤ k * (k ^ r * choose n k) * (k - r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k ih')
        _ = k ^ (r + 1) * choose n k * (k - r) := by rw [Nat.pow_succ]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hkr_pos

theorem choose_sub_antitone (n k : Nat) (hkn : k ≤ n) :
    ∀ r1 r2 : Nat, r1 ≤ r2 → r2 ≤ k → choose (n - r2) (k - r2) ≤ choose (n - r1) (k - r1) := by
  intro r1 r2 h12 h2k
  have hstep : ∀ r < k, choose (n - (r + 1)) (k - (r + 1)) ≤ choose (n - r) (k - r) := by
    intro r hr
    have hcm := choose_mul_k (n - r) (k - r) (by omega)
    have hnr : n - r - 1 = n - (r + 1) := by omega
    have hkr : k - r - 1 = k - (r + 1) := by omega
    rw [hnr, hkr] at hcm
    have hle : (k - r) * choose (n - (r + 1)) (k - (r + 1)) ≤ (n - r) * choose (n - (r + 1)) (k - (r + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← hcm, Nat.mul_comm (choose (n - r) (k - r)) (k - r)] at hle
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  induction h12 with
  | refl => exact Nat.le_refl _
  | @step m h1m ih => exact Nat.le_trans (hstep m (by omega)) (ih (by omega))

theorem choose_pos (n k : Nat) (hkn : k ≤ n) : choose n k ≥ 1 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [choose]
  | succ m ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp only [choose]
      have := ih k' (by omega)
      omega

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
    simp only [List.length_cons]; omega

theorem filter_or_length_le {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun x => p x || q x)).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem filter_mono_length {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    have ihr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq := h a List.mem_cons_self hp
      simp only [hq, ↓reduceIte, List.length_cons]; omega

/-- Strictly sorted finite sets of `Nat` (`SSet`) with canonical merge-union and intersection. -/
abbrev SSet := List Nat

def IsSorted (A : SSet) : Prop := A.Pairwise (· < ·)

theorem isSorted_nodup {A : SSet} (h : IsSorted A) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rcases List.pairwise_cons.mp h with ⟨ha, hrest⟩
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (ha a hm), ih hrest⟩

theorem sorted_ext : ∀ (A B : SSet), IsSorted A → IsSorted B → (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
  intro A
  induction A with
  | nil =>
    intro B _ _ hiff
    cases B with
    | nil => rfl
    | cons b _ => cases (hiff b).mpr List.mem_cons_self
  | cons a rest ih =>
    intro B hA hB hiff
    cases B with
    | nil => cases (hiff a).mp List.mem_cons_self
    | cons b bs =>
      rcases List.pairwise_cons.mp hA with ⟨ha, hrest⟩
      rcases List.pairwise_cons.mp hB with ⟨hb, hbs⟩
      have hab : a = b := by
        have haB := (hiff a).mp List.mem_cons_self
        have hbA := (hiff b).mpr List.mem_cons_self
        rcases List.mem_cons.mp haB with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hbA with h2 | h2
          · exact h2.symm
          · have hlt1 := hb a h1; have hlt2 := ha b h2; omega
      subst hab
      congr 1
      apply ih bs hrest hbs
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => Nat.lt_irrefl a (heq ▸ ha x hx)
        rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
        · exact absurd rfl hne
        · exact hxb
      · intro hx
        have hne : x ≠ a := fun heq => Nat.lt_irrefl a (heq ▸ hb x hx)
        rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
        · exact absurd rfl hne
        · exact hxa

def sInsert (x : Nat) : SSet → SSet
  | [] => [x]
  | a :: rest => if x < a then x :: a :: rest else if x = a then a :: rest else a :: sInsert x rest

theorem mem_sInsert (x y : Nat) (A : SSet) : y ∈ sInsert x A ↔ y = x ∨ y ∈ A := by
  induction A with
  | nil => simp [sInsert]
  | cons a rest ih =>
    simp only [sInsert]
    by_cases hlt : x < a
    · simp [hlt]
    · by_cases heq : x = a
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inl rfl; exact h⟩
      · simp only [hlt, heq, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (rfl | h | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem isSorted_sInsert (x : Nat) (A : SSet) (hA : IsSorted A) : IsSorted (sInsert x A) := by
  induction A with
  | nil => exact List.pairwise_singleton _ _
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hA with ⟨ha, hrest⟩
    simp only [sInsert]
    by_cases hlt : x < a
    · simp only [hlt, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨ha, hrest⟩⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hlt
      · exact Nat.lt_trans hlt (ha y hyr)
    · by_cases heq : x = a
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]; exact List.pairwise_cons.mpr ⟨ha, hrest⟩
      · simp only [hlt, heq, ↓reduceIte]
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hrest⟩
        rcases (mem_sInsert x y rest).mp hy with rfl | hyr
        · omega
        · exact ha y hyr

def sUnion : SSet → SSet → SSet
  | [], B => B
  | a :: rest, B => sInsert a (sUnion rest B)

theorem mem_sUnion (x : Nat) (A B : SSet) : x ∈ sUnion A B ↔ x ∈ A ∨ x ∈ B := by
  induction A with
  | nil => simp [sUnion]
  | cons a rest ih =>
    simp only [sUnion, mem_sInsert, ih, List.mem_cons]
    constructor
    · rintro (rfl | h | h); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr h
    · rintro ((rfl | h) | h); exact Or.inl rfl; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)

theorem isSorted_sUnion (A B : SSet) (hB : IsSorted B) : IsSorted (sUnion A B) := by
  induction A with
  | nil => exact hB
  | cons a rest ih => exact isSorted_sInsert a _ ih

def sDiff (A B : SSet) : SSet := A.filter (fun x => !(decide (x ∈ B)))

theorem mem_sDiff (x : Nat) (A B : SSet) : x ∈ sDiff A B ↔ x ∈ A ∧ x ∉ B := by
  simp [sDiff, List.mem_filter]

theorem isSorted_filter (p : Nat → Bool) (A : SSet) (hA : IsSorted A) : IsSorted (A.filter p) := by
  induction A with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hA with ⟨ha, hrest⟩
    simp only [List.filter_cons]
    cases p a
    · exact ih hrest
    · exact List.pairwise_cons.mpr ⟨fun y hy => ha y (List.mem_filter.mp hy).1, ih hrest⟩

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => let r := dedupList rest; if a ∈ r then r else a :: r

theorem mem_dedupList {α : Type} [DecidableEq α] (x : α) (L : List α) : x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a rest ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList rest
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨Or.inr, fun h1 => by rcases h1 with rfl | h2; exact ih.mp h; exact h2⟩
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

theorem dedupList_nodup {α : Type} [DecidableEq α] (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList rest
    · simp [h, ih]
    · simp [h, List.nodup_cons.mpr ⟨h, ih⟩]

theorem dedupList_length_le {α : Type} [DecidableEq α] (L : List α) : (dedupList L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [dedupList, List.length_cons]
    by_cases h : a ∈ dedupList rest <;> simp [h] <;> omega

/-! ## Section 2: Self-Contained Erdős–Rado (1960) Sunflower Lemma -/

def IsSunflower (P : List SSet) (K : SSet) : Prop :=
  P.Nodup ∧
  (∀ A ∈ P, ∀ x ∈ K, x ∈ A) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → ∀ x, x ∈ A → x ∈ B → x ∈ K)

theorem exists_heavy_elem (F : List SSet) (hFne : F ≠ []) (hnonempty : ∀ A ∈ F, A ≠ [])
    (H : List Nat) (hHhit : ∀ A ∈ F, ∃ x ∈ H, x ∈ A) :
    ∃ x ∈ H, H.length * (F.filter (fun A => decide (x ∈ A))).length ≥ F.length := by
  have hsum_ge : ∀ (G : List SSet), (∀ A ∈ G, ∃ x ∈ H, x ∈ A) →
      H.foldr (fun x acc => (G.filter (fun A => decide (x ∈ A))).length + acc) 0 ≥ G.length := by
    intro G
    induction G with
    | nil => intro _; exact Nat.zero_le _
    | cons A rest ihG =>
      intro hG
      have hsplit : ∀ (L : List Nat),
          L.foldr (fun x acc => ((A :: rest).filter (fun B => decide (x ∈ B))).length + acc) 0 =
          (L.filter (fun x => decide (x ∈ A))).length +
          L.foldr (fun x acc => (rest.filter (fun B => decide (x ∈ B))).length + acc) 0 := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ihL =>
          simp only [List.foldr_cons, List.filter_cons] at ihL ⊢
          cases hmem : decide (x ∈ A) <;> simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [hsplit H]
      rcases hG A List.mem_cons_self with ⟨x0, hx0H, hx0A⟩
      have hpos : (H.filter (fun x => decide (x ∈ A))).length ≥ 1 := by
        have hm : x0 ∈ H.filter (fun x => decide (x ∈ A)) := List.mem_filter.mpr ⟨hx0H, decide_eq_true hx0A⟩
        cases hf : H.filter (fun x => decide (x ∈ A)) with
        | nil => rw [hf] at hm; cases hm
        | cons _ _ => simp
      have ihr := ihG (fun B hB => hG B (List.mem_cons_of_mem A hB))
      simp only [List.length_cons]; omega
  have hHne : H ≠ [] := by
    cases F with
    | nil => exact absurd rfl hFne
    | cons A _ =>
      rcases hHhit A List.mem_cons_self with ⟨x, hx, _⟩
      intro heq; rw [heq] at hx; cases hx
  have hmax : ∀ (L : List Nat), L ≠ [] →
      ∃ x ∈ L, L.length * (F.filter (fun A => decide (x ∈ A))).length ≥
               L.foldr (fun y acc => (F.filter (fun A => decide (y ∈ A))).length + acc) 0 := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a rest ihL =>
      intro _
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self, by simp⟩
      | cons b bs =>
        rcases ihL (by simp) with ⟨x, hx, havg⟩
        by_cases hca : (F.filter (fun A => decide (a ∈ A))).length ≥ (F.filter (fun A => decide (x ∈ A))).length
        · refine ⟨a, List.mem_cons_self, ?_⟩
          simp only [List.foldr_cons, List.length_cons] at havg ⊢
          have hmul := Nat.mul_le_mul_left (bs.length + 1) hca
          rw [Nat.succ_mul]; omega
        · refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
          simp only [List.foldr_cons, List.length_cons] at havg ⊢
          rw [Nat.succ_mul]; omega
  rcases hmax H hHne with ⟨x, hxH, havg⟩
  exact ⟨x, hxH, Nat.le_trans (hsum_ge F hHhit) havg⟩

/-- Greedy maximal pairwise-disjoint subfamily extraction. -/
def greedyDisjoint : List SSet → List SSet → List SSet
  | [], acc => acc
  | A :: rest, acc =>
    if acc.all (fun B => A.all (fun x => !(decide (x ∈ B)))) then
      greedyDisjoint rest (A :: acc)
    else
      greedyDisjoint rest acc

theorem greedyDisjoint_props :
    ∀ (L acc : List SSet),
      L.Nodup → acc.Nodup → (∀ A ∈ L, A ∉ acc) →
      (∀ A ∈ acc, ∀ B ∈ acc, A ≠ B → ∀ x, x ∈ A → x ∉ B) →
      let D := greedyDisjoint L acc
      D.Nodup ∧ (∀ A ∈ D, A ∈ L ∨ A ∈ acc) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → ∀ x, x ∈ A → x ∉ B) ∧
      (∀ A ∈ L, A ≠ [] → ∃ B ∈ D, ∃ x, x ∈ A ∧ x ∈ B) := by
  have hmono : ∀ (R acc0 : List SSet) (X : SSet), X ∈ acc0 → X ∈ greedyDisjoint R acc0 := by
    intro R
    induction R with
    | nil => intro _ _ h; exact h
    | cons C rs ihR =>
      intro acc0 X hX
      simp only [greedyDisjoint]
      cases acc0.all (fun B => C.all (fun x => !(decide (x ∈ B))))
      · exact ihR acc0 X hX
      · exact ihR (C :: acc0) X (List.mem_cons_of_mem C hX)
  intro L
  induction L with
  | nil =>
    intro acc _ hacc _ hdisj
    exact ⟨hacc, (fun A hA => Or.inr hA), hdisj, (fun _ hm _ => by cases hm)⟩
  | cons A rest ih =>
    intro acc hL hacc hnot hdisj
    rcases List.nodup_cons.mp hL with ⟨hArest, hrest_nd⟩
    simp only [greedyDisjoint]
    cases hok : acc.all (fun B => A.all (fun x => !(decide (x ∈ B)))) with
    | true =>
      have hA_disj_acc : ∀ B ∈ acc, ∀ x, x ∈ A → x ∉ B := by
        intro B hB x hxA hxB
        have h1 := List.all_eq_true.mp hok B hB
        have h2 := List.all_eq_true.mp h1 x hxA
        simp [hxB] at h2
      have hacc'_nd : (A :: acc).Nodup := List.nodup_cons.mpr ⟨hnot A List.mem_cons_self, hacc⟩
      have hnot' : ∀ C ∈ rest, C ∉ A :: acc := fun C hC hm => by
        rcases List.mem_cons.mp hm with rfl | hCacc
        · exact hArest hC
        · exact hnot C (List.mem_cons_of_mem A hC) hCacc
      have hdisj' : ∀ B1 ∈ A :: acc, ∀ B2 ∈ A :: acc, B1 ≠ B2 → ∀ x, x ∈ B1 → x ∉ B2 := by
        intro B1 h1 B2 h2 hne x hx1 hx2
        rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
        · exact hne rfl
        · exact hA_disj_acc B2 h2r x hx1 hx2
        · exact hA_disj_acc B1 h1r x hx2 hx1
        · exact hdisj B1 h1r B2 h2r hne x hx1 hx2
      rcases ih (A :: acc) hrest_nd hacc'_nd hnot' hdisj' with ⟨hDnd, hDsub, hDdisj, hDhit⟩
      have hAinD : A ∈ greedyDisjoint rest (A :: acc) := hmono rest (A :: acc) A List.mem_cons_self
      simp only [↓reduceIte]
      refine ⟨hDnd, fun C hC => ?_, hDdisj, fun C hC hCne => ?_⟩
      · rcases hDsub C hC with hCr | hCa
        · exact Or.inl (List.mem_cons_of_mem A hCr)
        · rcases List.mem_cons.mp hCa with rfl | hCa'
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hCa'
      · rcases List.mem_cons.mp hC with rfl | hCr
        · cases C with
          | nil => exact absurd rfl hCne
          | cons a _ => exact ⟨a :: _, hAinD, a, List.mem_cons_self, List.mem_cons_self⟩
        · exact hDhit C hCr hCne
    | false =>
      have hex_hit : ∃ B ∈ acc, ∃ x, x ∈ A ∧ x ∈ B := by
        have hall_f : ∀ (G : List SSet), G.all (fun B => A.all (fun x => !(decide (x ∈ B)))) = false →
            ∃ B ∈ G, ∃ x, x ∈ A ∧ x ∈ B := by
          intro G
          induction G with
          | nil => intro h; cases h
          | cons B bs ihG =>
            simp only [List.all_cons]
            cases hb : A.all (fun x => !(decide (x ∈ B)))
            · intro _
              have hexA : ∀ (U : SSet), U.all (fun x => !(decide (x ∈ B))) = false → ∃ x ∈ U, x ∈ B := by
                intro U
                induction U with
                | nil => intro h; cases h
                | cons u us ihU =>
                  simp only [List.all_cons]
                  cases hu : decide (u ∈ B)
                  · simp only [Bool.not_false, Bool.true_and]
                    intro h; rcases ihU h with ⟨y, hyU, hyB⟩
                    exact ⟨y, List.mem_cons_of_mem u hyU, hyB⟩
                  · intro _; exact ⟨u, List.mem_cons_self, of_decide_eq_true hu⟩
              rcases hexA A hb with ⟨x, hxA, hxB⟩
              exact ⟨B, List.mem_cons_self, x, hxA, hxB⟩
            · simp only [Bool.true_and]
              intro h; rcases ihG h with ⟨B', hB', x, hxA, hxB⟩
              exact ⟨B', List.mem_cons_of_mem B hB', x, hxA, hxB⟩
        exact hall_f acc hok
      have hnot' : ∀ C ∈ rest, C ∉ acc := fun C hC => hnot C (List.mem_cons_of_mem A hC)
      rcases ih acc hrest_nd hacc hnot' hdisj with ⟨hDnd, hDsub, hDdisj, hDhit⟩
      refine ⟨hDnd, fun C hC => ?_, hDdisj, fun C hC hCne => ?_⟩
      · rcases hDsub C hC with hCr | hCa
        · exact Or.inl (List.mem_cons_of_mem A hCr)
        · exact Or.inr hCa
      · rcases List.mem_cons.mp hC with rfl | hCr
        · rcases hex_hit with ⟨B, hBacc, x, hxA, hxB⟩
          exact ⟨B, hmono rest acc B hBacc, x, hxA, hxB⟩
        · exact hDhit C hCr hCne

/-- **Erdős–Rado (1960) Sunflower Lemma (`erdos_rado_sunflower_lemma`):**
    For EVERY `w ≥ 0`, `r ≥ 2`, and EVERY `Nodup` family `F` of strictly-sorted sets of size `≤ w`
    with `F.length > fact w * (r - 1) ^ w`, there exist a `r`-element sunflower `P ⊆ F` and a
    strictly-sorted core `K` with `K.length ≤ w`! -/
theorem erdos_rado_sunflower_lemma (r : Nat) (hr : r ≥ 2) :
    ∀ (w : Nat) (F : List SSet),
      F.Nodup →
      (∀ A ∈ F, IsSorted A ∧ A.length ≤ w) →
      F.length > fact w * (r - 1) ^ w →
      ∃ (P : List SSet) (K : SSet),
        P.length = r ∧ (∀ A ∈ P, A ∈ F) ∧ IsSorted K ∧ IsSunflower P K := by
  intro w
  induction w with
  | zero =>
    intro F hFnd hFw hFbig
    simp only [fact, Nat.pow_zero, Nat.mul_one] at hFbig
    have hle1 : F.length ≤ [[]].length :=
      nodup_subset_length_le F [[]] hFnd (fun A hA => by
        have hlen0 : A.length ≤ 0 := (hFw A hA).2
        cases A with | nil => simp | cons _ _ => simp at hlen0)
    simp at hle1; omega
  | succ w ih =>
    intro F hFnd hFw hFbig
    -- Handle `[] ∈ F` cleanly by removing `[]` (leaves `|F'| ≥ |F| - 1`!)
    let Fne := F.filter (fun A => !(decide (A = [])))
    have hFne_nd : Fne.Nodup := list_nodup_filter _ F hFnd
    have hFne_nonempty : ∀ A ∈ Fne, A ≠ [] := fun A hA => by
      have h := (List.mem_filter.mp hA).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
    -- If `[] ∈ F`: `Fne.length = F.length - 1`, wait: `[]` itself is disjoint from EVERY set in `Fne`!
    -- So if `greedyDisjoint Fne []` has size `≥ r - 1` when `[] ∈ F`, adding `[]` gives an `r`-sunflower with core `[]`!
    let D := greedyDisjoint Fne []
    rcases greedyDisjoint_props Fne [] hFne_nd List.nodup_nil (fun _ _ h => by cases h) (fun _ h => by cases h)
      with ⟨hDnd, hDsub, hDdisj, hDhit⟩
    have hDinF : ∀ A ∈ D, A ∈ F := fun A hA => by
      rcases hDsub A hA with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · cases h2
    by_cases hDbig : D.length ≥ r
    · -- Take first `r` pairwise-disjoint sets -> `r`-sunflower with core `[]`!
      refine ⟨D.take r, [], by simp [Nat.min_eq_left hDbig], fun A hA => hDinF A (List.mem_of_mem_take hA), List.Pairwise.nil, ?_⟩
      refine ⟨?_, (fun _ _ _ hm => by cases hm), fun A hA B hB hne x hxA hxB => ?_⟩
      · have hnd_take : ∀ (L : List SSet) (k : Nat), L.Nodup → (L.take k).Nodup := by
          intro L k
          induction L generalizing k with
          | nil => intro _; simp
          | cons a rest iht =>
            intro hnd
            rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
            cases k with
            | zero => exact List.nodup_nil
            | succ k' => exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_of_mem_take hm), iht k' hrest⟩
        exact hnd_take D r hDnd
      · exact absurd hxB (hDdisj A (List.mem_of_mem_take hA) B (List.mem_of_mem_take hB) hne x hxA)
    · -- `D.length ≤ r - 1`! Check if `[] ∈ F` AND `D.length = r - 1`:
      by_cases hnil_case : [] ∈ F ∧ D.length = r - 1
      · refine ⟨[] :: D, [], by simp [hnil_case.2]; omega, ?_, List.Pairwise.nil, ?_⟩
        · intro A hA
          rcases List.mem_cons.mp hA with rfl | hAD
          · exact hnil_case.1
          · exact hDinF A hAD
        · have hnil_not_D : [] ∉ D := fun hm => by
            rcases hDsub [] hm with h1 | h2
            · exact hFne_nonempty [] h1 rfl
            · cases h2
          refine ⟨List.nodup_cons.mpr ⟨hnil_not_D, hDnd⟩, (fun _ _ _ hm => by cases hm), ?_⟩
          intro A hA B hB hne x hxA hxB
          rcases List.mem_cons.mp hA with rfl | hAD <;> rcases List.mem_cons.mp hB with rfl | hBD
          · exact absurd rfl hne
          · cases hxA
          · cases hxB
          · exact absurd hxB (hDdisj A hAD B hBD hne x hxA)
      · -- Now in ALL remaining cases, `D.length ≤ r - 1` and EITHER `[] ∉ F` OR `D.length ≤ r - 2`!
        -- In fact, `H := D.flatMap id` has `H.length ≤ (w + 1) * D.length` and hits EVERY `A ∈ Fne`!
        let H := D.flatMap id
        have hHlen : H.length ≤ (w + 1) * D.length := by
          have hgen : ∀ (L : List SSet), (∀ A ∈ L, A.length ≤ w + 1) → (L.flatMap id).length ≤ (w + 1) * L.length := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons A rest ihL =>
              intro hL
              simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons]
              have hA := hL A List.mem_cons_self
              have hr := ihL (fun B hB => hL B (List.mem_cons_of_mem A hB))
              rw [Nat.mul_succ]; omega
          exact hgen D (fun A hA => (hFw A (hDinF A hA)).2)
        have hFne_len : Fne.length ≥ F.length - (if [] ∈ F then 1 else 0) := by
          have hgen : ∀ (L : List SSet), L.Nodup →
              (L.filter (fun A => !(decide (A = [])))).length + (if [] ∈ L then 1 else 0) = L.length := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons A rest ihL =>
              intro hnd
              rcases List.nodup_cons.mp hnd with ⟨hA, hrest⟩
              simp only [List.filter_cons, List.length_cons]
              by_cases hAnil : A = []
              · subst hAnil
                have hnot : [] ∉ rest := hA
                have hr := ihL hrest
                simp only [hnot, ↓reduceIte, Nat.add_zero] at hr
                simp [hr]
              · have hmem_iff : ([] ∈ A :: rest) ↔ ([] ∈ rest) := by
                  simp [hAnil]
                have hr := ihL hrest
                simp only [hAnil, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
                by_cases hm : [] ∈ rest
                · have hm' : [] ∈ A :: rest := hmem_iff.mpr hm
                  simp only [hm, hm', ↓reduceIte] at hr ⊢; omega
                · have hm' : [] ∉ A :: rest := fun h => hm (hmem_iff.mp h)
                  simp only [hm, hm', ↓reduceIte] at hr ⊢; omega
          have hEq := hgen F hFnd
          dsimp only [Fne]
          omega
        have hFne_big : Fne.length > H.length * (fact w * (r - 1) ^ w) := by
          have hfp : fact (w + 1) * (r - 1) ^ (w + 1) = (w + 1) * (r - 1) * (fact w * (r - 1) ^ w) := by
            simp only [fact, Nat.pow_succ]; ac_rfl
          rw [hfp] at hFbig
          by_cases hnil : [] ∈ F
          · have hDne : D.length ≠ r - 1 := fun heq => hnil_case ⟨hnil, heq⟩
            have hDle : D.length ≤ r - 2 := by omega
            have hHle : H.length ≤ (w + 1) * (r - 2) := Nat.le_trans hHlen (Nat.mul_le_mul_left (w + 1) hDle)
            have hpos : fact w * (r - 1) ^ w ≥ 1 := Nat.mul_pos (fact_pos w) (Nat.pow_pos (by omega))
            have hstep : (w + 1) * (r - 2) + 1 ≤ (w + 1) * (r - 1) := by
              have h1 : (w + 1) * (r - 2) + (w + 1) * 1 = (w + 1) * (r - 1) := by
                rw [← Nat.mul_add]; congr 1; omega
              omega
            have hmul : ((w + 1) * (r - 2) + 1) * (fact w * (r - 1) ^ w) ≤
                        ((w + 1) * (r - 1)) * (fact w * (r - 1) ^ w) :=
              Nat.mul_le_mul_right _ hstep
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have hmulH : H.length * (fact w * (r - 1) ^ w) ≤ (w + 1) * (r - 2) * (fact w * (r - 1) ^ w) :=
              Nat.mul_le_mul_right _ hHle
            simp only [hnil, ↓reduceIte] at hFne_len
            omega
          · have hDle : D.length ≤ r - 1 := by omega
            have hHle : H.length ≤ (w + 1) * (r - 1) := Nat.le_trans hHlen (Nat.mul_le_mul_left (w + 1) hDle)
            have hmulH : H.length * (fact w * (r - 1) ^ w) ≤ (w + 1) * (r - 1) * (fact w * (r - 1) ^ w) :=
              Nat.mul_le_mul_right _ hHle
            simp only [hnil, ↓reduceIte, Nat.sub_zero] at hFne_len
            omega
        have hFne_ne : Fne ≠ [] := by
          intro hempty; rw [hempty] at hFne_big; simp at hFne_big
        have hHhit : ∀ A ∈ Fne, ∃ x ∈ H, x ∈ A := by
          intro A hA
          rcases hDhit A hA (hFne_nonempty A hA) with ⟨B, hBD, x, hxA, hxB⟩
          exact ⟨x, List.mem_flatMap.mpr ⟨B, hBD, hxB⟩, hxA⟩
        rcases exists_heavy_elem Fne hFne_ne hFne_nonempty H hHhit with ⟨x, _, hheavy⟩
        -- Extract `Fx := Fne.filter (x ∈ ·)` and strip `x` to form `F'` of size `> fact w * (r - 1) ^ w`!
        let Fx := Fne.filter (fun A => decide (x ∈ A))
        let F' := Fx.map (fun A => A.filter (fun y => !(y == x)))
        have hFx_big : Fx.length > fact w * (r - 1) ^ w := by
          rcases Nat.lt_or_ge (fact w * (r - 1) ^ w) Fx.length with hlt | hge
          · exact hlt
          · exfalso
            have hmul : H.length * (Fne.filter (fun A => decide (x ∈ A))).length ≤ H.length * (fact w * (r - 1) ^ w) :=
              Nat.mul_le_mul_left H.length hge
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hFne_big (Nat.le_trans hheavy hmul))
        -- Stripping `x` is injective on sorted sets containing `x`!
        have hstrip_inj : ∀ A ∈ Fx, ∀ B ∈ Fx, A.filter (fun y => !(y == x)) = B.filter (fun y => !(y == x)) → A = B := by
          intro A hA B hB heq
          have hAF : A ∈ F := (List.mem_filter.mp (List.mem_filter.mp hA).1).1
          have hBF : B ∈ F := (List.mem_filter.mp (List.mem_filter.mp hB).1).1
          have hxA : x ∈ A := of_decide_eq_true (List.mem_filter.mp hA).2
          have hxB : x ∈ B := of_decide_eq_true (List.mem_filter.mp hB).2
          apply sorted_ext A B (hFw A hAF).1 (hFw B hBF).1
          intro y
          by_cases hyx : y = x
          · subst hyx; exact ⟨fun _ => hxB, fun _ => hxA⟩
          · have h1 : y ∈ A.filter (fun z => !(z == x)) ↔ y ∈ A := by simp [List.mem_filter, hyx]
            have h2 : y ∈ B.filter (fun z => !(z == x)) ↔ y ∈ B := by simp [List.mem_filter, hyx]
            rw [← h1, heq, h2]
        have hF'_nd : F'.Nodup := by
          have hFx_nd : Fx.Nodup := list_nodup_filter _ Fne hFne_nd
          have hgen : ∀ (L : List SSet), L.Nodup → (∀ A ∈ L, ∀ B ∈ L, A.filter (fun y => !(y == x)) = B.filter (fun y => !(y == x)) → A = B) →
              (L.map (fun A => A.filter (fun y => !(y == x)))).Nodup := by
            intro L
            induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons A rest ihL =>
              intro hnd hinj
              rcases List.nodup_cons.mp hnd with ⟨hA, hrest⟩
              refine List.nodup_cons.mpr ⟨?_, ihL hrest (fun B1 h1 B2 h2 => hinj B1 (List.mem_cons_of_mem A h1) B2 (List.mem_cons_of_mem A h2))⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨B, hB, heq⟩
              have hBA := hinj B (List.mem_cons_of_mem A hB) A List.mem_cons_self heq
              subst hBA; exact hA hB
          exact hgen Fx hFx_nd hstrip_inj
        have hF'_w : ∀ S ∈ F', IsSorted S ∧ S.length ≤ w := by
          intro S hS
          rcases List.mem_map.mp hS with ⟨A, hA, rfl⟩
          have hAF : A ∈ F := (List.mem_filter.mp (List.mem_filter.mp hA).1).1
          have hxA : x ∈ A := of_decide_eq_true (List.mem_filter.mp hA).2
          have hAnd : A.Nodup := isSorted_nodup (hFw A hAF).1
          have hdrop : (A.filter (fun y => !(y == x))).length + 1 = A.length := by
            have hgen : ∀ (U : SSet), U.Nodup → x ∈ U → (U.filter (fun y => !(y == x))).length + 1 = U.length := by
              intro U
              induction U with
              | nil => intro _ hm; cases hm
              | cons u us ihU =>
                intro hnd hm
                rcases List.nodup_cons.mp hnd with ⟨hu, hus⟩
                simp only [List.filter_cons, List.length_cons]
                rcases List.mem_cons.mp hm with rfl | hmr
                · have hfilt : us.filter (fun y => !(y == x)) = us := by
                    have haux : ∀ R : SSet, x ∉ R → R.filter (fun y => !(y == x)) = R := by
                      intro R; induction R with
                      | nil => intro _; rfl
                      | cons z zs ihz =>
                        intro hnot
                        have hne : z ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
                        have hbeq : (z == x) = false := beq_false_of_ne hne
                        simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                        congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
                    exact haux us hu
                  simp [hfilt]
                · have hne : u ≠ x := fun heq => hu (heq ▸ hmr)
                  have hbeq : (u == x) = false := beq_false_of_ne hne
                  simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
                  have := ihU hus hmr; omega
            exact hgen A hAnd hxA
          exact ⟨isSorted_filter _ A (hFw A hAF).1, by have := (hFw A hAF).2; omega⟩
        rcases ih F' hF'_nd hF'_w (by simp only [F', List.length_map]; exact hFx_big) with ⟨P', K', hP'len, hP'sub, hK's, hP'nd, hK'in, hP'sf⟩
        -- Lift `P'` back to `P := P'.map (sInsert x)` and `K := sInsert x K'`!
        have hlift_mem : ∀ S ∈ P', sInsert x S ∈ F ∧ x ∉ S := by
          intro S hS
          rcases List.mem_map.mp (hP'sub S hS) with ⟨A, hA, rfl⟩
          have hAF : A ∈ F := (List.mem_filter.mp (List.mem_filter.mp hA).1).1
          have hxA : x ∈ A := of_decide_eq_true (List.mem_filter.mp hA).2
          have heq : sInsert x (A.filter (fun y => !(y == x))) = A := by
            apply sorted_ext _ A (isSorted_sInsert x _ (isSorted_filter _ A (hFw A hAF).1)) (hFw A hAF).1
            intro y
            simp only [mem_sInsert, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne]
            constructor
            · rintro (rfl | ⟨hyA, _⟩); exact hxA; exact hyA
            · intro hyA; by_cases hyx : y = x; exact Or.inl hyx; exact Or.inr ⟨hyA, hyx⟩
          rw [heq]
          exact ⟨hAF, by simp [List.mem_filter]⟩
        refine ⟨P'.map (sInsert x), sInsert x K', by simp [hP'len], ?_, isSorted_sInsert x K' hK's, ?_, ?_, ?_⟩
        · intro A hA
          rcases List.mem_map.mp hA with ⟨S, hS, rfl⟩
          exact (hlift_mem S hS).1
        · -- Nodup of `P'.map (sInsert x)`
          have hgen : ∀ (L : List SSet), L.Nodup → (∀ S ∈ L, IsSorted S ∧ x ∉ S) → (L.map (sInsert x)).Nodup := by
            intro L
            induction L with
            | nil => intro _ _; exact List.nodup_nil
            | cons S rest ihL =>
              intro hnd hsnot
              rcases List.nodup_cons.mp hnd with ⟨hS, hrest⟩
              refine List.nodup_cons.mpr ⟨?_, ihL hrest (fun T hT => hsnot T (List.mem_cons_of_mem S hT))⟩
              intro hm
              rcases List.mem_map.mp hm with ⟨T, hT, heq⟩
              have hST : S = T := by
                apply sorted_ext S T (hsnot S List.mem_cons_self).1 (hsnot T (List.mem_cons_of_mem S hT)).1
                intro y
                have hiff : y ∈ sInsert x S ↔ y ∈ sInsert x T := by rw [heq]
                rw [mem_sInsert, mem_sInsert] at hiff
                have hxS := (hsnot S List.mem_cons_self).2
                have hxT := (hsnot T (List.mem_cons_of_mem S hT)).2
                constructor
                · intro hyS
                  have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
                  rcases hiff.mp (Or.inr hyS) with rfl | hyT
                  · exact absurd rfl hyx
                  · exact hyT
                · intro hyT
                  have hyx : y ≠ x := fun h => hxT (h ▸ hyT)
                  rcases hiff.mpr (Or.inr hyT) with rfl | hyS
                  · exact absurd rfl hyx
                  · exact hyS
              subst hST; exact hS hT
          exact hgen P' hP'nd (fun S hS => ⟨(hF'_w S (hP'sub S hS)).1, (hlift_mem S hS).2⟩)
        · -- Core inclusion: `∀ A ∈ P'.map (sInsert x), ∀ y ∈ sInsert x K', y ∈ A`
          intro A hA y hy
          rcases List.mem_map.mp hA with ⟨S, hS, rfl⟩
          rw [mem_sInsert] at hy ⊢
          rcases hy with rfl | hyK
          · exact Or.inl rfl
          · exact Or.inr (hK'in S hS y hyK)
        · -- Pairwise disjointness outside `sInsert x K'`
          intro A hA B hB hne y hyA hyB
          rcases List.mem_map.mp hA with ⟨S, hS, rfl⟩
          rcases List.mem_map.mp hB with ⟨T, hT, rfl⟩
          have hSTne : S ≠ T := fun heq => hne (by rw [heq])
          rw [mem_sInsert] at hyA hyB ⊢
          rcases hyA with rfl | hyS
          · exact Or.inl rfl
          · rcases hyB with rfl | hyT
            · exact Or.inl rfl
            · exact Or.inr (hP'sf S hS T hT hSTne y hyS hyT)

/-! ==========================================================================
    SECTION 3: MONOTONE CIRCUITS, POSITIVE CLIQUE INPUTS, AND NEGATIVE
               `(k - 1)`-COLORING INPUTS (EXACT COUNTING & INDEPENDENCE)
    ========================================================================== -/

theorem list_filter_congr {α : Type} (p q : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, h a List.mem_cons_self]
    cases q a <;> simp [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

abbrev Graph := Nat → Nat → Bool

inductive MonGate where
  | edge (u v : Nat)
  | mOr  (i j : Nat)
  | mAnd (i j : Nat)
  deriving Repr, DecidableEq

abbrev MonCirc := List MonGate

def evalMonGate (vals : List Bool) (G : Graph) : MonGate → Bool
  | MonGate.edge u v => G u v
  | MonGate.mOr i j  => vals.getD i false || vals.getD j false
  | MonGate.mAnd i j => vals.getD i false && vals.getD j false

def evalWiresAux : List MonGate → Graph → List Bool → List Bool
  | [], _, vals => vals
  | g :: rest, G, vals => evalWiresAux rest G (vals ++ [evalMonGate vals G g])

def evalWires (C : MonCirc) (G : Graph) : List Bool :=
  evalWiresAux C G []

def evalMonCirc (C : MonCirc) (G : Graph) : Bool :=
  (evalWires C G).getLastD false

/-- A monotone clique indicator for a vertex set `U`: true iff every distinct pair
    in `U` is connected by an edge in `G`. -/
def evalTerm (U : SSet) (G : Graph) : Bool :=
  U.all (fun a => U.all (fun b => if a == b then true else G a b))

/-- A DNF-of-cliques approximator family `F`: true iff some `U ∈ F` is a clique in `G`. -/
def evalFamily (F : List SSet) (G : Graph) : Bool :=
  F.any (fun U => evalTerm U G)

theorem evalTerm_subset (K U : SSet) (G : Graph) (hsub : ∀ x ∈ K, x ∈ U)
    (hU : evalTerm U G = true) : evalTerm K G = true := by
  simp only [evalTerm, List.all_eq_true] at hU ⊢
  intro a ha b hb
  exact hU a (hsub a ha) b (hsub b hb)

theorem evalTerm_sUnion (A B : SSet) (G : Graph)
    (hU : evalTerm (sUnion A B) G = true) :
    evalTerm A G = true ∧ evalTerm B G = true := by
  exact ⟨evalTerm_subset A (sUnion A B) G (fun x hx => (mem_sUnion x A B).mpr (Or.inl hx)) hU,
         evalTerm_subset B (sUnion A B) G (fun x hx => (mem_sUnion x A B).mpr (Or.inr hx)) hU⟩

theorem evalFamily_nil (G : Graph) : evalFamily [] G = false := rfl

theorem evalFamily_mem_true (F : List SSet) (G : Graph) (U : SSet) (hU : U ∈ F)
    (ht : evalTerm U G = true) : evalFamily F G = true :=
  List.any_eq_true.mpr ⟨U, hU, ht⟩

/-! ### 3A. Positive Test Inputs: `k`-Cliques (`kSubsets n k` and `cliqueGraph`) -/

def cliqueGraph (n : Nat) (S : SSet) : Graph :=
  fun u v => decide (u < n ∧ v < n ∧ u ≠ v ∧ u ∈ S ∧ v ∈ S)

theorem cliqueGraph_symm (n : Nat) (S : SSet) (u v : Nat) :
    cliqueGraph n S u v = cliqueGraph n S v u := by
  simp only [cliqueGraph]
  by_cases h : u < n ∧ v < n ∧ u ≠ v ∧ u ∈ S ∧ v ∈ S
  · have h' : v < n ∧ u < n ∧ v ≠ u ∧ v ∈ S ∧ u ∈ S := ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩
    simp [h, h']
  · have h' : ¬(v < n ∧ u < n ∧ v ≠ u ∧ v ∈ S ∧ u ∈ S) := fun hc =>
      h ⟨hc.2.1, hc.1, Ne.symm hc.2.2.1, hc.2.2.2.2, hc.2.2.2.1⟩
    simp [h, h']

theorem evalTerm_cliqueGraph_of_subset (n : Nat) (U S : SSet)
    (hUn : ∀ x ∈ U, x < n) (hsub : ∀ x ∈ U, x ∈ S) :
    evalTerm U (cliqueGraph n S) = true := by
  simp only [evalTerm, List.all_eq_true]
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  · have hbeq : (a == b) = false := beq_false_of_ne hab
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, cliqueGraph, decide_eq_true_eq]
    exact ⟨hUn a ha, hUn b hb, hab, hsub a ha, hsub b hb⟩

theorem subset_of_evalTerm_cliqueGraph (n : Nat) (U S : SSet)
    (hlen : U.length ≥ 2) (hnd : U.Nodup)
    (ht : evalTerm U (cliqueGraph n S) = true) :
    ∀ x ∈ U, x ∈ S := by
  simp only [evalTerm, List.all_eq_true] at ht
  intro x hx
  -- Since `U.length ≥ 2` and `U.Nodup`, there exists `y ∈ U` with `y ≠ x`!
  have hex : ∃ y ∈ U, y ≠ x := by
    cases U with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
        rcases List.nodup_cons.mp hnd with ⟨ha, _⟩
        by_cases hax : a = x
        · refine ⟨b, List.mem_cons_of_mem a List.mem_cons_self, ?_⟩
          intro hbx; subst hax; subst hbx; exact ha List.mem_cons_self
        · exact ⟨a, List.mem_cons_self, hax⟩
  rcases hex with ⟨y, hy, hyx⟩
  have hxy : x ≠ y := Ne.symm hyx
  have hbeq : (x == y) = false := beq_false_of_ne hxy
  have h1 := ht x hx y hy
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, cliqueGraph, decide_eq_true_eq] at h1
  exact h1.2.2.2.1

/-- Canonical list of all `k`-element sorted subsets of `{0, ..., n - 1}`. -/
def kSubsets : Nat → Nat → List SSet
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 => kSubsets n (k + 1) ++ (kSubsets n k).map (fun S => S ++ [n])

theorem kSubsets_length (n k : Nat) : (kSubsets n k).length = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [kSubsets, List.length_append, List.length_map, choose, ih]

theorem kSubsets_props (n k : Nat) :
    ∀ S ∈ kSubsets n k, IsSorted S ∧ S.length = k ∧ ∀ x ∈ S, x < n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      intro S hS
      simp only [kSubsets, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Pairwise.nil, rfl, fun _ hm => by cases hm⟩
    | succ k' =>
      intro S hS; simp [kSubsets] at hS
  | succ n' ih =>
    cases k with
    | zero =>
      intro S hS
      simp only [kSubsets, List.mem_singleton] at hS
      subst hS
      exact ⟨List.Pairwise.nil, rfl, fun _ hm => by cases hm⟩
    | succ k' =>
      intro S hS
      simp only [kSubsets, List.mem_append, List.mem_map] at hS
      rcases hS with h1 | ⟨T, hT, rfl⟩
      · rcases ih (k' + 1) S h1 with ⟨hs, hl, hlt⟩
        exact ⟨hs, hl, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩
      · rcases ih k' T hT with ⟨hs, hl, hlt⟩
        refine ⟨?_, by simp [hl], ?_⟩
        · -- `T ++ [n']` is sorted because `T` is sorted and all elements of `T` are `< n'`!
          have hgen : ∀ (L : SSet), IsSorted L → (∀ x ∈ L, x < n') → IsSorted (L ++ [n']) := by
            intro L
            induction L with
            | nil => intro _ _; exact List.pairwise_singleton _ _
            | cons a rest ihL =>
              intro hL hltL
              rcases List.pairwise_cons.mp hL with ⟨ha, hrest⟩
              simp only [List.cons_append]
              refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ihL hrest (fun x hx => hltL x (List.mem_cons_of_mem a hx))⟩
              rcases List.mem_append.mp hy with hyr | hyn
              · exact ha y hyr
              · simp only [List.mem_singleton] at hyn; subst hyn; exact hltL a List.mem_cons_self
          exact hgen T hs hlt
        · intro x hx
          rcases List.mem_append.mp hx with hxT | hxn
          · exact Nat.lt_succ_of_lt (hlt x hxT)
          · simp only [List.mem_singleton] at hxn; subst hxn; omega

/-- Exact count of `k`-subsets of `[0..n-1]` containing a fixed sorted set `U ⊆ [0..n-1]`. -/
theorem count_kSubsets_containing_eq :
    ∀ (n k : Nat) (U : SSet), IsSorted U → (∀ x ∈ U, x < n) →
      ((kSubsets n k).filter (fun S => U.all (fun x => decide (x ∈ S)))).length =
        if U.length ≤ k then choose (n - U.length) (k - U.length) else 0 := by
  intro n
  induction n with
  | zero =>
    intro k U _ hUn
    have hU : U = [] := by
      cases U with
      | nil => rfl
      | cons x _ => have := hUn x List.mem_cons_self; omega
    subst hU
    cases k with
    | zero => simp [kSubsets, choose]
    | succ k' => simp [kSubsets, choose]
  | succ n' ih =>
    intro k U hUs hUn
    cases k with
    | zero =>
      cases U with
      | nil => simp [kSubsets, choose]
      | cons x rest => simp [kSubsets]
    | succ k' =>
      simp only [kSubsets, List.filter_append, List.length_append]
      by_cases hnU : n' ∈ U
      · -- First part (`kSubsets n' (k'+1)`): no set contains `n'`, so filter is `[]`!
        have hpart1 : ((kSubsets n' (k' + 1)).filter (fun S => U.all (fun x => decide (x ∈ S)))).length = 0 := by
          have hall : ∀ S ∈ kSubsets n' (k' + 1), U.all (fun x => decide (x ∈ S)) = false := by
            intro S hS
            have hnS : n' ∉ S := fun hm => by
              have := (kSubsets_props n' (k' + 1) S hS).2.2 n' hm; omega
            have hnot : ¬(U.all (fun x => decide (x ∈ S)) = true) := by
              intro ht
              have := of_decide_eq_true (List.all_eq_true.mp ht n' hnU)
              exact hnS this
            cases hb : U.all (fun x => decide (x ∈ S))
            · rfl
            · exact absurd hb hnot
          have hnil : (kSubsets n' (k' + 1)).filter (fun S => U.all (fun x => decide (x ∈ S))) = [] := by
            cases hf : (kSubsets n' (k' + 1)).filter (fun S => U.all (fun x => decide (x ∈ S))) with
            | nil => rfl
            | cons S _ =>
              have hmem : S ∈ (kSubsets n' (k' + 1)).filter (fun S => U.all (fun x => decide (x ∈ S))) := by
                rw [hf]; exact List.mem_cons_self
              rcases List.mem_filter.mp hmem with ⟨hS, hok⟩
              rw [hall S hS] at hok; cases hok
          simp [hnil]
        -- Second part: `S ++ [n']` contains `U` iff `S` contains `U' := U.filter (· != n')`!
        let U' := U.filter (fun x => !(x == n'))
        have hU's : IsSorted U' := isSorted_filter _ U hUs
        have hU'n : ∀ x ∈ U', x < n' := by
          intro x hx
          rcases List.mem_filter.mp hx with ⟨hxU, hne⟩
          have hxlt := hUn x hxU
          have hxne : x ≠ n' := by
            intro heq; subst heq; simp at hne
          omega
        have hU'len : U'.length + 1 = U.length := by
          have hgen : ∀ (L : SSet), L.Nodup → n' ∈ L → (L.filter (fun x => !(x == n'))).length + 1 = L.length := by
            intro L; induction L with
            | nil => intro _ hm; cases hm
            | cons a rest ihL =>
              intro hnd hm
              rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
              simp only [List.filter_cons, List.length_cons]
              rcases List.mem_cons.mp hm with rfl | hmr
              · have haux : ∀ R : SSet, n' ∉ R → R.filter (fun x => !(x == n')) = R := by
                  intro R; induction R with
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
                have := ihL hrest hmr; omega
          exact hgen U (isSorted_nodup hUs) hnU
        have hmap_filt :
            (((kSubsets n' k').map (fun S => S ++ [n'])).filter (fun S => U.all (fun x => decide (x ∈ S)))).length =
            ((kSubsets n' k').filter (fun S => U'.all (fun x => decide (x ∈ S)))).length := by
          rw [List.filter_map, List.length_map]
          congr 1
          apply list_filter_congr
          intro S _
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.all_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h x hx
            rcases List.mem_filter.mp hx with ⟨hxU, hne⟩
            have hxne : x ≠ n' := by intro heq; subst heq; simp at hne
            rcases h x hxU with hxS | rfl
            · exact hxS
            · exact absurd rfl hxne
          · intro h x hx
            by_cases hxn : x = n'
            · exact Or.inr hxn
            · refine Or.inl (h x (List.mem_filter.mpr ⟨hx, ?_⟩))
              have hbeq : (x == n') = false := beq_false_of_ne hxn
              simp [hbeq]
        rw [hpart1, Nat.zero_add, hmap_filt, ih k' U' hU's hU'n]
        by_cases hle : U.length ≤ k' + 1
        · have hle' : U'.length ≤ k' := by omega
          simp only [hle, hle', ↓reduceIte]
          have h1 : n' - U'.length = n' + 1 - U.length := by omega
          have h2 : k' - U'.length = k' + 1 - U.length := by omega
          rw [h1, h2]
        · have hle' : ¬(U'.length ≤ k') := by omega
          simp [hle, hle']
      · -- Case `n' ∉ U`: every `x ∈ U` satisfies `x < n'`!
        have hUn' : ∀ x ∈ U, x < n' := by
          intro x hx
          have hxlt := hUn x hx
          have hxne : x ≠ n' := fun heq => hnU (heq ▸ hx)
          omega
        have hmap_filt :
            (((kSubsets n' k').map (fun S => S ++ [n'])).filter (fun S => U.all (fun x => decide (x ∈ S)))).length =
            ((kSubsets n' k').filter (fun S => U.all (fun x => decide (x ∈ S)))).length := by
          rw [List.filter_map, List.length_map]
          congr 1
          apply list_filter_congr
          intro S _
          apply Bool.eq_iff_iff.mpr
          simp only [Function.comp_apply, List.all_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h x hx
            rcases h x hx with hxS | rfl
            · exact hxS
            · exact absurd hx hnU
          · intro h x hx; exact Or.inl (h x hx)
        rw [hmap_filt, ih (k' + 1) U hUs hUn', ih k' U hUs hUn']
        by_cases hle1 : U.length ≤ k'
        · have hle2 : U.length ≤ k' + 1 := by omega
          simp only [hle1, hle2, ↓reduceIte]
          -- `choose (n' - r) (k' + 1 - r) + choose (n' - r) (k' - r) = choose (n' + 1 - r) (k' + 1 - r)`
          have hnr : n' + 1 - U.length = (n' - U.length) + 1 := by
            have hUle : U.length ≤ n' := by
              -- Every element of sorted `U` is `< n'`, so `U.length ≤ n'`!
              have hlen_lt : ∀ (m : Nat) (L : SSet), IsSorted L → (∀ x ∈ L, x < m) → L.length ≤ m := by
                intro m
                induction m with
                | zero =>
                  intro L _ hlt
                  cases L with
                  | nil => simp
                  | cons x _ => have := hlt x List.mem_cons_self; omega
                | succ m' ihm =>
                  intro L hLs hlt
                  have hsub := ihm (L.filter (fun x => !(x == m'))) (isSorted_filter _ L hLs) (by
                    intro x hx; rcases List.mem_filter.mp hx with ⟨hxL, hne⟩
                    have := hlt x hxL; have hxne : x ≠ m' := by intro heq; subst heq; simp at hne
                    omega)
                  by_cases hmL : m' ∈ L
                  · have hdrop : (L.filter (fun x => !(x == m'))).length + 1 = L.length := by
                      have hgen : ∀ (R : SSet), R.Nodup → m' ∈ R → (R.filter (fun x => !(x == m'))).length + 1 = R.length := by
                        intro R; induction R with
                        | nil => intro _ hm; cases hm
                        | cons a rest ihR =>
                          intro hnd hm
                          rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
                          simp only [List.filter_cons, List.length_cons]
                          rcases List.mem_cons.mp hm with rfl | hmr
                          · have haux : ∀ Q : SSet, m' ∉ Q → Q.filter (fun x => !(x == m')) = Q := by
                              intro Q; induction Q with
                              | nil => intro _; rfl
                              | cons z zs ihz =>
                                intro hnot
                                have hne : z ≠ m' := fun heq => hnot (heq ▸ List.mem_cons_self)
                                have hbeq : (z == m') = false := beq_false_of_ne hne
                                simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                                congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
                            simp [haux rest ha]
                          · have hne : a ≠ m' := fun heq => ha (heq ▸ hmr)
                            have hbeq : (a == m') = false := beq_false_of_ne hne
                            simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
                            have := ihR hrest hmr; omega
                      exact hgen L (isSorted_nodup hLs) hmL
                    omega
                  · have heq : L.filter (fun x => !(x == m')) = L := by
                      have haux : ∀ Q : SSet, m' ∉ Q → Q.filter (fun x => !(x == m')) = Q := by
                        intro Q; induction Q with
                        | nil => intro _; rfl
                        | cons z zs ihz =>
                          intro hnot
                          have hne : z ≠ m' := fun heq => hnot (heq ▸ List.mem_cons_self)
                          have hbeq : (z == m') = false := beq_false_of_ne hne
                          simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                          congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
                      exact haux L hmL
                    rw [heq] at hsub; omega
              exact hlen_lt n' U hUs hUn'
            omega
          have hkr : k' + 1 - U.length = (k' - U.length) + 1 := by omega
          rw [hnr, hkr]
          rfl
        · by_cases hle2 : U.length ≤ k' + 1
          · have heq : U.length = k' + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            rw [heq]; simp [choose]
          · simp [hle1, hle2]

/-- Consequence: for any sorted `U ⊆ [0..n-1]` of size `≥ r` (`r ≤ k ≤ n`),
    at most `choose (n - r) (k - r)` `k`-subsets of `[0..n-1]` contain `U`. -/
theorem count_kSubsets_containing_le (n k r : Nat) (hkn : k ≤ n) (U : SSet)
    (hUs : IsSorted U) (hUn : ∀ x ∈ U, x < n) (hUlen : U.length ≥ r) :
    ((kSubsets n k).filter (fun S => U.all (fun x => decide (x ∈ S)))).length ≤
      choose (n - r) (k - r) := by
  rw [count_kSubsets_containing_eq n k U hUs hUn]
  by_cases hle : U.length ≤ k
  · simp only [hle, ↓reduceIte]
    exact choose_sub_antitone n k hkn r U.length hUlen hle
  · simp [hle]

/-! ### 3B. Negative Test Inputs: `(k - 1)`-Colorings, Exact Factorization, and Sunflower FP Bound -/

/-- A coloring `f : List Nat` of `[0..n-1]` defines a `(k - 1)`-partite graph with
    edges between vertices of distinct colors. -/
def colorGraph (n : Nat) (f : List Nat) : Graph :=
  fun u v => decide (u < n ∧ v < n ∧ u ≠ v ∧ f.getD u 0 ≠ f.getD v 0)

/-- `allDiffOn U f`: `f` assigns pairwise distinct colors to all vertices in `U`. -/
def allDiffOn (U : SSet) (f : List Nat) : Bool :=
  U.all (fun a => U.all (fun b => if a == b then true else !(f.getD a 0 == f.getD b 0)))

theorem evalTerm_colorGraph_eq_allDiffOn (n : Nat) (U : SSet) (f : List Nat)
    (hUn : ∀ x ∈ U, x < n) :
    evalTerm U (colorGraph n f) = allDiffOn U f := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalTerm, allDiffOn, List.all_eq_true]
  constructor
  · intro h a ha b hb
    have h1 := h a ha b hb
    by_cases hab : a = b
    · subst hab; simp
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, colorGraph, decide_eq_true_eq] at h1 ⊢
      have hne : (f.getD a 0 == f.getD b 0) = false := beq_false_of_ne h1.2.2.2
      rw [hne]; rfl
  · intro h a ha b hb
    have h1 := h a ha b hb
    by_cases hab : a = b
    · subst hab; simp
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, colorGraph, decide_eq_true_eq] at h1 ⊢
      have hne : f.getD a 0 ≠ f.getD b 0 := by
        intro heq; rw [heq] at h1; simp at h1
      exact ⟨hUn a ha, hUn b hb, hab, hne⟩

/-- Pigeonhole Principle: a `c`-coloring (`∀ v < n, f[v] < c`) has NO `(c + 1)`-clique! -/
theorem colorGraph_no_k_clique (n c : Nat) (f : List Nat)
    (hf : ∀ v < n, f.getD v 0 < c) (S : SSet)
    (hSnd : S.Nodup) (hSn : ∀ x ∈ S, x < n) (hSlen : S.length > c) :
    evalTerm S (colorGraph n f) = false := by
  cases hb : evalTerm S (colorGraph n f)
  · rfl
  · exfalso
    have ht : evalTerm S (colorGraph n f) = true := hb
    rw [evalTerm_colorGraph_eq_allDiffOn n S f hSn] at ht
    -- `S.map (fun v => f.getD v 0)` is a `Nodup` list of elements `< c`, so length `≤ c`!
    have hmap_nd : (S.map (fun v => f.getD v 0)).Nodup := by
      have hinj : ∀ a ∈ S, ∀ b ∈ S, f.getD a 0 = f.getD b 0 → a = b := by
        intro a ha b hb heq
        by_cases hab : a = b
        · exact hab
        · exfalso
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp ht a ha) b hb
          have hbeq : (a == b) = false := beq_false_of_ne hab
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, heq, beq_self_eq_true, Bool.not_true] at h1
      have hgen : ∀ (L : SSet), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f.getD a 0 = f.getD b 0 → a = b) →
          (L.map (fun v => f.getD v 0)).Nodup := by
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
      exact hgen S hSnd hinj
    have hmap_lt : ∀ col ∈ S.map (fun v => f.getD v 0), col < c := by
      intro col hcol
      rcases List.mem_map.mp hcol with ⟨v, hv, rfl⟩
      exact hf v (hSn v hv)
    -- Any `Nodup` list of natural numbers `< c` has length `≤ c`!
    have hphp : ∀ (m : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < m) → L.length ≤ m := by
      intro m; induction m with
      | zero =>
        intro L _ hlt
        cases L with
        | nil => simp
        | cons x _ => have := hlt x List.mem_cons_self; omega
      | succ m' ihm =>
        intro L hnd hlt
        have hsub := ihm (L.filter (fun x => !(x == m'))) (list_nodup_filter _ L hnd) (by
          intro x hx; rcases List.mem_filter.mp hx with ⟨hxL, hne⟩
          have := hlt x hxL; have hxne : x ≠ m' := by intro heq; subst heq; simp at hne
          omega)
        by_cases hmL : m' ∈ L
        · have hdrop : (L.filter (fun x => !(x == m'))).length + 1 = L.length := by
            have hgen : ∀ (R : List Nat), R.Nodup → m' ∈ R → (R.filter (fun x => !(x == m'))).length + 1 = R.length := by
              intro R; induction R with
              | nil => intro _ hm; cases hm
              | cons a rest ihR =>
                intro hnd' hm
                rcases List.nodup_cons.mp hnd' with ⟨ha, hrest⟩
                simp only [List.filter_cons, List.length_cons]
                rcases List.mem_cons.mp hm with rfl | hmr
                · have haux : ∀ Q : List Nat, m' ∉ Q → Q.filter (fun x => !(x == m')) = Q := by
                    intro Q; induction Q with
                    | nil => intro _; rfl
                    | cons z zs ihz =>
                      intro hnot
                      have hne : z ≠ m' := fun heq => hnot (heq ▸ List.mem_cons_self)
                      have hbeq : (z == m') = false := beq_false_of_ne hne
                      simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                      congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
                  simp [haux rest ha]
                · have hne : a ≠ m' := fun heq => ha (heq ▸ hmr)
                  have hbeq : (a == m') = false := beq_false_of_ne hne
                  simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
                  have := ihR hrest hmr; omega
            exact hgen L hnd hmL
          omega
        · have heq : L.filter (fun x => !(x == m')) = L := by
            have haux : ∀ Q : List Nat, m' ∉ Q → Q.filter (fun x => !(x == m')) = Q := by
              intro Q; induction Q with
              | nil => intro _; rfl
              | cons z zs ihz =>
                intro hnot
                have hne : z ≠ m' := fun heq => hnot (heq ▸ List.mem_cons_self)
                have hbeq : (z == m') = false := beq_false_of_ne hne
                simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
            exact haux L hmL
          rw [heq] at hsub; omega
    have hle := hphp c (S.map (fun v => f.getD v 0)) hmap_nd hmap_lt
    simp only [List.length_map] at hle
    omega

/-- All `c`-colorings of `[0..n-1]` extending a partial assignment `fix : Nat → Option Nat`. -/
def extColorings (c : Nat) : Nat → (Nat → Option Nat) → List (List Nat)
  | 0, _ => [[]]
  | n + 1, fix =>
    match fix 0 with
    | some col => (extColorings c n (fun v => fix (v + 1))).map (fun rest => col :: rest)
    | none     => (List.range c).flatMap (fun col => (extColorings c n (fun v => fix (v + 1))).map (fun rest => col :: rest))

/-- All `c ^ n` unconstrained colorings of `[0..n-1]`. -/
def allColorings (c n : Nat) : List (List Nat) :=
  extColorings c n (fun _ => none)

theorem allColorings_length (c n : Nat) : (allColorings c n).length = c ^ n := by
  unfold allColorings
  induction n with
  | zero => simp [extColorings]
  | succ n' ih =>
    simp only [extColorings]
    have hflat : ∀ (L : List Nat) (M : List (List Nat)),
        (L.flatMap (fun col => M.map (fun rest => col :: rest))).length = L.length * M.length := by
      intro L M
      induction L with
      | nil => simp
      | cons x xs ihL =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]
        omega
    rw [hflat, List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

theorem extColorings_props (c : Nat) :
    ∀ (n : Nat) (fix : Nat → Option Nat) (f : List Nat),
      f ∈ extColorings c n fix →
        f.length = n ∧
        (∀ v < n, ∀ col, fix v = some col → f.getD v 0 = col) ∧
        (∀ v < n, fix v = none → f.getD v 0 < c) := by
  intro n
  induction n with
  | zero =>
    intro fix f hf
    simp only [extColorings, List.mem_singleton] at hf
    subst hf
    exact ⟨rfl, fun _ hv => by omega, fun _ hv => by omega⟩
  | succ n' ih =>
    intro fix f hf
    simp only [extColorings] at hf
    cases h0 : fix 0 with
    | some col =>
      simp only [h0, List.mem_map] at hf
      rcases hf with ⟨rest, hrest, rfl⟩
      rcases ih (fun v => fix (v + 1)) rest hrest with ⟨hlen, hfix, hnone⟩
      refine ⟨by simp [hlen], fun v hv col' hfv => ?_, fun v hv hfv => ?_⟩
      · cases v with
        | zero => simp [h0] at hfv; subst hfv; rfl
        | succ v' => exact hfix v' (by omega) col' hfv
      · cases v with
        | zero => simp [h0] at hfv
        | succ v' => exact hnone v' (by omega) hfv
    | none =>
      simp only [h0, List.mem_flatMap, List.mem_map, List.mem_range] at hf
      rcases hf with ⟨col, hcol, rest, hrest, rfl⟩
      rcases ih (fun v => fix (v + 1)) rest hrest with ⟨hlen, hfix, hnone⟩
      refine ⟨by simp [hlen], fun v hv col' hfv => ?_, fun v hv hfv => ?_⟩
      · cases v with
        | zero => simp [h0] at hfv
        | succ v' => exact hfix v' (by omega) col' hfv
      · cases v with
        | zero => exact hcol
        | succ v' => exact hnone v' (by omega) hfv

theorem allColorings_lt (c n : Nat) (f : List Nat) (hf : f ∈ allColorings c n) :
    ∀ v < n, f.getD v 0 < c := by
  intro v hv
  exact (extColorings_props c n (fun _ => none) f hf).2.2 v hv rfl

/-- Helper: `DependsOn S P` means `P f` only depends on `{f.getD x 0 | x ∈ S}`. -/
def DependsOn (S : SSet) (P : List Nat → Bool) : Prop :=
  ∀ f g : List Nat, (∀ x ∈ S, f.getD x 0 = g.getD x 0) → P f = P g

def shiftSet (S : SSet) : SSet :=
  (S.filter (fun x => !(x == 0))).map (fun x => x - 1)

theorem mem_shiftSet (S : SSet) (v : Nat) : v ∈ shiftSet S ↔ (v + 1) ∈ S := by
  simp only [shiftSet, List.mem_map, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨x, ⟨hxS, hx0⟩, rfl⟩
    have : x - 1 + 1 = x := by omega
    rw [this]; exact hxS
  · intro h
    exact ⟨v + 1, ⟨h, by omega⟩, by omega⟩

theorem sum_list_mul_right {α : Type} (L : List α) (g : α → Nat) (k : Nat) :
    (L.map (fun x => g x * k)).sum = (L.map g).sum * k := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_list_mul_left {α : Type} (L : List α) (k : Nat) (g : α → Nat) :
    (L.map (fun x => k * g x)).sum = k * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem flatMap_filter_length {α β : Type} (L : List α) (F : α → List β) (p : β → Bool) :
    ((L.flatMap F).filter p).length = (L.map (fun x => ((F x).filter p).length)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

theorem sum_const_list (L : List Nat) (v : Nat) :
    (L.map (fun _ => v)).sum = L.length * v := by
  induction L with
  | nil => simp
  | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

/-- **Exact Conditional Independence Product Lemma (`ext_count_disjoint_and`):**
    Over `extColorings c n fix`, any two predicates `A` and `B` supported on
    disjoint sets `S` and `T` are EXACTLY statistically independent! -/
theorem ext_count_disjoint_and (c : Nat) :
    ∀ (n : Nat) (fix : Nat → Option Nat) (S T : SSet) (A B : List Nat → Bool),
      (∀ x ∈ S, x ∉ T) → DependsOn S A → DependsOn T B →
      ((extColorings c n fix).filter (fun f => A f && B f)).length * (extColorings c n fix).length =
      ((extColorings c n fix).filter A).length * ((extColorings c n fix).filter B).length := by
  intro n
  induction n with
  | zero =>
    intro fix S T A B _ _ _
    simp only [extColorings, List.filter_cons, List.filter_nil]
    cases A [] <;> cases B [] <;> simp
  | succ n' ih =>
    intro fix S T A B hdisj hA hB
    let fix' := fun v => fix (v + 1)
    let M := extColorings c n' fix'
    have hcons_depA : ∀ col : Nat, DependsOn (shiftSet S) (fun r => A (col :: r)) := by
      intro col f g hfg
      apply hA (col :: f) (col :: g)
      intro x hx
      cases x with
      | zero => rfl
      | succ v => exact hfg v ((mem_shiftSet S v).mpr hx)
    have hcons_depB : ∀ col : Nat, DependsOn (shiftSet T) (fun r => B (col :: r)) := by
      intro col f g hfg
      apply hB (col :: f) (col :: g)
      intro x hx
      cases x with
      | zero => rfl
      | succ v => exact hfg v ((mem_shiftSet T v).mpr hx)
    have hshift_disj : ∀ x ∈ shiftSet S, x ∉ shiftSet T := by
      intro x hxS hxT
      exact hdisj (x + 1) ((mem_shiftSet S x).mp hxS) ((mem_shiftSet T x).mp hxT)
    simp only [extColorings]
    cases h0 : fix 0 with
    | some col =>
      simp only [List.filter_map, List.length_map]
      exact ih fix' (shiftSet S) (shiftSet T) (fun r => A (col :: r)) (fun r => B (col :: r))
        hshift_disj (hcons_depA col) (hcons_depB col)
    | none =>
      have hMlen : ((List.range c).flatMap (fun col => M.map (fun r => col :: r))).length = c * M.length := by
        have hgen : ∀ (L : List Nat), (L.flatMap (fun col => M.map (fun r => col :: r))).length = L.length * M.length := by
          intro L; induction L with
          | nil => simp
          | cons _ rest ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
        rw [hgen, List.length_range]
      rw [hMlen]
      rw [flatMap_filter_length, flatMap_filter_length, flatMap_filter_length]
      have hsimp_map : ∀ (P : List Nat → Bool) (col : Nat),
          ((M.map (fun r => col :: r)).filter P).length = (M.filter (fun r => P (col :: r))).length := by
        intro P col; rw [List.filter_map, List.length_map]; rfl
      -- Now split on whether `0 ∈ S` or `0 ∉ S`!
      by_cases h0S : 0 ∈ S
      · -- Since `0 ∈ S` and `S ∩ T = ∅`, `0 ∉ T`, so `B (col :: r) = B (0 :: r)` is independent of `col`!
        have h0T : 0 ∉ T := hdisj 0 h0S
        have hBindep : ∀ col r, B (col :: r) = B (0 :: r) := by
          intro col r
          apply hB (col :: r) (0 :: r)
          intro x hx
          cases x with
          | zero => exact absurd hx h0T
          | succ _ => rfl
        have hBconst : ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter B).length)).sum =
            c * (M.filter (fun r => B (0 :: r))).length := by
          have hcongr : (List.range c).map (fun col => ((M.map (fun r => col :: r)).filter B).length) =
              (List.range c).map (fun _ => (M.filter (fun r => B (0 :: r))).length) := by
            apply List.map_congr_left
            intro col _
            rw [hsimp_map]
            congr 1
            apply list_filter_congr; intro r _; exact hBindep col r
          rw [hcongr, sum_const_list, List.length_range]
        rw [hBconst]
        -- LHS = `sum_col count(A_col && B_0) * (c * M.length)`
        --     = `c * sum_col (count(A_col && B_0) * M.length)`
        --     = `c * sum_col (count(A_col) * count(B_0))`
        --     = `(sum_col count(A_col)) * (c * count(B_0))`!
        have hstep1 :
            ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length)).sum * (c * M.length) =
            c * ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length * M.length)).sum := by
          rw [sum_list_mul_right]; ac_rfl
        rw [hstep1]
        have hcongrAB :
            (List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length * M.length) =
            (List.range c).map (fun col => ((M.map (fun r => col :: r)).filter A).length * (M.filter (fun r => B (0 :: r))).length) := by
          apply List.map_congr_left
          intro col _
          rw [hsimp_map, hsimp_map]
          have hih := ih fix' (shiftSet S) (shiftSet T) (fun r => A (col :: r)) (fun r => B (0 :: r))
            hshift_disj (hcons_depA col) (hcons_depB 0)
          have hfeq : M.filter (fun r => A (col :: r) && B (col :: r)) = M.filter (fun r => A (col :: r) && B (0 :: r)) := by
            apply list_filter_congr; intro r _; rw [hBindep col r]
          rw [hfeq]; exact hih
        rw [hcongrAB, sum_list_mul_right]; ac_rfl
      · -- `0 ∉ S`, so `A (col :: r) = A (0 :: r)` is independent of `col`!
        have hAindep : ∀ col r, A (col :: r) = A (0 :: r) := by
          intro col r
          apply hA (col :: r) (0 :: r)
          intro x hx
          cases x with
          | zero => exact absurd hx h0S
          | succ _ => rfl
        have hAconst : ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter A).length)).sum =
            c * (M.filter (fun r => A (0 :: r))).length := by
          have hcongr : (List.range c).map (fun col => ((M.map (fun r => col :: r)).filter A).length) =
              (List.range c).map (fun _ => (M.filter (fun r => A (0 :: r))).length) := by
            apply List.map_congr_left
            intro col _
            rw [hsimp_map]
            congr 1
            apply list_filter_congr; intro r _; exact hAindep col r
          rw [hcongr, sum_const_list, List.length_range]
        rw [hAconst]
        have hstep1 :
            ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length)).sum * (c * M.length) =
            c * ((List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length * M.length)).sum := by
          rw [sum_list_mul_right]; ac_rfl
        rw [hstep1]
        have hcongrAB :
            (List.range c).map (fun col => ((M.map (fun r => col :: r)).filter (fun f => A f && B f)).length * M.length) =
            (List.range c).map (fun col => (M.filter (fun r => A (0 :: r))).length * ((M.map (fun r => col :: r)).filter B).length) := by
          apply List.map_congr_left
          intro col _
          rw [hsimp_map, hsimp_map]
          have hih := ih fix' (shiftSet S) (shiftSet T) (fun r => A (0 :: r)) (fun r => B (col :: r))
            hshift_disj (hcons_depA 0) (hcons_depB col)
          have hfeq : M.filter (fun r => A (col :: r) && B (col :: r)) = M.filter (fun r => A (0 :: r) && B (col :: r)) := by
            apply list_filter_congr; intro r _; rw [hAindep col r]
          rw [hfeq]; exact hih
        rw [hcongrAB, sum_list_mul_left]; ac_rfl

/-- Update a partial coloring `fix` at coordinate `v` to `some col`. -/
def updFix (fix : Nat → Option Nat) (v col : Nat) : Nat → Option Nat :=
  fun x => if x = v then some col else fix x

/-- Exact fiber decomposition: splitting `extColorings c n fix` by the color at an unfixed
    coordinate `v < n` yields `c` disjoint fibers `extColorings c n (updFix fix v col)`. -/
theorem extColorings_split_at (c : Nat) :
    ∀ (n v : Nat) (fix : Nat → Option Nat) (P : List Nat → Bool),
      v < n → fix v = none →
      ((extColorings c n fix).filter P).length =
      ((List.range c).map (fun col => ((extColorings c n (updFix fix v col)).filter P).length)).sum := by
  intro n
  induction n with
  | zero => intro v _ _ hv; omega
  | succ n' ih =>
    intro v fix P hv hfv
    cases v with
    | zero =>
      have hL : ((extColorings c (n' + 1) fix).filter P).length =
          ((List.range c).map (fun col => (((extColorings c n' (fun v => fix (v + 1))).map (fun rest => col :: rest)).filter P).length)).sum := by
        simp only [extColorings, hfv, flatMap_filter_length]
      rw [hL]
      apply congrArg List.sum
      apply List.map_congr_left
      intro col _
      have h0 : updFix fix 0 col 0 = some col := by simp [updFix]
      have hsh : (fun x => updFix fix 0 col (x + 1)) = (fun x => fix (x + 1)) := by
        funext x; simp [updFix]
      simp only [extColorings, h0, hsh]
    | succ v' =>
      have h0eq : ∀ col, updFix fix (v' + 1) col 0 = fix 0 := by
        intro col; simp [updFix]
      have hsh : ∀ col, (fun x => updFix fix (v' + 1) col (x + 1)) = updFix (fun x => fix (x + 1)) v' col := by
        intro col; funext x; simp [updFix]
      cases h0 : fix 0 with
      | some c0 =>
        have hstep : ∀ col, ((extColorings c (n' + 1) (updFix fix (v' + 1) col)).filter P).length =
            ((extColorings c n' (updFix (fun x => fix (x + 1)) v' col)).filter (fun r => P (c0 :: r))).length := by
          intro col
          simp only [extColorings, h0eq, h0, hsh, List.filter_map, List.length_map]; rfl
        have hL : ((extColorings c (n' + 1) fix).filter P).length =
            ((extColorings c n' (fun x => fix (x + 1))).filter (fun r => P (c0 :: r))).length := by
          simp only [extColorings, h0, List.filter_map, List.length_map]; rfl
        rw [hL, ih v' (fun x => fix (x + 1)) (fun r => P (c0 :: r)) (by omega) hfv]
        congr 1; apply List.map_congr_left; intro col _; exact (hstep col).symm
      | none =>
        have hL : ((extColorings c (n' + 1) fix).filter P).length =
            ((List.range c).map (fun c0 =>
              ((extColorings c n' (fun x => fix (x + 1))).filter (fun r => P (c0 :: r))).length)).sum := by
          simp only [extColorings, h0, flatMap_filter_length]
          congr 1; apply List.map_congr_left; intro c0 _
          rw [List.filter_map, List.length_map]; rfl
        have hstep : ∀ col, ((extColorings c (n' + 1) (updFix fix (v' + 1) col)).filter P).length =
            ((List.range c).map (fun c0 =>
              ((extColorings c n' (updFix (fun x => fix (x + 1)) v' col)).filter (fun r => P (c0 :: r))).length)).sum := by
          intro col
          simp only [extColorings, h0eq, h0, hsh, flatMap_filter_length]
          congr 1; apply List.map_congr_left; intro c0 _
          rw [List.filter_map, List.length_map]; rfl
        have hcongr1 :
            ((List.range c).map (fun col => ((extColorings c (n' + 1) (updFix fix (v' + 1) col)).filter P).length)).sum =
            ((List.range c).map (fun col => ((List.range c).map (fun c0 =>
              ((extColorings c n' (updFix (fun x => fix (x + 1)) v' col)).filter (fun r => P (c0 :: r))).length)).sum)).sum := by
          congr 1; apply List.map_congr_left; intro col _; exact hstep col
        rw [hL, hcongr1]
        -- Swap the two `List.range c` sums!
        have hswap : ∀ (A B : List Nat) (g : Nat → Nat → Nat),
            (A.map (fun a => (B.map (fun b => g a b)).sum)).sum =
            (B.map (fun b => (A.map (fun a => g a b)).sum)).sum := by
          intro A B g
          induction A with
          | nil =>
            induction B with
            | nil => simp
            | cons b bs ihB => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ihB ⊢; exact ihB
          | cons a as ihA =>
            simp only [List.map_cons, List.sum_cons, ihA]
            have hadd : ∀ (L : List Nat) (f1 f2 : Nat → Nat),
                (L.map f1).sum + (L.map f2).sum = (L.map (fun x => f1 x + f2 x)).sum := by
              intro L f1 f2; induction L with
              | nil => simp
              | cons x xs ihL => simp only [List.map_cons, List.sum_cons]; omega
            rw [hadd]
        rw [hswap]
        congr 1
        apply List.map_congr_left
        intro c0 _
        exact ih v' (fun x => fix (x + 1)) (fun r => P (c0 :: r)) (by omega) hfv

theorem extColorings_length_updFix (c : Nat) :
    ∀ (n v col : Nat) (fix : Nat → Option Nat),
      v < n → fix v = none →
      (extColorings c n fix).length = c * (extColorings c n (updFix fix v col)).length := by
  intro n
  induction n with
  | zero => intro v _ _ hv; omega
  | succ n' ih =>
    intro v col fix hv hfv
    cases v with
    | zero =>
      have h0 : updFix fix 0 col 0 = some col := by simp [updFix]
      have hsh : (fun x => updFix fix 0 col (x + 1)) = (fun x => fix (x + 1)) := by funext x; simp [updFix]
      simp only [extColorings, hfv, h0, hsh, List.length_map]
      have hgen : ∀ (L : List Nat) (M : List (List Nat)),
          (L.flatMap (fun c0 => M.map (fun r => c0 :: r))).length = L.length * M.length := by
        intro L M; induction L with
        | nil => simp
        | cons _ rest ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
      rw [hgen, List.length_range]
    | succ v' =>
      have h0eq : updFix fix (v' + 1) col 0 = fix 0 := by simp [updFix]
      have hsh : (fun x => updFix fix (v' + 1) col (x + 1)) = updFix (fun x => fix (x + 1)) v' col := by
        funext x; simp [updFix]
      simp only [extColorings, h0eq, hsh]
      cases h0 : fix 0 with
      | some c0 =>
        simp only [List.length_map]
        exact ih v' col (fun x => fix (x + 1)) (by omega) hfv
      | none =>
        have hgen : ∀ (L : List Nat) (M : List (List Nat)),
            (L.flatMap (fun c0 => M.map (fun r => c0 :: r))).length = L.length * M.length := by
          intro L M; induction L with
          | nil => simp
          | cons _ rest ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
        rw [hgen, hgen, List.length_range, ih v' col (fun x => fix (x + 1)) (by omega) hfv]

/-- `allDiffAvoiding forb D f`: `f` assigns pairwise distinct colors to `D` AND avoids
    every forbidden color in `forb`. -/
def allDiffAvoiding (forb : List Nat) (D : SSet) (f : List Nat) : Bool :=
  allDiffOn D f && D.all (fun x => !(decide (f.getD x 0 ∈ forb)))

theorem dependsOn_allDiffAvoiding (forb : List Nat) (D : SSet) :
    DependsOn D (allDiffAvoiding forb D) := by
  intro f g hfg
  apply Bool.eq_iff_iff.mpr
  simp only [allDiffAvoiding, allDiffOn, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => ?_, fun x hx => ?_⟩
    · have := h1 a ha b hb; rw [← hfg a ha, ← hfg b hb]; exact this
    · rw [← hfg x hx]; exact h2 x hx
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => ?_, fun x hx => ?_⟩
    · have := h1 a ha b hb; rw [hfg a ha, hfg b hb]; exact this
    · rw [hfg x hx]; exact h2 x hx

/-- Helper: in `List.range c`, at least `c - forb.length` elements are NOT in `forb`. -/
theorem count_range_not_in_ge (c : Nat) (forb : List Nat) :
    ((List.range c).filter (fun col => !(decide (col ∈ forb)))).length ≥ c - forb.length := by
  induction forb with
  | nil =>
    have hf : ∀ L : List Nat, L.filter (fun _ => true) = L := by
      intro L; induction L with
      | nil => rfl
      | cons _ xs ihL => simp [ihL]
    simp only [List.not_mem_nil, decide_false, Bool.not_false, List.length_nil, Nat.sub_zero]
    rw [hf, List.length_range]; exact Nat.le_refl c
  | cons a rest ih =>
    have hstep : ∀ (L : List Nat),
        L.Nodup → (L.filter (fun x => !(decide (x = a)))).length + 1 ≥ L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons z zs ihL =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hz, hzs⟩
        simp only [List.filter_cons, List.length_cons]
        by_cases hza : z = a
        · subst hza
          have heq : zs.filter (fun x => !(decide (x = z))) = zs := by
            have haux : ∀ R : List Nat, z ∉ R → R.filter (fun x => !(decide (x = z))) = R := by
              intro R; induction R with
              | nil => intro _; rfl
              | cons u us ihu =>
                intro hnot
                have hne : u ≠ z := fun heq => hnot (heq ▸ List.mem_cons_self)
                simp only [List.filter_cons, hne, decide_false, Bool.not_false, ↓reduceIte]
                congr 1; exact ihu (fun hm => hnot (List.mem_cons_of_mem u hm))
            exact haux zs hz
          simp [heq]
        · simp only [hza, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
          have := ihL hzs; omega
    have hnd_range : (List.range c).Nodup := List.nodup_range
    have hnd_filt : ((List.range c).filter (fun col => !(decide (col ∈ rest)))).Nodup :=
      list_nodup_filter _ _ hnd_range
    have hfilt_eq :
        (List.range c).filter (fun col => !(decide (col ∈ a :: rest))) =
        ((List.range c).filter (fun col => !(decide (col ∈ rest)))).filter (fun col => !(decide (col = a))) := by
      rw [List.filter_filter]
      apply list_filter_congr
      intro x _
      by_cases hxa : x = a <;> by_cases hxr : x ∈ rest <;> simp [hxa, hxr]
    rw [hfilt_eq]
    have h1 := hstep _ hnd_filt
    simp only [List.length_cons]
    omega

/-- **Single-Petal Rainbow Lower Bound (`ext_count_allDiffAvoiding_ge`):**
    If `D` is a nodup list of unfixed coordinates `< n` and `D.length + forb.length ≤ ℓ ≤ c`, then
    at least `((c - ℓ) / c)^ℓ` of `extColorings c n fix` make `D` rainbow while avoiding `forb`! -/
theorem ext_count_allDiffAvoiding_ge (c n ℓ : Nat) (hℓc : ℓ ≤ c) :
    ∀ (D : SSet) (forb : List Nat) (fix : Nat → Option Nat),
      D.Nodup → (∀ x ∈ D, x < n ∧ fix x = none) → D.length + forb.length ≤ ℓ →
      ((extColorings c n fix).filter (allDiffAvoiding forb D)).length * c ^ D.length ≥
      (extColorings c n fix).length * (c - ℓ) ^ D.length := by
  intro D
  induction D with
  | nil =>
    intro forb fix _ _ _
    have hall : (extColorings c n fix).filter (allDiffAvoiding forb []) = extColorings c n fix := by
      have hgen : ∀ L : List (List Nat), L.filter (allDiffAvoiding forb []) = L := by
        intro L; induction L with
        | nil => rfl
        | cons f rest ihL => simp [allDiffAvoiding, allDiffOn, ihL]
      exact hgen _
    rw [hall]; simp
  | cons v rest ih =>
    intro forb fix hDnd hDinfo hlen
    rcases List.nodup_cons.mp hDnd with ⟨hv_rest, hrest_nd⟩
    have hv_lt : v < n := (hDinfo v List.mem_cons_self).1
    have hv_none : fix v = none := (hDinfo v List.mem_cons_self).2
    rw [extColorings_split_at c n v fix (allDiffAvoiding forb (v :: rest)) hv_lt hv_none]
    -- Restrict the sum over `col ∈ List.range c` to `good := (List.range c).filter (· ∉ forb)`!
    let good := (List.range c).filter (fun col => !(decide (col ∈ forb)))
    have hsum_ge :
        ((List.range c).map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum ≥
        (good.map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum := by
      have hgen : ∀ (L : List Nat) (p : Nat → Bool) (g : Nat → Nat),
          (L.map g).sum ≥ ((L.filter p).map g).sum := by
        intro L p g; induction L with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases p x <;> simp <;> omega
      exact hgen (List.range c) _ _
    -- For each `col ∈ good`, `allDiffAvoiding forb (v :: rest)` coincides with `allDiffAvoiding (col :: forb) rest` on `extColorings c n (updFix fix v col)`!
    have hcol_lb : ∀ col ∈ good,
        ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length * c ^ rest.length ≥
        (extColorings c n (updFix fix v col)).length * (c - ℓ) ^ rest.length := by
      intro col hcol
      have hcol_not : col ∉ forb := by
        rcases List.mem_filter.mp hcol with ⟨_, hok⟩
        intro hm; simp [hm] at hok
      have hfeq :
          (extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest)) =
          (extColorings c n (updFix fix v col)).filter (allDiffAvoiding (col :: forb) rest) := by
        have hgen : ∀ (L : List (List Nat)), (∀ f ∈ L, f.getD v 0 = col) →
            L.filter (allDiffAvoiding forb (v :: rest)) = L.filter (allDiffAvoiding (col :: forb) rest) := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons f fs ihL =>
            intro hfL
            have hfv : f.getD v 0 = col := hfL f List.mem_cons_self
            have hbool : allDiffAvoiding forb (v :: rest) f = allDiffAvoiding (col :: forb) rest f := by
              apply Bool.eq_iff_iff.mpr
              simp only [allDiffAvoiding, allDiffOn, Bool.and_eq_true, List.all_eq_true,
                List.mem_cons, Bool.not_eq_true', decide_eq_false_iff_not]
              constructor
              · rintro ⟨hdiff, havoid⟩
                refine ⟨fun a ha b hb => hdiff a (Or.inr ha) b (Or.inr hb), fun x hx => ?_⟩
                rintro (rfl | hxf)
                · have hne : x ≠ v := fun heq => hv_rest (heq ▸ hx)
                  have h1 := hdiff x (Or.inr hx) v (Or.inl rfl)
                  have hbeq : (x == v) = false := beq_false_of_ne hne
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hfv] at h1
                  simp at h1
                · exact havoid x (Or.inr hx) hxf
              · rintro ⟨hdiff, havoid⟩
                refine ⟨fun a ha b hb => ?_, fun x hx => ?_⟩
                · rcases ha with rfl | har <;> rcases hb with rfl | hbr
                  · simp
                  · have hne : a ≠ b := fun heq => hv_rest (heq ▸ hbr)
                    have hbeq : (a == b) = false := beq_false_of_ne hne
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hfv]
                    have hnot : f.getD b 0 ≠ col := fun heq => havoid b hbr (Or.inl heq)
                    have hbeq2 : (col == f.getD b 0) = false := beq_false_of_ne (Ne.symm hnot)
                    rw [hbeq2]; rfl
                  · have hne : a ≠ b := fun heq => hv_rest (heq ▸ har)
                    have hbeq : (a == b) = false := beq_false_of_ne hne
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hfv]
                    have hnot : f.getD a 0 ≠ col := fun heq => havoid a har (Or.inl heq)
                    have hbeq2 : (f.getD a 0 == col) = false := beq_false_of_ne hnot
                    rw [hbeq2]; rfl
                  · exact hdiff a har b hbr
                · rcases hx with rfl | hxr
                  · rw [hfv]; exact hcol_not
                  · exact fun hxf => havoid x hxr (Or.inr hxf)
            simp only [List.filter_cons, hbool]
            cases allDiffAvoiding (col :: forb) rest f <;> simp [ihL (fun g hg => hfL g (List.mem_cons_of_mem f hg))]
        apply hgen
        intro f hf
        exact (extColorings_props c n (updFix fix v col) f hf).2.1 v hv_lt col (by simp [updFix])
      rw [hfeq]
      refine ih (col :: forb) (updFix fix v col) hrest_nd ?_ (by simp only [List.length_cons] at hlen ⊢; omega)
      intro x hx
      have hne : x ≠ v := fun heq => hv_rest (heq ▸ hx)
      have hinfo := hDinfo x (List.mem_cons_of_mem v hx)
      exact ⟨hinfo.1, by simp [updFix, hne, hinfo.2]⟩
    -- Multiply `hsum_ge` by `c ^ rest.length * c` and apply `hcol_lb` to each `col ∈ good`!
    have hgood_len : good.length ≥ c - ℓ := by
      have h1 := count_range_not_in_ge c forb
      have h2 : forb.length ≤ ℓ := by simp only [List.length_cons] at hlen; omega
      dsimp only [good]; omega
    have hsum_step :
        (good.map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum * (c * c ^ rest.length) ≥
        good.length * ((extColorings c n fix).length * (c - ℓ) ^ rest.length) := by
      have h1 :
          (good.map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum * (c * c ^ rest.length) =
          (good.map (fun col => c * (((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length * c ^ rest.length))).sum := by
        rw [← sum_list_mul_right]
        congr 1; apply List.map_congr_left; intro col _; ac_rfl
      rw [h1]
      have hpoint : ∀ col ∈ good,
          c * (((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length * c ^ rest.length) ≥
          (extColorings c n fix).length * (c - ℓ) ^ rest.length := by
        intro col hcol
        have hlb := Nat.mul_le_mul_left c (hcol_lb col hcol)
        have hlen_eq := extColorings_length_updFix c n v col fix hv_lt hv_none
        calc (extColorings c n fix).length * (c - ℓ) ^ rest.length
            = (c * (extColorings c n (updFix fix v col)).length) * (c - ℓ) ^ rest.length := by rw [hlen_eq]
          _ = c * ((extColorings c n (updFix fix v col)).length * (c - ℓ) ^ rest.length) := by ac_rfl
          _ ≤ c * (((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length * c ^ rest.length) := hlb
      have hgen_sum : ∀ (L : List Nat) (g : Nat → Nat) (B : Nat),
          (∀ x ∈ L, g x ≥ B) → (L.map g).sum ≥ L.length * B := by
        intro L g B; induction L with
        | nil => intro _; simp
        | cons x xs ihL =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := h x List.mem_cons_self
          have h2 := ihL (fun y hy => h y (List.mem_cons_of_mem x hy))
          omega
      exact hgen_sum good _ _ hpoint
    have hpow_c : c ^ (v :: rest).length = c * c ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    have hpow_cl : (c - ℓ) ^ (v :: rest).length = (c - ℓ) * (c - ℓ) ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hpow_c, hpow_cl]
    have hfinal1 := Nat.mul_le_mul_right (c * c ^ rest.length) hsum_ge
    have hfinal2 := Nat.mul_le_mul_right ((extColorings c n fix).length * (c - ℓ) ^ rest.length) hgood_len
    calc (extColorings c n fix).length * ((c - ℓ) * (c - ℓ) ^ rest.length)
        = (c - ℓ) * ((extColorings c n fix).length * (c - ℓ) ^ rest.length) := by ac_rfl
      _ ≤ good.length * ((extColorings c n fix).length * (c - ℓ) ^ rest.length) := hfinal2
      _ ≤ (good.map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum * (c * c ^ rest.length) := hsum_step
      _ ≤ ((List.range c).map (fun col => ((extColorings c n (updFix fix v col)).filter (allDiffAvoiding forb (v :: rest))).length)).sum * (c * c ^ rest.length) := hfinal1

/-- Pad exponent from `|D|` up to `ℓ` (`|D| ≤ ℓ`). -/
theorem ext_count_allDiffAvoiding_ge_ell (c n ℓ : Nat) (hℓc : ℓ ≤ c)
    (D : SSet) (forb : List Nat) (fix : Nat → Option Nat)
    (hDnd : D.Nodup) (hDinfo : ∀ x ∈ D, x < n ∧ fix x = none) (hlen : D.length + forb.length ≤ ℓ) :
    ((extColorings c n fix).filter (allDiffAvoiding forb D)).length * c ^ ℓ ≥
    (extColorings c n fix).length * (c - ℓ) ^ ℓ := by
  have h1 := ext_count_allDiffAvoiding_ge c n ℓ hℓc D forb fix hDnd hDinfo hlen
  have hDle : D.length ≤ ℓ := by omega
  have h2 := Nat.mul_le_mul_right (c ^ (ℓ - D.length)) h1
  have hpow1 : c ^ D.length * c ^ (ℓ - D.length) = c ^ ℓ := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : (c - ℓ) ^ ℓ ≤ (c - ℓ) ^ D.length * c ^ (ℓ - D.length) := by
    have hle : (c - ℓ) ^ (ℓ - D.length) ≤ c ^ (ℓ - D.length) := Nat.pow_le_pow_left (by omega) _
    have hm := Nat.mul_le_mul_left ((c - ℓ) ^ D.length) hle
    rw [← Nat.pow_add] at hm
    have heq : D.length + (ℓ - D.length) = ℓ := by omega
    rw [heq] at hm; exact hm
  calc (extColorings c n fix).length * (c - ℓ) ^ ℓ
      ≤ (extColorings c n fix).length * ((c - ℓ) ^ D.length * c ^ (ℓ - D.length)) := Nat.mul_le_mul_left _ hpow2
    _ = (extColorings c n fix).length * (c - ℓ) ^ D.length * c ^ (ℓ - D.length) := by ac_rfl
    _ ≤ ((extColorings c n fix).filter (allDiffAvoiding forb D)).length * c ^ D.length * c ^ (ℓ - D.length) := h2
    _ = ((extColorings c n fix).filter (allDiffAvoiding forb D)).length * c ^ ℓ := by rw [← hpow1]; ac_rfl

/-- Complement bound for a single petal: at most `1 - ((c - ℓ)/c)^ℓ` fail to be rainbow. -/
theorem ext_count_not_allDiffAvoiding_le (c n ℓ : Nat) (hℓc : ℓ ≤ c)
    (D : SSet) (forb : List Nat) (fix : Nat → Option Nat)
    (hDnd : D.Nodup) (hDinfo : ∀ x ∈ D, x < n ∧ fix x = none) (hlen : D.length + forb.length ≤ ℓ) :
    ((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f))).length * c ^ ℓ ≤
    (extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) := by
  have hge := ext_count_allDiffAvoiding_ge_ell c n ℓ hℓc D forb fix hDnd hDinfo hlen
  have hpart : ∀ (L : List (List Nat)) (p : List Nat → Bool),
      (L.filter p).length + (L.filter (fun f => !(p f))).length = L.length := by
    intro L p; induction L with
    | nil => simp
    | cons x xs ihL => simp only [List.filter_cons, List.length_cons]; cases p x <;> simp <;> omega
  have hsum := hpart (extColorings c n fix) (allDiffAvoiding forb D)
  have hpow_le : (c - ℓ) ^ ℓ ≤ c ^ ℓ := Nat.pow_le_pow_left (by omega) ℓ
  have hmul_sub : (extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) +
      (extColorings c n fix).length * (c - ℓ) ^ ℓ = (extColorings c n fix).length * c ^ ℓ := by
    rw [← Nat.mul_add]; congr 1; omega
  have hmul_sum : ((extColorings c n fix).filter (allDiffAvoiding forb D)).length * c ^ ℓ +
      ((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f))).length * c ^ ℓ =
      (extColorings c n fix).length * c ^ ℓ := by
    rw [← Nat.add_mul, hsum]
  omega

/-- Product across `p` pairwise-disjoint petals `Ds` given fixed core colors `forb`. -/
theorem ext_count_all_petals_fail_le (c n ℓ : Nat) (hℓc : ℓ ≤ c) (hc : c ≥ 1)
    (forb : List Nat) (fix : Nat → Option Nat) :
    ∀ (Ds : List SSet),
      (∀ D ∈ Ds, D.Nodup ∧ (∀ x ∈ D, x < n ∧ fix x = none) ∧ D.length + forb.length ≤ ℓ) →
      (∀ i j : Nat, i < Ds.length → j < Ds.length → i ≠ j →
        ∀ x ∈ Ds.getD i [], x ∉ Ds.getD j []) →
      ((extColorings c n fix).filter (fun f => Ds.all (fun D => !(allDiffAvoiding forb D f)))).length *
        (c ^ ℓ) ^ Ds.length ≤
      (extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ Ds.length := by
  intro Ds
  induction Ds with
  | nil =>
    intro _ _
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one]
    have hle : ∀ (L : List (List Nat)) (p : List Nat → Bool), (L.filter p).length ≤ L.length := by
      intro L p; induction L with
      | nil => simp
      | cons x xs ihL => simp only [List.filter_cons, List.length_cons]; cases p x <;> simp <;> omega
    exact hle _ _
  | cons D rest ih =>
    intro hinfo hdisj
    have hDinfo := hinfo D List.mem_cons_self
    have hrest_info : ∀ E ∈ rest, E.Nodup ∧ (∀ x ∈ E, x < n ∧ fix x = none) ∧ E.length + forb.length ≤ ℓ :=
      fun E hE => hinfo E (List.mem_cons_of_mem D hE)
    have hrest_disj : ∀ i j : Nat, i < rest.length → j < rest.length → i ≠ j →
        ∀ x ∈ rest.getD i [], x ∉ rest.getD j [] := by
      intro i j hi hj hne x hx
      exact hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x hx
    have hD_disj_flat : ∀ x ∈ D, x ∉ rest.flatMap id := by
      intro x hxD hxR
      rcases List.mem_flatMap.mp hxR with ⟨E, hE, hxE⟩
      -- Find index `j` of `E` in `rest`
      have hex_idx : ∀ (L : List SSet) (E : SSet), E ∈ L → ∃ j < L.length, L.getD j [] = E := by
        intro L E; induction L with
        | nil => intro hm; cases hm
        | cons A as ihL =>
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmr
          · exact ⟨0, by simp, rfl⟩
          · rcases ihL hmr with ⟨j, hj, heq⟩
            exact ⟨j + 1, by simp; omega, heq⟩
      rcases hex_idx rest E hE with ⟨j, hj, heq⟩
      have hbad := hdisj 0 (j + 1) (by simp) (by simp; omega) (by omega) x hxD
      simp only [List.getD_cons_succ, heq] at hbad
      exact hbad hxE
    have hdepA : DependsOn D (fun f => !(allDiffAvoiding forb D f)) := by
      intro f g hfg; dsimp only; rw [dependsOn_allDiffAvoiding forb D f g hfg]
    have hdepB : DependsOn (rest.flatMap id) (fun f => rest.all (fun E => !(allDiffAvoiding forb E f))) := by
      intro f g hfg
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro h E hE
        have hEq := dependsOn_allDiffAvoiding forb E f g (fun x hx => hfg x (List.mem_flatMap.mpr ⟨E, hE, hx⟩))
        rw [← hEq]; exact h E hE
      · intro h E hE
        have hEq := dependsOn_allDiffAvoiding forb E f g (fun x hx => hfg x (List.mem_flatMap.mpr ⟨E, hE, hx⟩))
        rw [hEq]; exact h E hE
    have hfact := ext_count_disjoint_and c n fix D (rest.flatMap id)
      (fun f => !(allDiffAvoiding forb D f))
      (fun f => rest.all (fun E => !(allDiffAvoiding forb E f)))
      hD_disj_flat hdepA hdepB
    have hD_le := ext_count_not_allDiffAvoiding_le c n ℓ hℓc D forb fix hDinfo.1 hDinfo.2.1 hDinfo.2.2
    have hR_le := ih hrest_info hrest_disj
    -- Multiply `hfact` by `(c^ℓ) * (c^ℓ)^rest.length` and cancel `(extColorings c n fix).length > 0`!
    have hMpos : (extColorings c n fix).length > 0 := by
      have hgen : ∀ (m : Nat) (fx : Nat → Option Nat), (extColorings c m fx).length > 0 := by
        intro m; induction m with
        | zero => intro _; simp [extColorings]
        | succ m' ihm =>
          intro fx; simp only [extColorings]
          cases fx 0 with
          | some _ => simp only [List.length_map]; exact ihm _
          | none =>
            have hflat : ∀ (L : List Nat) (M : List (List Nat)),
                (L.flatMap (fun col => M.map (fun r => col :: r))).length = L.length * M.length := by
              intro L M; induction L with
              | nil => simp
              | cons _ xs ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
            rw [hflat, List.length_range]
            exact Nat.mul_pos (by omega) (ihm _)
      exact hgen n fix
    have hmul :
        ((extColorings c n fix).filter (fun f => (D :: rest).all (fun E => !(allDiffAvoiding forb E f)))).length *
          (c ^ ℓ) ^ (D :: rest).length * (extColorings c n fix).length ≤
        (extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ (D :: rest).length * (extColorings c n fix).length := by
      have hfilt_eq :
          (extColorings c n fix).filter (fun f => (D :: rest).all (fun E => !(allDiffAvoiding forb E f))) =
          (extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f) && rest.all (fun E => !(allDiffAvoiding forb E f))) := by
        apply list_filter_congr; intro f _; simp [List.all_cons]
      rw [hfilt_eq]
      simp only [List.length_cons, Nat.pow_succ]
      calc ((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f) && rest.all (fun E => !(allDiffAvoiding forb E f)))).length *
            ((c ^ ℓ) ^ rest.length * c ^ ℓ) * (extColorings c n fix).length
          = (((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f) && rest.all (fun E => !(allDiffAvoiding forb E f)))).length *
            (extColorings c n fix).length) * (c ^ ℓ * (c ^ ℓ) ^ rest.length) := by ac_rfl
        _ = (((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f))).length *
            ((extColorings c n fix).filter (fun f => rest.all (fun E => !(allDiffAvoiding forb E f)))).length) *
            (c ^ ℓ * (c ^ ℓ) ^ rest.length) := by rw [hfact]
        _ = (((extColorings c n fix).filter (fun f => !(allDiffAvoiding forb D f))).length * c ^ ℓ) *
            (((extColorings c n fix).filter (fun f => rest.all (fun E => !(allDiffAvoiding forb E f)))).length * (c ^ ℓ) ^ rest.length) := by ac_rfl
        _ ≤ ((extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ)) *
            ((extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ rest.length) := Nat.mul_le_mul hD_le hR_le
        _ = (extColorings c n fix).length * ((c ^ ℓ - (c - ℓ) ^ ℓ) ^ rest.length * (c ^ ℓ - (c - ℓ) ^ ℓ)) *
            (extColorings c n fix).length := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hMpos

/-- **Sunflower Negative-Input False-Positive Bound (`sunflower_coloring_fp_bound`):**
    If `(P, K)` is a `p`-sunflower of sorted sets `⊆ [0..n-1]` of size `≤ ℓ`, then the number of
    `c`-colorings `f ∈ allColorings c n` where `K` is rainbow (`allDiffOn K f = true`) yet
    EVERY petal `U ∈ P` fails to be rainbow (`allDiffOn U f = false`) satisfies:
    `fpCount * (c ^ ℓ) ^ p ≤ c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`! -/
theorem sunflower_coloring_fp_bound (c n ℓ p : Nat) (hℓc : ℓ ≤ c) (hc : c ≥ 1)
    (P : List SSet) (K : SSet) (hPlen : P.length = p) (hKnd : K.Nodup)
    (hPsub : ∀ U ∈ P, IsSorted U ∧ U.length ≤ ℓ ∧ ∀ x ∈ U, x < n)
    (hKsub : ∀ x ∈ K, x < n) (hPsf : IsSunflower P K) :
    ((allColorings c n).filter (fun f => allDiffOn K f && P.all (fun U => !(allDiffOn U f)))).length *
      (c ^ ℓ) ^ p ≤
    c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
  -- Prove a stronger statement by induction on any subset `Krem` of coordinates to be fixed!
  have hgen :
      ∀ (Krem : SSet) (fix : Nat → Option Nat) (forb : List Nat),
        Krem.Nodup →
        (∀ x ∈ Krem, x < n ∧ fix x = none) →
        (∀ U ∈ P, (sDiff U K).length + (Krem.length + forb.length) ≤ ℓ) →
        (∀ U ∈ P, ∀ x ∈ sDiff U K, x ∉ Krem ∧ fix x = none) →
        (∀ f ∈ extColorings c n fix, allDiffOn K f = true →
          ∀ x ∈ K, x ∉ Krem → f.getD x 0 ∈ forb) →
        ((extColorings c n fix).filter (fun f => allDiffOn K f && P.all (fun U => !(allDiffOn U f)))).length *
          (c ^ ℓ) ^ p ≤
        (extColorings c n fix).length * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
    intro Krem
    induction Krem with
    | nil =>
      intro fix forb _ _ hlen hdisj hforb
      let Ds := P.map (fun U => sDiff U K)
      -- On every `f ∈ extColorings c n fix` with `allDiffOn K f = true`,
      -- `allDiffOn U f = false → allDiffAvoiding forb (sDiff U K) f = false`!
      have himpl :
          ((extColorings c n fix).filter (fun f => allDiffOn K f && P.all (fun U => !(allDiffOn U f)))).length ≤
          ((extColorings c n fix).filter (fun f => Ds.all (fun D => !(allDiffAvoiding forb D f)))).length := by
        have hmono : ∀ (L : List (List Nat)) (p1 p2 : List Nat → Bool),
            (∀ f ∈ L, p1 f = true → p2 f = true) → (L.filter p1).length ≤ (L.filter p2).length := by
          intro L p1 p2; induction L with
          | nil => intro _; simp
          | cons f fs ihL =>
            intro h
            simp only [List.filter_cons]
            cases hp1 : p1 f
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have := ihL (fun g hg => h g (List.mem_cons_of_mem f hg))
              cases p2 f <;> simp <;> omega
            · have hp2 := h f List.mem_cons_self hp1
              simp only [hp2, ↓reduceIte, List.length_cons]
              have := ihL (fun g hg => h g (List.mem_cons_of_mem f hg)); omega
        apply hmono
        intro f hf hok
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
        rcases hok with ⟨hKdiff, hPfail⟩
        simp only [Ds, List.all_eq_true, List.mem_map, Bool.not_eq_true']
        rintro D ⟨U, hUP, rfl⟩
        -- Prove `allDiffAvoiding forb (sDiff U K) f = false`!
        cases hav : allDiffAvoiding forb (sDiff U K) f
        · rfl
        · exfalso
          -- Then `allDiffOn U f = true`, contradicting `hPfail U hUP`!
          have hUdiff : allDiffOn U f = true := by
            simp only [allDiffAvoiding, allDiffOn, Bool.and_eq_true, List.all_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not] at hav
            have hKall := List.all_eq_true.mp hKdiff
            simp only [allDiffOn, List.all_eq_true]
            intro a ha b hb
            by_cases hab : a = b
            · subst hab; simp
            · have hbeq : (a == b) = false := beq_false_of_ne hab
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
              · have h1 := List.all_eq_true.mp (hKall a haK) b hbK
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
              · have hbD : b ∈ sDiff U K := (mem_sDiff b U K).mpr ⟨hb, hbK⟩
                have ha_forb : f.getD a 0 ∈ forb := hforb f hf hKdiff a haK (by simp)
                have hb_not : f.getD b 0 ∉ forb := hav.2 b hbD
                have hne_col : f.getD a 0 ≠ f.getD b 0 := fun heq => hb_not (heq ▸ ha_forb)
                have hbeq2 : (f.getD a 0 == f.getD b 0) = false := beq_false_of_ne hne_col
                rw [hbeq2]; rfl
              · have haD : a ∈ sDiff U K := (mem_sDiff a U K).mpr ⟨ha, haK⟩
                have hb_forb : f.getD b 0 ∈ forb := hforb f hf hKdiff b hbK (by simp)
                have ha_not : f.getD a 0 ∉ forb := hav.2 a haD
                have hne_col : f.getD a 0 ≠ f.getD b 0 := fun heq => ha_not (heq ▸ hb_forb)
                have hbeq2 : (f.getD a 0 == f.getD b 0) = false := beq_false_of_ne hne_col
                rw [hbeq2]; rfl
              · have haD : a ∈ sDiff U K := (mem_sDiff a U K).mpr ⟨ha, haK⟩
                have hbD : b ∈ sDiff U K := (mem_sDiff b U K).mpr ⟨hb, hbK⟩
                have h1 := hav.1 a haD b hbD
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
          have hbad := hPfail U hUP
          rw [hUdiff] at hbad
          cases hbad
      have hDs_len : Ds.length = p := by simp [Ds, hPlen]
      have hpetals := ext_count_all_petals_fail_le c n ℓ hℓc hc forb fix Ds ?_ ?_
      · rw [hDs_len] at hpetals
        exact Nat.le_trans (Nat.mul_le_mul_right _ himpl) hpetals
      · intro D hD
        rcases List.mem_map.mp hD with ⟨U, hUP, rfl⟩
        refine ⟨isSorted_nodup (isSorted_filter _ U (hPsub U hUP).1), fun x hx => ?_, ?_⟩
        · exact ⟨(hPsub U hUP).2.2 x ((mem_sDiff x U K).mp hx).1, (hdisj U hUP x hx).2⟩
        · have := hlen U hUP; simp at this; exact this
      · intro i j hi hj hne x hxI hxJ
        simp only [Ds, List.length_map] at hi hj
        have hget : ∀ (L : List SSet) (k : Nat), k < L.length →
            (L.map (fun U => sDiff U K)).getD k [] = sDiff (L.getD k []) K := by
          intro L k; induction L generalizing k with
          | nil => intro hk; simp at hk
          | cons A as ihL =>
            intro hk
            cases k with
            | zero => rfl
            | succ k' => exact ihL k' (by simp at hk; omega)
        rw [hget P i hi] at hxI
        rw [hget P j hj] at hxJ
        have hmem : ∀ (L : List SSet) (k : Nat), k < L.length → L.getD k [] ∈ L := by
          intro L k; induction L generalizing k with
          | nil => intro hk; simp at hk
          | cons A as ihL =>
            intro hk
            cases k with
            | zero => exact List.mem_cons_self
            | succ k' => exact List.mem_cons_of_mem A (ihL k' (by simp at hk; omega))
        have hUi := hmem P i hi
        have hUj := hmem P j hj
        have hUne : P.getD i [] ≠ P.getD j [] := by
          have hnodup_idx : ∀ (L : List SSet) (a b : Nat), L.Nodup → a < L.length → b < L.length → a ≠ b →
              L.getD a [] ≠ L.getD b [] := by
            intro L a b; induction L generalizing a b with
            | nil => intro _ ha; simp at ha
            | cons A as ihL =>
              intro hnd ha hb hab
              rcases List.nodup_cons.mp hnd with ⟨hA, has⟩
              cases a with
              | zero =>
                cases b with
                | zero => exact absurd rfl hab
                | succ b' =>
                  intro heq
                  simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
                  exact hA (heq ▸ hmem as b' (by simp at hb; omega))
              | succ a' =>
                cases b with
                | zero =>
                  intro heq
                  simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
                  exact hA (heq.symm ▸ hmem as a' (by simp at ha; omega))
                | succ b' =>
                  exact ihL a' b' has (by simp at ha; omega) (by simp at hb; omega) (by omega)
          exact hnodup_idx P i j hPsf.1 hi hj hne
        have hxUi := ((mem_sDiff x _ K).mp hxI).1
        have hxnotK := ((mem_sDiff x _ K).mp hxI).2
        have hxUj := ((mem_sDiff x _ K).mp hxJ).1
        exact hxnotK (hPsf.2.2 _ hUi _ hUj hUne x hxUi hxUj)
    | cons v krest ih =>
      intro fix forb hKrem_nd hKrem_info hlen hdisj hforb
      rcases List.nodup_cons.mp hKrem_nd with ⟨hv_krest, hkrest_nd⟩
      have hv_lt : v < n := (hKrem_info v List.mem_cons_self).1
      have hv_none : fix v = none := (hKrem_info v List.mem_cons_self).2
      rw [extColorings_split_at c n v fix _ hv_lt hv_none]
      rw [← sum_list_mul_right]
      have hterm : ∀ col ∈ List.range c,
          ((extColorings c n (updFix fix v col)).filter (fun f => allDiffOn K f && P.all (fun U => !(allDiffOn U f)))).length * (c ^ ℓ) ^ p ≤
          (extColorings c n (updFix fix v col)).length * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
        intro col _
        refine ih (updFix fix v col) (col :: forb) hkrest_nd ?_ ?_ ?_ ?_
        · intro x hx
          have hne : x ≠ v := fun heq => hv_krest (heq ▸ hx)
          have hinfo := hKrem_info x (List.mem_cons_of_mem v hx)
          exact ⟨hinfo.1, by simp [updFix, hne, hinfo.2]⟩
        · intro U hUP
          have := hlen U hUP; simp only [List.length_cons] at this ⊢; omega
        · intro U hUP x hx
          have h1 := hdisj U hUP x hx
          have hne : x ≠ v := fun heq => h1.1 (heq ▸ List.mem_cons_self)
          exact ⟨fun hm => h1.1 (List.mem_cons_of_mem v hm), by simp [updFix, hne, h1.2]⟩
        · intro f hf hKd x hxK hxnot
          by_cases hxv : x = v
          · subst hxv
            have hfv := (extColorings_props c n (updFix fix x col) f hf).2.1 x hv_lt col (by simp [updFix])
            rw [hfv]; exact List.mem_cons_self
          · have hxnot' : x ∉ v :: krest := by
              intro hm; rcases List.mem_cons.mp hm with rfl | hmr
              · exact absurd rfl hxv
              · exact hxnot hmr
            -- `f ∈ extColorings c n fix` too? Wait: we only need `hforb` on `f ∈ extColorings c n fix`,
            -- and every `f ∈ extColorings c n (updFix fix v col)` with `col < c` IS in `extColorings c n fix`!
            have hf_in : f ∈ extColorings c n fix := by
              have hsub : ∀ (m : Nat) (fx : Nat → Option Nat) (w cc : Nat),
                  cc < c → fx w = none → ∀ g ∈ extColorings c m (updFix fx w cc), g ∈ extColorings c m fx := by
                intro m; induction m with
                | zero => intro _ _ _ _ _ g hg; exact hg
                | succ m' ihm =>
                  intro fx w cc hcc hfw g hg
                  cases w with
                  | zero =>
                    have h0 : updFix fx 0 cc 0 = some cc := by simp [updFix]
                    have hsh : (fun x => updFix fx 0 cc (x + 1)) = (fun x => fx (x + 1)) := by funext x; simp [updFix]
                    simp only [extColorings, h0, hsh, List.mem_map] at hg
                    rcases hg with ⟨r, hr, rfl⟩
                    simp only [extColorings, hfw, List.mem_flatMap, List.mem_map, List.mem_range]
                    exact ⟨cc, hcc, r, hr, rfl⟩
                  | succ w' =>
                    have h0eq : updFix fx (w' + 1) cc 0 = fx 0 := by simp [updFix]
                    have hsh : (fun x => updFix fx (w' + 1) cc (x + 1)) = updFix (fun x => fx (x + 1)) w' cc := by
                      funext x; simp [updFix]
                    simp only [extColorings, h0eq, hsh] at hg ⊢
                    cases h0 : fx 0 with
                    | some c0 =>
                      simp only [h0, List.mem_map] at hg ⊢
                      rcases hg with ⟨r, hr, rfl⟩
                      exact ⟨r, ihm (fun x => fx (x + 1)) w' cc hcc hfw r hr, rfl⟩
                    | none =>
                      simp only [h0, List.mem_flatMap, List.mem_map] at hg ⊢
                      rcases hg with ⟨c0, hc0, r, hr, rfl⟩
                      exact ⟨c0, hc0, r, ihm (fun x => fx (x + 1)) w' cc hcc hfw r hr, rfl⟩
              exact hsub n fix v col (List.mem_range.mp ‹col ∈ List.range c›) hv_none f hf
            exact List.mem_cons_of_mem col (hforb f hf_in hKd x hxK hxnot')
      have hsum_le : ∀ (L : List Nat) (f1 f2 : Nat → Nat),
          (∀ x ∈ L, f1 x ≤ f2 x) → (L.map f1).sum ≤ (L.map f2).sum := by
        intro L f1 f2; induction L with
        | nil => intro _; simp
        | cons x xs ihL =>
          intro h; simp only [List.map_cons, List.sum_cons]
          have h1 := h x List.mem_cons_self
          have h2 := ihL (fun y hy => h y (List.mem_cons_of_mem x hy))
          omega
      have hle := hsum_le (List.range c) _ _ hterm
      rw [sum_list_mul_right, sum_list_mul_right] at hle
      have hlen_sum : ((List.range c).map (fun col => (extColorings c n (updFix fix v col)).length)).sum =
          (extColorings c n fix).length := by
        have htr := extColorings_split_at c n v fix (fun _ => true) hv_lt hv_none
        have hftrue : ∀ (M : List (List Nat)), M.filter (fun _ => true) = M := by
          intro M; induction M with
          | nil => rfl
          | cons _ rs ihM => simp [ihM]
        simp only [hftrue] at htr
        exact htr.symm
      rw [hlen_sum] at hle
      rw [sum_list_mul_right]
      exact hle
  -- Instantiate `hgen` at `Krem := K`, `fix := fun _ => none`, `forb := []`!
  have hmain := hgen K (fun _ => none) [] hKnd (fun x hx => ⟨hKsub x hx, rfl⟩) ?_ ?_ (fun _ _ _ x hx hxnot => absurd hx hxnot)
  · rw [← allColorings, allColorings_length] at hmain
    exact hmain
  · intro U hUP
    have hKlen_add : (sDiff U K).length + K.length = U.length := by
      -- Since `K ⊆ U` and both `U, K` are `Nodup`: `|U \ K| + |K| = |U|`!
      have hKinU : ∀ x ∈ K, x ∈ U := hPsf.2.1 U hUP
      have hgen_diff : ∀ (A B : SSet), A.Nodup → B.Nodup → (∀ x ∈ B, x ∈ A) →
          (sDiff A B).length + B.length = A.length := by
        intro A B
        induction B generalizing A with
        | nil =>
          intro _ _ _
          have heq : sDiff A [] = A := by
            induction A with
            | nil => rfl
            | cons a as ihA => simp [sDiff, ihA]
          rw [heq]; simp
        | cons b bs ihB =>
          intro hAnd hBnd hsub
          rcases List.nodup_cons.mp hBnd with ⟨hb, hbs⟩
          have hbA : b ∈ A := hsub b List.mem_cons_self
          let A' := A.filter (fun x => !(x == b))
          have hA'nd : A'.Nodup := list_nodup_filter _ A hAnd
          have hA'len : A'.length + 1 = A.length := by
            have hdrop : ∀ (R : SSet), R.Nodup → b ∈ R → (R.filter (fun x => !(x == b))).length + 1 = R.length := by
              intro R; induction R with
              | nil => intro _ hm; cases hm
              | cons a rest ihR =>
                intro hnd hm
                rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
                simp only [List.filter_cons, List.length_cons]
                rcases List.mem_cons.mp hm with rfl | hmr
                · have haux : ∀ Q : SSet, b ∉ Q → Q.filter (fun x => !(x == b)) = Q := by
                    intro Q; induction Q with
                    | nil => intro _; rfl
                    | cons z zs ihz =>
                      intro hnot
                      have hne : z ≠ b := fun heq => hnot (heq ▸ List.mem_cons_self)
                      have hbeq : (z == b) = false := beq_false_of_ne hne
                      simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte]
                      congr 1; exact ihz (fun hm' => hnot (List.mem_cons_of_mem z hm'))
                  simp [haux rest ha]
                · have hne : a ≠ b := fun heq => ha (heq ▸ hmr)
                  have hbeq : (a == b) = false := beq_false_of_ne hne
                  simp only [hbeq, Bool.not_false, ↓reduceIte, List.length_cons]
                  have := ihR hrest hmr; omega
            exact hdrop A hAnd hbA
          have hsub' : ∀ x ∈ bs, x ∈ A' := by
            intro x hx
            have hne : x ≠ b := fun heq => hb (heq ▸ hx)
            have hbeq : (x == b) = false := beq_false_of_ne hne
            exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem b hx), by simp [hbeq]⟩
          have hdiff_eq : sDiff A (b :: bs) = sDiff A' bs := by
            simp only [sDiff, A', List.filter_filter]
            apply list_filter_congr
            intro x _
            by_cases hxb : x = b <;> by_cases hxbs : x ∈ bs <;> simp [hxb, hxbs]
          rw [hdiff_eq]
          have := ihB A' hA'nd hbs hsub'
          simp only [List.length_cons]; omega
      exact hgen_diff U K (isSorted_nodup (hPsub U hUP).1) hKnd hKinU
    simp only [List.length_nil, Nat.add_zero]
    have := (hPsub U hUP).2.1
    omega
  · intro U _ x hx
    exact ⟨((mem_sDiff x U K).mp hx).2, rfl⟩

/-! ==========================================================================
    SECTION 4: RAZBOROV PLUCKING, APPROXIMATE GATES, AND GATE-BY-GATE
               DAG ERROR ACCUMULATION
    ========================================================================== -/

/-- Well-formedness invariant for an approximator family `F` over `n` vertices with max term width `ℓ`.
    Crucially, every term `U ∈ F` has `U.length = 0 ∨ U.length ≥ 2` (never size 1), ensuring
    `evalTerm A (cliqueGraph n S) && evalTerm B (cliqueGraph n S) → evalTerm (sUnion A B) (cliqueGraph n S)`! -/
def ValidFamily (n ℓ : Nat) (F : List SSet) : Prop :=
  F.Nodup ∧ ∀ U ∈ F, IsSorted U ∧ U.length ≤ ℓ ∧ (U.length = 0 ∨ U.length ≥ 2) ∧ ∀ x ∈ U, x < n

/-- Canonicalize a sunflower core: if `|K| ≤ 1`, replace it with `[]` (both represent constant `true`). -/
def canonCore (K : SSet) : SSet :=
  if K.length ≤ 1 then [] else K

theorem evalTerm_canonCore (K : SSet) (G : Graph) :
    evalTerm (canonCore K) G = evalTerm K G := by
  unfold canonCore
  by_cases h : K.length ≤ 1
  · simp only [h, ↓reduceIte]
    cases K with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [evalTerm]
      | cons b _ => simp at h
  · simp [h]

theorem allDiffOn_canonCore (K : SSet) (f : List Nat) :
    allDiffOn (canonCore K) f = allDiffOn K f := by
  unfold canonCore
  by_cases h : K.length ≤ 1
  · simp only [h, ↓reduceIte]
    cases K with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [allDiffOn]
      | cons b _ => simp at h
  · simp [h]

/-- On any `cliqueGraph n S`, if `U` has `U.length = 0 ∨ U.length ≥ 2` and `IsSorted U` and `< n`,
    then `evalTerm U (cliqueGraph n S) = true` implies `evalTerm (sUnion A B) (cliqueGraph n S) = true`
    whenever both `A` and `B` satisfy the same invariant and evaluate to `true`! -/
theorem evalTerm_sUnion_cliqueGraph (n : Nat) (S A B : SSet)
    (hAs : IsSorted A) (hAlen : A.length = 0 ∨ A.length ≥ 2) (hAn : ∀ x ∈ A, x < n)
    (hBs : IsSorted B) (hBlen : B.length = 0 ∨ B.length ≥ 2) (hBn : ∀ x ∈ B, x < n)
    (hAt : evalTerm A (cliqueGraph n S) = true) (hBt : evalTerm B (cliqueGraph n S) = true) :
    evalTerm (sUnion A B) (cliqueGraph n S) = true := by
  rcases hAlen with hA0 | hA2
  · cases A with
    | nil => exact hBt
    | cons _ _ => simp at hA0
  · rcases hBlen with hB0 | hB2
    · cases B with
      | nil =>
        have hsU : sUnion A [] = A := by
          apply sorted_ext _ A (isSorted_sUnion A [] List.Pairwise.nil) hAs
          intro x; simp [mem_sUnion]
        rw [hsU]; exact hAt
      | cons _ _ => simp at hB0
    · have hAsub := subset_of_evalTerm_cliqueGraph n A S hA2 (isSorted_nodup hAs) hAt
      have hBsub := subset_of_evalTerm_cliqueGraph n B S hB2 (isSorted_nodup hBs) hBt
      apply evalTerm_cliqueGraph_of_subset n (sUnion A B) S
      · intro x hx
        rcases (mem_sUnion x A B).mp hx with hxA | hxB
        · exact hAn x hxA
        · exact hBn x hxB
      · intro x hx
        rcases (mem_sUnion x A B).mp hx with hxA | hxB
        · exact hAsub x hxA
        · exact hBsub x hxB

theorem evalFamily_dedupList (F : List SSet) (G : Graph) :
    evalFamily (dedupList F) G = evalFamily F G := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalFamily, List.any_eq_true, mem_dedupList]

theorem count_filter_or_le {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun x => p x || q x)).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem count_filter_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      cases q a <;> simp <;> omega
    · have hq := h a List.mem_cons_self hp
      simp only [hq, ↓reduceIte, List.length_cons]
      have := ih (fun x hx => h x (List.mem_cons_of_mem a hx)); omega

/-- Helper: removing `P ⊆ F` (both `Nodup`) from `F` reduces length by `P.length`! -/
theorem filter_not_mem_sub_length {α : Type} [DecidableEq α] :
    ∀ (P F : List α), P.Nodup → F.Nodup → (∀ x ∈ P, x ∈ F) →
      (F.filter (fun x => !(decide (x ∈ P)))).length + P.length = F.length := by
  intro P
  induction P with
  | nil =>
    intro F _ _ _
    have hf : ∀ L : List α, L.filter (fun _ => true) = L := by
      intro L; induction L with
      | nil => rfl
      | cons _ xs ihL => simp [ihL]
    simp only [List.not_mem_nil, decide_false, Bool.not_false, List.length_nil, Nat.add_zero]
    rw [hf]
  | cons a rest ih =>
    intro F hPnd hFnd hsub
    rcases List.nodup_cons.mp hPnd with ⟨ha_rest, hrest_nd⟩
    have haF : a ∈ F := hsub a List.mem_cons_self
    let F' := F.filter (fun x => !(decide (x = a)))
    have hF'nd : F'.Nodup := list_nodup_filter _ F hFnd
    have hF'len : F'.length + 1 = F.length := by
      have hgen : ∀ (L : List α), L.Nodup → a ∈ L → (L.filter (fun x => !(decide (x = a)))).length + 1 = L.length := by
        intro L; induction L with
        | nil => intro _ hm; cases hm
        | cons z zs ihL =>
          intro hnd hm
          rcases List.nodup_cons.mp hnd with ⟨hz, hzs⟩
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hm with rfl | hmr
          · have haux : ∀ R : List α, a ∉ R → R.filter (fun x => !(decide (x = a))) = R := by
              intro R; induction R with
              | nil => intro _; rfl
              | cons u us ihu =>
                intro hnot
                have hne : u ≠ a := fun heq => hnot (heq ▸ List.mem_cons_self)
                simp only [List.filter_cons, hne, decide_false, Bool.not_false, ↓reduceIte]
                congr 1; exact ihu (fun hm' => hnot (List.mem_cons_of_mem u hm'))
            simp [haux zs hz]
          · have hne : z ≠ a := fun heq => hz (heq ▸ hmr)
            simp only [hne, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
            have := ihL hzs hmr; omega
      exact hgen F hFnd haF
    have hsub' : ∀ x ∈ rest, x ∈ F' := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_rest (heq ▸ hx)
      exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), by simp [hne]⟩
    have hfilt_eq : F.filter (fun x => !(decide (x ∈ a :: rest))) = F'.filter (fun x => !(decide (x ∈ rest))) := by
      simp only [F', List.filter_filter]
      apply list_filter_congr
      intro x _
      by_cases hxa : x = a <;> by_cases hxr : x ∈ rest <;> simp [hxa, hxr]
    rw [hfilt_eq]
    have := ih F' hrest_nd hF'nd hsub'
    simp only [List.length_cons]; omega

/-- **Iterative Sunflower Plucking Theorem (`exists_plucked_family`):**
    Any valid family `F` of sorted sets (width `≤ ℓ`, `< n`, size `0` or `≥ 2`) can be
    plucked down to a valid family `F'` of size `≤ fact ℓ * (p - 1) ^ ℓ` such that:
    1. On EVERY graph `G`: `evalFamily F G = true → evalFamily F' G = true` (**ZERO false negatives**),
    2. On `allColorings c n`: the number of false positives `evalFamily F' (colorGraph n f) = true ∧ evalFamily F (colorGraph n f) = false`
       satisfies `fp * (c ^ ℓ) ^ p ≤ F.length * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`! -/
theorem exists_plucked_family (n c ℓ p : Nat) (hℓc : ℓ ≤ c) (hc : c ≥ 1) (hp : p ≥ 2) :
    ∀ (bound : Nat) (F : List SSet), F.length ≤ bound → ValidFamily n ℓ F →
      ∃ F' : List SSet,
        ValidFamily n ℓ F' ∧
        F'.length ≤ fact ℓ * (p - 1) ^ ℓ ∧
        (∀ G : Graph, evalFamily F G = true → evalFamily F' G = true) ∧
        ((allColorings c n).filter (fun f => evalFamily F' (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length *
          (c ^ ℓ) ^ p ≤
        F.length * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
  intro bound
  induction bound with
  | zero =>
    intro F hFlen hFval
    have hF : F = [] := by
      cases F with
      | nil => rfl
      | cons _ _ => simp at hFlen
    subst hF
    refine ⟨[], hFval, by simp, fun _ h => h, ?_⟩
    have hf : ∀ L : List (List Nat), L.filter (fun f => evalFamily [] (colorGraph n f) && !(evalFamily [] (colorGraph n f))) = [] := by
      intro L; induction L with
      | nil => rfl
      | cons _ xs ihL => simp only [List.filter_cons, evalFamily, List.any_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihL
    rw [hf]; simp
  | succ b ih =>
    intro F hFlen hFval
    by_cases hsmall : F.length ≤ fact ℓ * (p - 1) ^ ℓ
    · refine ⟨F, hFval, hsmall, fun _ h => h, ?_⟩
      have hf : ∀ L : List (List Nat), L.filter (fun f => evalFamily F (colorGraph n f) && !(evalFamily F (colorGraph n f))) = [] := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihL =>
          rw [List.filter_cons]
          have hf1 : (evalFamily F (colorGraph n x) && !(evalFamily F (colorGraph n x))) = false := Bool.and_not_self _
          rw [hf1]; exact ihL
      rw [hf]; simp
    · -- `F.length > fact ℓ * (p - 1) ^ ℓ`: apply Erdős–Rado Sunflower Lemma!
      have hFbig : F.length > fact ℓ * (p - 1) ^ ℓ := by omega
      rcases erdos_rado_sunflower_lemma p hp ℓ F hFval.1
        (fun A hA => ⟨(hFval.2 A hA).1, (hFval.2 A hA).2.1⟩) hFbig
        with ⟨P, K, hPlen, hPsub, hKsort, hPsf⟩
      -- Pick any petal `U0 ∈ P` to verify `K ⊆ U0`, hence `|K| ≤ ℓ` and `∀ x ∈ K, x < n`!
      have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
      have hU0 : ∃ U0, U0 ∈ P := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons u _ => exact ⟨u, List.mem_cons_self⟩
      rcases hU0 with ⟨U0, hU0P⟩
      have hKsub_U0 : ∀ x ∈ K, x ∈ U0 := hPsf.2.1 U0 hU0P
      have hKn : ∀ x ∈ K, x < n := fun x hx => (hFval.2 U0 (hPsub U0 hU0P)).2.2.2 x (hKsub_U0 x hx)
      have hKlen_le : K.length ≤ ℓ := by
        have h1 : K.length ≤ U0.length := by
          have hgen : ∀ (A B : SSet), A.Nodup → B.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
            intro A B hAnd hBnd hsub
            have := filter_not_mem_sub_length A B hAnd hBnd hsub; omega
          exact hgen K U0 (isSorted_nodup hKsort) (isSorted_nodup (hFval.2 U0 (hPsub U0 hU0P)).1) hKsub_U0
        exact Nat.le_trans h1 (hFval.2 U0 (hPsub U0 hU0P)).2.1
      -- Form `K0 := canonCore K` and `F1 := dedupList (K0 :: F.filter (· ∉ P))`!
      let K0 := canonCore K
      let Frem := F.filter (fun A => !(decide (A ∈ P)))
      let F1 := dedupList (K0 :: Frem)
      have hFrem_len : Frem.length + p = F.length := by
        have hcongr : Frem = F.filter (fun x => !(@decide (x ∈ P) (@List.instDecidableMemOfLawfulBEq SSet instBEqOfDecidableEq _ x P))) := by
          apply list_filter_congr
          intro A _
          by_cases hAP : A ∈ P <;> simp [hAP]
        rw [hcongr, ← hPlen]
        exact filter_not_mem_sub_length P F hPsf.1 hFval.1 hPsub
      have hF1_len : F1.length + 1 ≤ F.length := by
        have h1 : F1.length ≤ (K0 :: Frem).length := dedupList_length_le _
        simp only [List.length_cons] at h1
        omega
      have hK0_props : IsSorted K0 ∧ K0.length ≤ ℓ ∧ (K0.length = 0 ∨ K0.length ≥ 2) ∧ ∀ x ∈ K0, x < n := by
        unfold K0 canonCore
        by_cases h1 : K.length ≤ 1
        · simp only [h1, ↓reduceIte]
          exact ⟨List.Pairwise.nil, by simp, Or.inl rfl, fun _ hm => by cases hm⟩
        · simp only [h1, ↓reduceIte]
          exact ⟨hKsort, hKlen_le, Or.inr (by omega), hKn⟩
      have hF1_val : ValidFamily n ℓ F1 := by
        refine ⟨dedupList_nodup _, fun U hU => ?_⟩
        rw [mem_dedupList] at hU
        rcases List.mem_cons.mp hU with rfl | hUr
        · exact hK0_props
        · exact hFval.2 U (List.mem_filter.mp hUr).1
      -- Recurse on `F1` (`F1.length ≤ b`)!
      rcases ih F1 (by omega) hF1_val with ⟨F', hF'val, hF'small, hF'mono, hF'fp⟩
      -- Step 1: Monotonicity (`evalFamily F G = true → evalFamily F1 G = true → evalFamily F' G = true`)!
      have hmono1 : ∀ G : Graph, evalFamily F G = true → evalFamily F1 G = true := by
        intro G hFG
        rcases List.any_eq_true.mp hFG with ⟨U, hUF, hUG⟩
        rw [evalFamily_dedupList]
        by_cases hUP : U ∈ P
        · apply evalFamily_mem_true _ G K0 List.mem_cons_self
          rw [evalTerm_canonCore]
          exact evalTerm_subset K U G (hPsf.2.1 U hUP) hUG
        · apply evalFamily_mem_true _ G U (List.mem_cons_of_mem K0 (List.mem_filter.mpr ⟨hUF, by simp [hUP]⟩))
          exact hUG
      -- Step 2: Single-step FP bound from `F` to `F1` via `sunflower_coloring_fp_bound`!
      have hstep_fp :
          ((allColorings c n).filter (fun f => evalFamily F1 (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length *
            (c ^ ℓ) ^ p ≤
          c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
        have hsub_fp :
            ((allColorings c n).filter (fun f => evalFamily F1 (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length ≤
            ((allColorings c n).filter (fun f => allDiffOn K f && P.all (fun U => !(allDiffOn U f)))).length := by
          apply count_filter_mono
          intro f _ hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          rcases hok with ⟨hF1t, hFf⟩
          rw [evalFamily_dedupList] at hF1t
          rcases List.any_eq_true.mp hF1t with ⟨U, hU1, hUt⟩
          rcases List.mem_cons.mp hU1 with rfl | hUrem
          · -- `U = K0`: `evalTerm K0 (colorGraph n f) = true` -> `allDiffOn K f = true`!
            rw [evalTerm_canonCore, evalTerm_colorGraph_eq_allDiffOn n K f hKn] at hUt
            simp only [Bool.and_eq_true, hUt, true_and, List.all_eq_true, Bool.not_eq_true']
            intro W hWP
            rw [← evalTerm_colorGraph_eq_allDiffOn n W f (fun x hx => (hFval.2 W (hPsub W hWP)).2.2.2 x hx)]
            cases hW : evalTerm W (colorGraph n f)
            · rfl
            · exfalso
              have hFt := evalFamily_mem_true F (colorGraph n f) W (hPsub W hWP) hW
              rw [hFt] at hFf; cases hFf
          · -- `U ∈ Frem ⊆ F`: impossible since `evalFamily F (colorGraph n f) = false`!
            exfalso
            have hFt := evalFamily_mem_true F (colorGraph n f) U (List.mem_filter.mp hUrem).1 hUt
            rw [hFt] at hFf; cases hFf
        have hsf_bd := sunflower_coloring_fp_bound c n ℓ p hℓc hc P K hPlen (isSorted_nodup hKsort)
          (fun U hU => ⟨(hFval.2 U (hPsub U hU)).1, (hFval.2 U (hPsub U hU)).2.1, (hFval.2 U (hPsub U hU)).2.2.2⟩)
          hKn hPsf
        exact Nat.le_trans (Nat.mul_le_mul_right _ hsub_fp) hsf_bd
      -- Step 3: Triangle inequality on FP: `(F' ∧ !F) → (F' ∧ !F1) ∨ (F1 ∧ !F)`!
      have htri :
          ((allColorings c n).filter (fun f => evalFamily F' (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length ≤
          ((allColorings c n).filter (fun f => evalFamily F' (colorGraph n f) && !(evalFamily F1 (colorGraph n f)))).length +
          ((allColorings c n).filter (fun f => evalFamily F1 (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length := by
        have h1 :
            ((allColorings c n).filter (fun f => evalFamily F' (colorGraph n f) && !(evalFamily F (colorGraph n f)))).length ≤
            ((allColorings c n).filter (fun f =>
              (evalFamily F' (colorGraph n f) && !(evalFamily F1 (colorGraph n f))) ||
              (evalFamily F1 (colorGraph n f) && !(evalFamily F (colorGraph n f))))).length := by
          apply count_filter_mono
          intro f _ hok
          cases h1 : evalFamily F1 (colorGraph n f)
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
            simp [h1, hok.1]
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
            simp [h1, hok.2]
        exact Nat.le_trans h1 (count_filter_or_le _ _ _)
      refine ⟨F', hF'val, hF'small, fun G hG => hF'mono G (hmono1 G hG), ?_⟩
      have hmul_tri := Nat.mul_le_mul_right ((c ^ ℓ) ^ p) htri
      rw [Nat.add_mul] at hmul_tri
      have hsum_le :
          F1.length * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p + c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p ≤
          F.length * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
        have h1 : F1.length * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p + 1 * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p =
            (F1.length + 1) * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
          rw [Nat.add_mul, Nat.add_mul]
        simp only [Nat.one_mul] at h1
        rw [h1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF1_len)
      exact Nat.le_trans hmul_tri (Nat.le_trans (Nat.add_le_add hF'fp hstep_fp) hsum_le)

/-- Helper: `any` over a list `F` of predicates `p` has filter count `≤ ∑_{U ∈ F} filter count(U)`. -/
theorem count_filter_any_le {α β : Type} (L : List α) (F : List β) (p : β → α → Bool) :
    (L.filter (fun x => F.any (fun U => p U x))).length ≤
    (F.map (fun U => (L.filter (p U)).length)).sum := by
  induction F with
  | nil =>
    have hf : ∀ M : List α, M.filter (fun _ => false) = [] := by
      intro M; induction M with
      | nil => rfl
      | cons _ xs ihM => simp [ihM]
    simp [hf]
  | cons U rest ih =>
    have heq : L.filter (fun x => (U :: rest).any (fun W => p W x)) =
        L.filter (fun x => p U x || rest.any (fun W => p W x)) := by
      apply list_filter_congr; intro x _; simp [List.any_cons]
    rw [heq]
    have h1 := count_filter_or_le L (p U) (fun x => rest.any (fun W => p W x))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Helper: `sum (L.map g) ≤ L.length * B` whenever `∀ x ∈ L, g x ≤ B`. -/
theorem sum_map_le_mul {α : Type} (L : List α) (g : α → Nat) (B : Nat)
    (h : ∀ x ∈ L, g x ≤ B) : (L.map g).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Helper: `badPos` checks whether ANY wire `w < vals.length` has a false negative on `G`. -/
def badPos (G : Graph) (vals : List Bool) (approx : List (List SSet)) : Bool :=
  (List.range vals.length).any (fun w => vals.getD w false && !(evalFamily (approx.getD w []) G))

/-- Helper: `badNeg` checks whether ANY wire `w < vals.length` has a false positive on `G`. -/
def badNeg (G : Graph) (vals : List Bool) (approx : List (List SSet)) : Bool :=
  (List.range vals.length).any (fun w => !(vals.getD w false) && evalFamily (approx.getD w []) G)

theorem badPos_false_imp (G : Graph) (vals : List Bool) (approx : List (List SSet))
    (h : badPos G vals approx = false) (w : Nat) :
    vals.getD w false = true → evalFamily (approx.getD w []) G = true := by
  intro hw
  by_cases hlt : w < vals.length
  · cases he : evalFamily (approx.getD w []) G
    · exfalso
      have hbad : badPos G vals approx = true :=
        List.any_eq_true.mpr ⟨w, List.mem_range.mpr hlt, by rw [hw, he]; rfl⟩
      rw [hbad] at h; cases h
    · rfl
  · -- Out of range: `vals.getD w false = false`, contradiction!
    have hout : ∀ (L : List Bool) (i : Nat), ¬(i < L.length) → L.getD i false = false := by
      intro L i; induction L generalizing i with
      | nil => intro _; rfl
      | cons _ xs ihL =>
        intro hi; cases i with
        | zero => simp at hi
        | succ i' => exact ihL i' (by simp at hi; omega)
    rw [hout vals w hlt] at hw; cases hw

theorem badNeg_false_imp (G : Graph) (vals : List Bool) (approx : List (List SSet))
    (hlen : approx.length = vals.length)
    (h : badNeg G vals approx = false) (w : Nat) :
    evalFamily (approx.getD w []) G = true → vals.getD w false = true := by
  intro he
  by_cases hlt : w < vals.length
  · cases hw : vals.getD w false
    · exfalso
      have hbad : badNeg G vals approx = true :=
        List.any_eq_true.mpr ⟨w, List.mem_range.mpr hlt, by rw [hw, he]; rfl⟩
      rw [hbad] at h; cases h
    · rfl
  · -- Out of range: `approx.getD w [] = []`, so `evalFamily [] G = false`, contradiction!
    have hout : ∀ (L : List (List SSet)) (i : Nat), ¬(i < L.length) → L.getD i [] = [] := by
      intro L i; induction L generalizing i with
      | nil => intro _; rfl
      | cons _ xs ihL =>
        intro hi; cases i with
        | zero => simp at hi
        | succ i' => exact ihL i' (by simp at hi; omega)
    rw [hout approx w (by omega)] at he
    simp [evalFamily] at he

theorem list_getD_append_left {α : Type} (L : List α) (x d : α) (i : Nat) (hi : i < L.length) :
    (L ++ [x]).getD i d = L.getD i d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by simp at hi; omega)

theorem list_getD_append_last {α : Type} (L : List α) (x d : α) :
    (L ++ [x]).getD L.length d = x := by
  induction L with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem badPos_append_iff (G : Graph) (vals : List Bool) (approx : List (List SSet))
    (hlen : approx.length = vals.length) (v : Bool) (F : List SSet) :
    badPos G (vals ++ [v]) (approx ++ [F]) = (badPos G vals approx || (v && !(evalFamily F G))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [badPos, Bool.or_eq_true, List.any_eq_true, List.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨w, hw, hok⟩
    by_cases hlt : w < vals.length
    · rw [list_getD_append_left vals v false w hlt, list_getD_append_left approx F [] w (by omega)] at hok
      exact Or.inl ⟨w, hlt, hok⟩
    · have heq : w = vals.length := by omega
      subst heq
      rw [list_getD_append_last vals v false, ← hlen, list_getD_append_last approx F []] at hok
      exact Or.inr hok
  · rintro (⟨w, hlt, hok⟩ | hlast)
    · refine ⟨w, by omega, ?_⟩
      rw [list_getD_append_left vals v false w hlt, list_getD_append_left approx F [] w (by omega)]
      exact hok
    · refine ⟨vals.length, by omega, ?_⟩
      rw [list_getD_append_last vals v false, ← hlen, list_getD_append_last approx F []]
      exact hlast

theorem badNeg_append_iff (G : Graph) (vals : List Bool) (approx : List (List SSet))
    (hlen : approx.length = vals.length) (v : Bool) (F : List SSet) :
    badNeg G (vals ++ [v]) (approx ++ [F]) = (badNeg G vals approx || (!v && evalFamily F G)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [badNeg, Bool.or_eq_true, List.any_eq_true, List.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨w, hw, hok⟩
    by_cases hlt : w < vals.length
    · rw [list_getD_append_left vals v false w hlt, list_getD_append_left approx F [] w (by omega)] at hok
      exact Or.inl ⟨w, hlt, hok⟩
    · have heq : w = vals.length := by omega
      subst heq
      rw [list_getD_append_last vals v false, ← hlen, list_getD_append_last approx F []] at hok
      exact Or.inr hok
  · rintro (⟨w, hlt, hok⟩ | hlast)
    · refine ⟨w, by omega, ?_⟩
      rw [list_getD_append_left vals v false w hlt, list_getD_append_left approx F [] w (by omega)]
      exact hok
    · refine ⟨vals.length, by omega, ?_⟩
      rw [list_getD_append_last vals v false, ← hlen, list_getD_append_last approx F []]
      exact hlast

/-- Helper: `evalWiresAux (C ++ [g]) G vals = evalWiresAux C G vals ++ [evalMonGate (evalWiresAux C G vals) G g]`. -/
theorem evalWiresAux_append_singleton (C : List MonGate) (g : MonGate) (G : Graph) (vals : List Bool) :
    evalWiresAux (C ++ [g]) G vals =
    evalWiresAux C G vals ++ [evalMonGate (evalWiresAux C G vals) G g] := by
  induction C generalizing vals with
  | nil => rfl
  | cons g0 rest ih =>
    simp only [List.cons_append, evalWiresAux]
    exact ih (vals ++ [evalMonGate vals G g0])

theorem evalWiresAux_length (C : List MonGate) (G : Graph) (vals : List Bool) :
    (evalWiresAux C G vals).length = vals.length + C.length := by
  induction C generalizing vals with
  | nil => simp [evalWiresAux]
  | cons g rest ih =>
    simp only [evalWiresAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalWires_length (C : MonCirc) (G : Graph) :
    (evalWires C G).length = C.length := by
  unfold evalWires; rw [evalWiresAux_length]; simp

theorem list_split_last {α : Type} : ∀ L : List α, L = [] ∨ ∃ pref x, L = pref ++ [x] := by
  intro L
  induction L with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    rcases ih with rfl | ⟨pref, x, rfl⟩
    · exact Or.inr ⟨[], a, rfl⟩
    · exact Or.inr ⟨a :: pref, x, rfl⟩

/-- **Gate-by-Gate Monotone Circuit Approximator Construction (`approxCircuit_error_bounds`):**
    For EVERY monotone DAG circuit `C : MonCirc`, there exists a sequence `approx` of `C.length`
    valid approximator families (each of size `≤ M_lim := fact ℓ * (p - 1) ^ ℓ`), such that:
    - Positive (False-Negative) union bound over `kSubsets n k`:
      `fnCount ≤ C.length * M_lim ^ 2 * choose (n - (ℓ + 1)) (k - (ℓ + 1))`
    - Negative (False-Positive) union bound over `allColorings c n`:
      `fpCount * (c ^ ℓ) ^ p ≤ C.length * M_lim ^ 2 * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`! -/
theorem approxCircuit_error_bounds (n k c ℓ p : Nat)
    (hkn : k ≤ n) (hℓ2 : ℓ ≥ 2) (hℓc : ℓ ≤ c) (hc : c ≥ 1) (hp : p ≥ 2) :
    let M_lim := fact ℓ * (p - 1) ^ ℓ
    ∀ (len : Nat) (C : MonCirc), C.length = len →
      ∃ approx : List (List SSet),
        approx.length = C.length ∧
        (∀ F ∈ approx, ValidFamily n ℓ F ∧ F.length ≤ M_lim) ∧
        ((kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires C (cliqueGraph n S)) approx)).length ≤
          C.length * M_lim ^ 2 * choose (n - (ℓ + 1)) (k - (ℓ + 1)) ∧
        ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length *
          (c ^ ℓ) ^ p ≤
          C.length * M_lim ^ 2 * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
  intro M_lim len
  have hMlim_ge2 : M_lim ≥ 2 := by
    have hfact2 : fact ℓ ≥ 2 := by
      cases ℓ with
      | zero => omega
      | succ l1 =>
        cases l1 with
        | zero => omega
        | succ l2 =>
          have hfact_eq : fact (l2 + 2) = (l2 + 2) * ((l2 + 1) * fact l2) := rfl
          rw [hfact_eq]
          have hfp := fact_pos l2
          have hmul1 : (l2 + 1) * fact l2 ≥ 1 * 1 := Nat.mul_le_mul (by omega) hfp
          have hmul2 : (l2 + 2) * ((l2 + 1) * fact l2) ≥ 2 * (1 * 1) := Nat.mul_le_mul (by omega) hmul1
          omega
    have hpow1 : (p - 1) ^ ℓ ≥ 1 := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul hfact2 hpow1
    dsimp only [M_lim]; omega
  have h2M_le_M2 : 2 * M_lim ≤ M_lim ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right M_lim hMlim_ge2
  induction len with
  | zero =>
    intro C hClen
    have hC : C = [] := by
      cases C with
      | nil => rfl
      | cons _ _ => simp at hClen
    subst hC
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_, ?_⟩
    · have hf : ∀ L : List SSet, L.filter (fun S => badPos (cliqueGraph n S) [] []) = [] := by
        intro L; induction L with
        | nil => rfl
        | cons _ xs ihL => simp [badPos, ihL]
      simp [evalWires, evalWiresAux, hf]
    · have hf : ∀ L : List (List Nat), L.filter (fun f => badNeg (colorGraph n f) [] []) = [] := by
        intro L; induction L with
        | nil => rfl
        | cons _ xs ihL => simp [badNeg, ihL]
      simp [evalWires, evalWiresAux, hf]
  | succ m ih =>
    intro C hClen
    rcases list_split_last C with rfl | ⟨C0, g, rfl⟩
    · simp at hClen
    have hC0len : C0.length = m := by simp at hClen; omega
    rcases ih C0 hC0len with ⟨approx0, happ_len, happ_val, happ_fn, happ_fp⟩
    have hget_val : ∀ i : Nat, ValidFamily n ℓ (approx0.getD i []) ∧ (approx0.getD i []).length ≤ M_lim := by
      intro i
      by_cases hi : i < approx0.length
      · have hmem : ∀ (L : List (List SSet)) (j : Nat), j < L.length → L.getD j [] ∈ L := by
          intro L j; induction L generalizing j with
          | nil => intro hj; simp at hj
          | cons a rest ihL =>
            intro hj; cases j with
            | zero => exact List.mem_cons_self
            | succ j' => exact List.mem_cons_of_mem a (ihL j' (by simp at hj; omega))
        exact happ_val _ (hmem approx0 i hi)
      · have hout : ∀ (L : List (List SSet)) (j : Nat), ¬(j < L.length) → L.getD j [] = [] := by
          intro L j; induction L generalizing j with
          | nil => intro _; rfl
          | cons _ rest ihL =>
            intro hj; cases j with
            | zero => simp at hj
            | succ j' => exact ihL j' (by simp at hj; omega)
        rw [hout approx0 i hi]
        exact ⟨⟨List.nodup_nil, fun _ hm => by cases hm⟩, by simp⟩
    -- Build the new gate approximator `F` and bound its single-gate errors `(newFN, newFP)`!
    have hgate :
        ∃ F : List SSet,
          ValidFamily n ℓ F ∧ F.length ≤ M_lim ∧
          ((kSubsets n k).filter (fun S =>
            !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
            evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) g &&
            !(evalFamily F (cliqueGraph n S)))).length ≤
            M_lim ^ 2 * choose (n - (ℓ + 1)) (k - (ℓ + 1)) ∧
          ((allColorings c n).filter (fun f =>
            !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
            !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) g) &&
            evalFamily F (colorGraph n f))).length * (c ^ ℓ) ^ p ≤
            M_lim ^ 2 * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
      cases g with
      | edge u v =>
        -- Leaf gate `edge u v`: exact on EVERY `cliqueGraph n S` AND EVERY `colorGraph n f`!
        by_cases hvalid : u < n ∧ v < n ∧ u ≠ v
        · let E := sInsert u [v]
          have hE_s : IsSorted E := isSorted_sInsert u [v] (List.pairwise_singleton _ _)
          have hE_len : E.length = 2 := by
            unfold E sInsert
            by_cases hlt : u < v
            · simp [hlt]
            · simp [hlt, hvalid.2.2, sInsert]
          have hE_n : ∀ x ∈ E, x < n := by
            intro x hx
            rcases (mem_sInsert u x [v]).mp hx with rfl | hx'
            · exact hvalid.1
            · simp only [List.mem_singleton] at hx'; subst hx'; exact hvalid.2.1
          have hF_exact : ∀ G : Graph, (∀ a b, G a b = G b a) → evalFamily [E] G = G u v := by
            intro G hsym
            apply Bool.eq_iff_iff.mpr
            simp only [evalFamily, List.any_cons, List.any_nil, Bool.or_false, evalTerm, List.all_eq_true]
            constructor
            · intro h
              have h1 := h u ((mem_sInsert u u [v]).mpr (Or.inl rfl)) v ((mem_sInsert u v [v]).mpr (Or.inr List.mem_cons_self))
              have hbeq : (u == v) = false := beq_false_of_ne hvalid.2.2
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
            · intro huv a ha b hb
              have ha' := (mem_sInsert u a [v]).mp ha
              have hb' := (mem_sInsert u b [v]).mp hb
              rcases ha' with hau | hav <;> rcases hb' with hbu | hbv
              · rw [hau, hbu]; simp
              · simp only [List.mem_singleton] at hbv
                rw [hau, hbv]
                have hbeq : (u == v) = false := beq_false_of_ne hvalid.2.2
                simp [hbeq, huv]
              · simp only [List.mem_singleton] at hav
                rw [hav, hbu]
                have hbeq : (v == u) = false := beq_false_of_ne (Ne.symm hvalid.2.2)
                simp [hbeq, hsym v u, huv]
              · simp only [List.mem_singleton] at hav hbv
                rw [hav, hbv]; simp
          refine ⟨[E], ⟨List.pairwise_singleton _ E, fun U hU => ?_⟩, by simp; omega, ?_, ?_⟩
          · simp only [List.mem_singleton] at hU; subst hU
            exact ⟨hE_s, by omega, Or.inr (by omega), hE_n⟩
          · have h0 : ∀ L : List SSet,
                L.filter (fun S => !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
                  evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) (MonGate.edge u v) &&
                  !(evalFamily [E] (cliqueGraph n S))) = [] := by
              intro L; induction L with
              | nil => rfl
              | cons S rest ihL =>
                simp only [List.filter_cons, evalMonGate, hF_exact (cliqueGraph n S) (cliqueGraph_symm n S)]
                cases cliqueGraph n S u v
                · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihL
                · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ihL
            rw [h0]; simp
          · have hcol_sym : ∀ f a b, colorGraph n f a b = colorGraph n f b a := by
              intro f a b; simp only [colorGraph]
              by_cases h : a < n ∧ b < n ∧ a ≠ b ∧ f.getD a 0 ≠ f.getD b 0
              · have h' : b < n ∧ a < n ∧ b ≠ a ∧ f.getD b 0 ≠ f.getD a 0 := ⟨h.2.1, h.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩
                rw [decide_eq_true h, decide_eq_true h']
              · have h' : ¬(b < n ∧ a < n ∧ b ≠ a ∧ f.getD b 0 ≠ f.getD a 0) := fun hc =>
                  h ⟨hc.2.1, hc.1, Ne.symm hc.2.2.1, Ne.symm hc.2.2.2⟩
                rw [decide_eq_false h, decide_eq_false h']
            have h0 : ∀ L : List (List Nat),
                L.filter (fun f => !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
                  !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) (MonGate.edge u v)) &&
                  evalFamily [E] (colorGraph n f)) = [] := by
              intro L; induction L with
              | nil => rfl
              | cons f rest ihL =>
                simp only [List.filter_cons, evalMonGate, hF_exact (colorGraph n f) (hcol_sym f)]
                cases colorGraph n f u v
                · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ihL
                · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihL
            rw [h0]; simp
        · -- Invalid edge (`¬(u < n ∧ v < n ∧ u ≠ v)`): always `false` on all test graphs -> `F := []`!
          refine ⟨[], ⟨List.nodup_nil, fun _ hm => by cases hm⟩, by simp, ?_, ?_⟩
          · have h0 : ∀ L : List SSet,
                L.filter (fun S => !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
                  evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) (MonGate.edge u v) &&
                  !(evalFamily [] (cliqueGraph n S))) = [] := by
              intro L; induction L with
              | nil => rfl
              | cons S rest ihL =>
                have hf : cliqueGraph n S u v = false := by
                  simp only [cliqueGraph, decide_eq_false_iff_not]; intro h; exact hvalid ⟨h.1, h.2.1, h.2.2.1⟩
                simp only [List.filter_cons, evalMonGate, hf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact ihL
            rw [h0]; simp
          · have h0 : ∀ L : List (List Nat),
                L.filter (fun f => !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
                  !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) (MonGate.edge u v)) &&
                  evalFamily [] (colorGraph n f)) = [] := by
              intro L; induction L with
              | nil => rfl
              | cons f rest ihL =>
                rw [List.filter_cons]
                have hf1 : (!(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
                  !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) (MonGate.edge u v)) &&
                  evalFamily [] (colorGraph n f)) = false := by
                  simp [evalFamily]
                rw [hf1]; exact ihL
            rw [h0]; simp
      | mOr i j =>
        -- OR gate: `F_raw := dedupList (Fi ++ Fj)` has length `≤ 2 * M_lim ≤ M_lim ^ 2`; pluck to `F'`!
        let Fi := approx0.getD i []
        let Fj := approx0.getD j []
        let Fraw := dedupList (Fi ++ Fj)
        have hFi := hget_val i
        have hFj := hget_val j
        have hFraw_val : ValidFamily n ℓ Fraw := by
          refine ⟨dedupList_nodup _, fun U hU => ?_⟩
          rw [mem_dedupList, List.mem_append] at hU
          rcases hU with h1 | h2
          · exact hFi.1.2 U h1
          · exact hFj.1.2 U h2
        have hFraw_len : Fraw.length ≤ M_lim ^ 2 := by
          have h1 : Fraw.length ≤ (Fi ++ Fj).length := dedupList_length_le _
          rw [List.length_append] at h1
          have h2 : Fi.length + Fj.length ≤ 2 * M_lim := by
            have hFi2 : Fi.length ≤ M_lim := hFi.2
            have hFj2 : Fj.length ≤ M_lim := hFj.2
            omega
          exact Nat.le_trans (Nat.le_trans h1 h2) h2M_le_M2
        rcases exists_plucked_family n c ℓ p hℓc hc hp Fraw.length Fraw (Nat.le_refl _) hFraw_val
          with ⟨F', hF'val, hF'small, hF'mono, hF'fp⟩
        refine ⟨F', hF'val, hF'small, ?_, ?_⟩
        · -- ZERO false negatives for OR gate!
          have h0 : ∀ L : List SSet,
              L.filter (fun S => !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
                evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) (MonGate.mOr i j) &&
                !(evalFamily F' (cliqueGraph n S))) = [] := by
            intro L; induction L with
            | nil => rfl
            | cons S rest ihL =>
              simp only [List.filter_cons, evalMonGate]
              cases hbp : badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0
              · cases hv : ((evalWires C0 (cliqueGraph n S)).getD i false || (evalWires C0 (cliqueGraph n S)).getD j false)
                · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihL
                · have hraw : evalFamily Fraw (cliqueGraph n S) = true := by
                    rw [evalFamily_dedupList]
                    rcases Bool.or_eq_true _ _ |>.mp hv with hi | hj
                    · have h1 := badPos_false_imp _ _ _ hbp i hi
                      rcases List.any_eq_true.mp h1 with ⟨U, hU, hUt⟩
                      exact evalFamily_mem_true _ _ U (List.mem_append.mpr (Or.inl hU)) hUt
                    · have h1 := badPos_false_imp _ _ _ hbp j hj
                      rcases List.any_eq_true.mp h1 with ⟨U, hU, hUt⟩
                      exact evalFamily_mem_true _ _ U (List.mem_append.mpr (Or.inr hU)) hUt
                  have hF't := hF'mono (cliqueGraph n S) hraw
                  simp only [hF't, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ihL
              · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihL
          rw [h0]; simp
        · -- False positives for OR gate come purely from plucking `Fraw` -> `F'`!
          have hsub_fp :
              ((allColorings c n).filter (fun f =>
                !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
                !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) (MonGate.mOr i j)) &&
                evalFamily F' (colorGraph n f))).length ≤
              ((allColorings c n).filter (fun f =>
                evalFamily F' (colorGraph n f) && !(evalFamily Fraw (colorGraph n f)))).length := by
            apply count_filter_mono
            intro f _ hok
            simp only [evalMonGate, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hok
            rcases hok with ⟨⟨hbn, ⟨hvi, hvj⟩⟩, hF't⟩
            have hraw_f : evalFamily Fraw (colorGraph n f) = false := by
              cases hrt : evalFamily Fraw (colorGraph n f)
              · rfl
              · exfalso
                rw [evalFamily_dedupList] at hrt
                rcases List.any_eq_true.mp hrt with ⟨U, hU, hUt⟩
                rcases List.mem_append.mp hU with hUi | hUj
                · have h1 := badNeg_false_imp _ _ _ (by rw [happ_len, evalWires_length]) hbn i
                    (evalFamily_mem_true Fi _ U hUi hUt)
                  rw [h1] at hvi; cases hvi
                · have h1 := badNeg_false_imp _ _ _ (by rw [happ_len, evalWires_length]) hbn j
                    (evalFamily_mem_true Fj _ U hUj hUt)
                  rw [h1] at hvj; cases hvj
            simp [hF't, hraw_f]
          have hstep1 := Nat.le_trans (Nat.mul_le_mul_right _ hsub_fp) hF'fp
          exact Nat.le_trans hstep1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFraw_len))
      | mAnd i j =>
        -- AND gate: form pairwise unions `F_all := Fi.flatMap (fun A => Fj.map (fun B => sUnion A B))` (`≤ M_lim^2`),
        -- split into `F_small` (size `≤ ℓ`) and `F_big` (size `> ℓ`), and pluck `dedupList F_small`!
        let Fi := approx0.getD i []
        let Fj := approx0.getD j []
        let Fall := Fi.flatMap (fun A => Fj.map (fun B => sUnion A B))
        let Fsmall := dedupList (Fall.filter (fun U => decide (U.length ≤ ℓ)))
        let Fbig := Fall.filter (fun U => !(decide (U.length ≤ ℓ)))
        have hFi := hget_val i
        have hFj := hget_val j
        have hFall_len : Fall.length ≤ M_lim ^ 2 := by
          have hflat : ∀ (L1 L2 : List SSet), (L1.flatMap (fun A => L2.map (fun B => sUnion A B))).length = L1.length * L2.length := by
            intro L1 L2; induction L1 with
            | nil => simp
            | cons _ xs ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihL, Nat.succ_mul]; omega
          rw [hflat, Nat.pow_two]
          exact Nat.mul_le_mul hFi.2 hFj.2
        have hFall_props : ∀ U ∈ Fall, IsSorted U ∧ (U.length = 0 ∨ U.length ≥ 2) ∧ ∀ x ∈ U, x < n := by
          intro U hU
          rcases List.mem_flatMap.mp hU with ⟨A, hA, hU'⟩
          rcases List.mem_map.mp hU' with ⟨B, hB, rfl⟩
          have hAp := hFi.1.2 A hA
          have hBp := hFj.1.2 B hB
          refine ⟨isSorted_sUnion A B hBp.1, ?_, ?_⟩
          · rcases hAp.2.2.1 with hA0 | hA2
            · cases A with
              | nil => exact hBp.2.2.1
              | cons _ _ => simp at hA0
            · -- `A ⊆ sUnion A B` and both `Nodup`, so `(sUnion A B).length ≥ A.length ≥ 2`!
              have hle : A.length ≤ (sUnion A B).length := by
                have := filter_not_mem_sub_length A (sUnion A B) (isSorted_nodup hAp.1)
                  (isSorted_nodup (isSorted_sUnion A B hBp.1)) (fun x hx => (mem_sUnion x A B).mpr (Or.inl hx))
                omega
              exact Or.inr (by omega)
          · intro x hx
            rcases (mem_sUnion x A B).mp hx with hxA | hxB
            · exact hAp.2.2.2 x hxA
            · exact hBp.2.2.2 x hxB
        have hFsmall_val : ValidFamily n ℓ Fsmall := by
          refine ⟨dedupList_nodup _, fun U hU => ?_⟩
          rw [mem_dedupList] at hU
          rcases List.mem_filter.mp hU with ⟨hUall, hle⟩
          have hp := hFall_props U hUall
          exact ⟨hp.1, of_decide_eq_true hle, hp.2.1, hp.2.2⟩
        have hFsmall_len : Fsmall.length ≤ M_lim ^ 2 := by
          have h1 : Fsmall.length ≤ (Fall.filter (fun U => decide (U.length ≤ ℓ))).length := dedupList_length_le _
          have h2 : ∀ (L : List SSet) (q : SSet → Bool), (L.filter q).length ≤ L.length := by
            intro L q; induction L with
            | nil => simp
            | cons x xs ihL => simp only [List.filter_cons, List.length_cons]; cases q x <;> simp <;> omega
          exact Nat.le_trans h1 (Nat.le_trans (h2 _ _) hFall_len)
        have hFbig_len : Fbig.length ≤ M_lim ^ 2 := by
          have h2 : ∀ (L : List SSet) (q : SSet → Bool), (L.filter q).length ≤ L.length := by
            intro L q; induction L with
            | nil => simp
            | cons x xs ihL => simp only [List.filter_cons, List.length_cons]; cases q x <;> simp <;> omega
          exact Nat.le_trans (h2 _ _) hFall_len
        rcases exists_plucked_family n c ℓ p hℓc hc hp Fsmall.length Fsmall (Nat.le_refl _) hFsmall_val
          with ⟨F', hF'val, hF'small, hF'mono, hF'fp⟩
        refine ⟨F', hF'val, hF'small, ?_, ?_⟩
        · -- Positive (FN) bound for AND gate: every FN `S` must contain some `U ∈ Fbig` (size `≥ ℓ + 1`)!
          have hsub_fn :
              ((kSubsets n k).filter (fun S =>
                !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
                evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) (MonGate.mAnd i j) &&
                !(evalFamily F' (cliqueGraph n S)))).length ≤
              ((kSubsets n k).filter (fun S => Fbig.any (fun U => U.all (fun x => decide (x ∈ S))))).length := by
            apply count_filter_mono
            intro S _ hok
            simp only [evalMonGate, Bool.and_eq_true, Bool.not_eq_true'] at hok
            rcases hok with ⟨⟨hbp, ⟨hvi, hvj⟩⟩, hF'f⟩
            have hFi_t := badPos_false_imp _ _ _ hbp i hvi
            have hFj_t := badPos_false_imp _ _ _ hbp j hvj
            rcases List.any_eq_true.mp hFi_t with ⟨A, hA, hAt⟩
            rcases List.any_eq_true.mp hFj_t with ⟨B, hB, hBt⟩
            have hAp := hFi.1.2 A hA
            have hBp := hFj.1.2 B hB
            let U := sUnion A B
            have hUall : U ∈ Fall := List.mem_flatMap.mpr ⟨A, hA, List.mem_map.mpr ⟨B, hB, rfl⟩⟩
            have hUt : evalTerm U (cliqueGraph n S) = true :=
              evalTerm_sUnion_cliqueGraph n S A B hAp.1 hAp.2.2.1 hAp.2.2.2 hBp.1 hBp.2.2.1 hBp.2.2.2 hAt hBt
            -- `U` CANNOT have `U.length ≤ ℓ` (otherwise `U ∈ Fsmall`, so `evalFamily F' = true`, contradiction)!
            have hUgt : ¬(U.length ≤ ℓ) := by
              intro hle
              have hUsm : U ∈ Fsmall := (mem_dedupList _ _).mpr (List.mem_filter.mpr ⟨hUall, decide_eq_true hle⟩)
              have hF't := hF'mono (cliqueGraph n S) (evalFamily_mem_true Fsmall _ U hUsm hUt)
              rw [hF't] at hF'f; cases hF'f
            have hUbig : U ∈ Fbig := List.mem_filter.mpr ⟨hUall, by simp [hUgt]⟩
            have hUsubS : ∀ x ∈ U, x ∈ S :=
              subset_of_evalTerm_cliqueGraph n U S (by omega) (isSorted_nodup (hFall_props U hUall).1) hUt
            exact List.any_eq_true.mpr ⟨U, hUbig, List.all_eq_true.mpr (fun x hx => decide_eq_true (hUsubS x hx))⟩
          have hany := count_filter_any_le (kSubsets n k) Fbig (fun U S => U.all (fun x => decide (x ∈ S)))
          have hsum := sum_map_le_mul Fbig (fun U => ((kSubsets n k).filter (fun S => U.all (fun x => decide (x ∈ S)))).length)
            (choose (n - (ℓ + 1)) (k - (ℓ + 1))) (by
              intro U hU
              rcases List.mem_filter.mp hU with ⟨hUall, hgt⟩
              have hUgt : U.length ≥ ℓ + 1 := by
                have : ¬(U.length ≤ ℓ) := by intro hle; simp [hle] at hgt
                omega
              have hUp := hFall_props U hUall
              exact count_kSubsets_containing_le n k (ℓ + 1) hkn U hUp.1 hUp.2.2 hUgt)
          exact Nat.le_trans hsub_fn (Nat.le_trans hany (Nat.le_trans hsum (Nat.mul_le_mul_right _ hFbig_len)))
        · -- Negative (FP) bound for AND gate: every FP comes from plucking `Fsmall` -> `F'`!
          have hsub_fp :
              ((allColorings c n).filter (fun f =>
                !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
                !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) (MonGate.mAnd i j)) &&
                evalFamily F' (colorGraph n f))).length ≤
              ((allColorings c n).filter (fun f =>
                evalFamily F' (colorGraph n f) && !(evalFamily Fsmall (colorGraph n f)))).length := by
            apply count_filter_mono
            intro f _ hok
            simp only [evalMonGate, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hok
            rcases hok with ⟨⟨hbn, hvij⟩, hF't⟩
            have hsm_f : evalFamily Fsmall (colorGraph n f) = false := by
              cases hst : evalFamily Fsmall (colorGraph n f)
              · rfl
              · exfalso
                rw [evalFamily_dedupList] at hst
                rcases List.any_eq_true.mp hst with ⟨U, hU, hUt⟩
                rcases List.mem_flatMap.mp (List.mem_filter.mp hU).1 with ⟨A, hA, hU'⟩
                rcases List.mem_map.mp hU' with ⟨B, hB, rfl⟩
                rcases evalTerm_sUnion A B (colorGraph n f) hUt with ⟨hAt, hBt⟩
                have hvi := badNeg_false_imp _ _ _ (by rw [happ_len, evalWires_length]) hbn i
                  (evalFamily_mem_true Fi _ A hA hAt)
                have hvj := badNeg_false_imp _ _ _ (by rw [happ_len, evalWires_length]) hbn j
                  (evalFamily_mem_true Fj _ B hB hBt)
                rcases hvij with hi | hj
                · rw [hvi] at hi; cases hi
                · rw [hvj] at hj; cases hj
            simp [hF't, hsm_f]
          have hstep1 := Nat.le_trans (Nat.mul_le_mul_right _ hsub_fp) hF'fp
          exact Nat.le_trans hstep1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFsmall_len))
    rcases hgate with ⟨F, hFval, hFsmall, hFfn, hFfp⟩
    refine ⟨approx0 ++ [F], by simp [happ_len], ?_, ?_, ?_⟩
    · intro X hX
      rcases List.mem_append.mp hX with h1 | h2
      · exact happ_val X h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hFval, hFsmall⟩
    · -- Combine positive error bound for `C0 ++ [g]`!
      have htri_fn :
          ((kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires (C0 ++ [g]) (cliqueGraph n S)) (approx0 ++ [F]))).length ≤
          ((kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0)).length +
          ((kSubsets n k).filter (fun S =>
            !(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
            evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) g &&
            !(evalFamily F (cliqueGraph n S)))).length := by
        have h1 :
            ((kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires (C0 ++ [g]) (cliqueGraph n S)) (approx0 ++ [F]))).length ≤
            ((kSubsets n k).filter (fun S =>
              badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0 ||
              (!(badPos (cliqueGraph n S) (evalWires C0 (cliqueGraph n S)) approx0) &&
               evalMonGate (evalWires C0 (cliqueGraph n S)) (cliqueGraph n S) g &&
               !(evalFamily F (cliqueGraph n S))))).length := by
          apply count_filter_mono
          intro S _ hok
          unfold evalWires at hok ⊢
          rw [evalWiresAux_append_singleton] at hok
          rw [badPos_append_iff _ _ _ (by rw [happ_len]; exact (evalWires_length C0 _).symm)] at hok
          cases hbp : badPos (cliqueGraph n S) (evalWiresAux C0 (cliqueGraph n S) []) approx0
          · simp only [hbp, Bool.false_or, Bool.not_false, Bool.true_and] at hok ⊢
            exact hok
          · simp [hbp]
        exact Nat.le_trans h1 (count_filter_or_le _ _ _)
      have hlen_add : (C0 ++ [g]).length = C0.length + 1 := by simp
      rw [hlen_add, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans htri_fn (Nat.add_le_add happ_fn hFfn)
    · -- Combine negative error bound for `C0 ++ [g]`!
      have htri_fp :
          ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires (C0 ++ [g]) (colorGraph n f)) (approx0 ++ [F]))).length ≤
          ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0)).length +
          ((allColorings c n).filter (fun f =>
            !(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
            !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) g) &&
            evalFamily F (colorGraph n f))).length := by
        have h1 :
            ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires (C0 ++ [g]) (colorGraph n f)) (approx0 ++ [F]))).length ≤
            ((allColorings c n).filter (fun f =>
              badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0 ||
              (!(badNeg (colorGraph n f) (evalWires C0 (colorGraph n f)) approx0) &&
               !(evalMonGate (evalWires C0 (colorGraph n f)) (colorGraph n f) g) &&
               evalFamily F (colorGraph n f)))).length := by
          apply count_filter_mono
          intro f _ hok
          unfold evalWires at hok ⊢
          rw [evalWiresAux_append_singleton] at hok
          rw [badNeg_append_iff _ _ _ (by rw [happ_len]; exact (evalWires_length C0 _).symm)] at hok
          cases hbn : badNeg (colorGraph n f) (evalWiresAux C0 (colorGraph n f) []) approx0
          · simp only [hbn, Bool.false_or, Bool.not_false, Bool.true_and] at hok ⊢
            exact hok
          · simp [hbn]
        exact Nat.le_trans h1 (count_filter_or_le _ _ _)
      have hmul_tri := Nat.mul_le_mul_right ((c ^ ℓ) ^ p) htri_fp
      rw [Nat.add_mul] at hmul_tri
      have hlen_add : (C0 ++ [g]).length = C0.length + 1 := by simp
      rw [hlen_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hmul_tri (Nat.add_le_add happ_fp hFfp)

/-! ==========================================================================
    SECTION 5: RAZBOROV / ALON–BOPPANA MASTER THEOREM & UNCONDITIONAL
               EXPONENTIAL MONOTONE CIRCUIT LOWER BOUND FOR `CLIQUE_{n, k}`
    ========================================================================== -/

/-- A monotone circuit `C` solves `CLIQUE_{n, k}` on all positive `k`-cliques and all
    negative `(k - 1)`-colorings. -/
def ComputesClique (n k : Nat) (C : MonCirc) : Prop :=
  (∀ S ∈ kSubsets n k, evalMonCirc C (cliqueGraph n S) = true) ∧
  (∀ f ∈ allColorings (k - 1) n, evalMonCirc C (colorGraph n f) = false)

theorem getLastD_eq_getD_last {α : Type} (L : List α) (d : α) (hne : L ≠ []) :
    L.getLastD d = L.getD (L.length - 1) d := by
  rcases list_split_last L with rfl | ⟨pref, x, rfl⟩
  · exact absurd rfl hne
  · have h1 : ∀ P : List α, (P ++ [x]).getLastD d = x := by
      intro P; induction P with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b bs => exact ih
    have h2 : (pref ++ [x]).length - 1 = pref.length := by simp
    rw [h1 pref, h2, list_getD_append_last]

/-- **Theorem 1 (Razborov–Alon–Boppana Master Dichotomy Bound):**
    For EVERY monotone circuit `C` computing `CLIQUE_{n, k}` (`k = c + 1 ≤ n`, `2 ≤ ℓ ≤ c`, `p ≥ 2`,
    `M_lim := fact ℓ * (p - 1) ^ ℓ`), EITHER the empty-approximator positive bound OR the
    non-empty-approximator negative bound forces `C.length` to be large:
    - Case 1: `n ^ (ℓ + 1) ≤ C.length * M_lim ^ 2 * k ^ (ℓ + 1)`, OR
    - Case 2: `(c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1) ≤ C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`! -/
theorem razborov_monotone_clique_master_bound (n k ℓ p : Nat)
    (hkn : k ≤ n) (hℓ2 : ℓ ≥ 2) (hℓk : ℓ + 1 ≤ k) (hp : p ≥ 2)
    (C : MonCirc) (hComp : ComputesClique n k C) :
    let c := k - 1
    let M_lim := fact ℓ * (p - 1) ^ ℓ
    n ^ (ℓ + 1) ≤ C.length * M_lim ^ 2 * k ^ (ℓ + 1) ∨
    (c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1) ≤ C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := by
  intro c M_lim
  have hc_pos : c ≥ 1 := by dsimp only [c]; omega
  have hℓc : ℓ ≤ c := by dsimp only [c]; omega
  -- First, `C` cannot be empty because `kSubsets n k` is non-empty and `evalMonCirc [] G = false`!
  have hCne : C ≠ [] := by
    intro hCnil; subst hCnil
    have hpos : (kSubsets n k).length > 0 := by rw [kSubsets_length]; exact choose_pos n k hkn
    cases hks : kSubsets n k with
    | nil => rw [hks] at hpos; simp at hpos
    | cons S _ =>
      have hS : S ∈ kSubsets n k := by rw [hks]; exact List.mem_cons_self
      have ht := hComp.1 S hS
      simp [evalMonCirc, evalWires, evalWiresAux] at ht
  rcases approxCircuit_error_bounds n k c ℓ p hkn hℓ2 hℓc hc_pos hp C.length C rfl
    with ⟨approx, happ_len, happ_val, happ_fn, happ_fp⟩
  have happ_ne : approx ≠ [] := by intro h; rw [h] at happ_len; simp at happ_len; exact hCne (List.eq_nil_of_length_eq_zero happ_len.symm)
  let Fout := approx.getLastD []
  have hFout_eq : Fout = approx.getD (C.length - 1) [] := by
    dsimp only [Fout]; rw [getLastD_eq_getD_last approx [] happ_ne, happ_len]
  have hFout_mem : Fout ∈ approx := by
    rw [hFout_eq]
    have hmem : ∀ (L : List (List SSet)) (j : Nat), j < L.length → L.getD j [] ∈ L := by
      intro L j; induction L generalizing j with
      | nil => intro hj; simp at hj
      | cons a rest ihL =>
        intro hj; cases j with
        | zero => exact List.mem_cons_self
        | succ j' => exact List.mem_cons_of_mem a (ihL j' (by simp at hj; omega))
    have hCpos : C.length > 0 := by
      cases C with
      | nil => exact absurd rfl hCne
      | cons _ _ => simp
    exact hmem approx (C.length - 1) (by omega)
  have hFout_val : ValidFamily n ℓ Fout := (happ_val Fout hFout_mem).1
  cases hFout_cases : Fout with
  | nil =>
    -- Case 1: `Fout = []`, so EVERY `S ∈ kSubsets n k` is a False Negative!
    left
    have hall_fn : ((kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires C (cliqueGraph n S)) approx)).length = choose n k := by
      have hall : ∀ S ∈ kSubsets n k, badPos (cliqueGraph n S) (evalWires C (cliqueGraph n S)) approx = true := by
        intro S hS
        have hCt : evalMonCirc C (cliqueGraph n S) = true := hComp.1 S hS
        unfold evalMonCirc at hCt
        have hWne : evalWires C (cliqueGraph n S) ≠ [] := by
          intro h; have := evalWires_length C (cliqueGraph n S); rw [h] at this; simp at this
          exact hCne (List.eq_nil_of_length_eq_zero this.symm)
        rw [getLastD_eq_getD_last _ false hWne, evalWires_length] at hCt
        have hCpos : C.length > 0 := by cases C with | nil => exact absurd rfl hCne | cons _ _ => simp
        refine List.any_eq_true.mpr ⟨C.length - 1, List.mem_range.mpr (by rw [evalWires_length]; omega), ?_⟩
        rw [hCt, ← hFout_eq, hFout_cases]; rfl
      have hfilt : (kSubsets n k).filter (fun S => badPos (cliqueGraph n S) (evalWires C (cliqueGraph n S)) approx) = kSubsets n k := by
        have hgen : ∀ (L : List SSet) (q : SSet → Bool), (∀ x ∈ L, q x = true) → L.filter q = L := by
          intro L q; induction L with
          | nil => intro _; rfl
          | cons a rest ihL =>
            intro h; simp only [List.filter_cons, h a List.mem_cons_self, ↓reduceIte]
            congr 1; exact ihL (fun y hy => h y (List.mem_cons_of_mem a hy))
        exact hgen _ _ hall
      rw [hfilt, kSubsets_length]
    rw [hall_fn] at happ_fn
    have hratio := choose_ratio_pow_le n k hkn (ℓ + 1) hℓk
    have hmul : n ^ (ℓ + 1) * choose n k ≤ (C.length * M_lim ^ 2 * k ^ (ℓ + 1)) * choose n k := by
      calc n ^ (ℓ + 1) * choose n k
          ≤ n ^ (ℓ + 1) * (C.length * M_lim ^ 2 * choose (n - (ℓ + 1)) (k - (ℓ + 1))) :=
              Nat.mul_le_mul_left _ happ_fn
        _ = C.length * M_lim ^ 2 * (n ^ (ℓ + 1) * choose (n - (ℓ + 1)) (k - (ℓ + 1))) := by ac_rfl
        _ ≤ C.length * M_lim ^ 2 * (k ^ (ℓ + 1) * choose n k) :=
              Nat.mul_le_mul_left _ hratio
        _ = (C.length * M_lim ^ 2 * k ^ (ℓ + 1)) * choose n k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (choose_pos n k hkn)
  | cons U0 rest =>
    -- Case 2: `U0 ∈ Fout` has `U0.length ≤ ℓ` -> at least `((c - ℓ)/c)^ℓ` colorings are False Positives!
    right
    have hU0_mem : U0 ∈ Fout := by rw [hFout_cases]; exact List.mem_cons_self
    have hU0_p := hFout_val.2 U0 hU0_mem
    have hfp_ge :
        ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length * c ^ ℓ ≥
        c ^ n * (c - ℓ) ^ ℓ := by
      have hsub :
          ((allColorings c n).filter (allDiffAvoiding [] U0)).length ≤
          ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length := by
        apply count_filter_mono
        intro f hf hav
        have hdiff : allDiffOn U0 f = true := (Bool.and_eq_true _ _ |>.mp hav).1
        have hU0t : evalTerm U0 (colorGraph n f) = true := by
          rw [evalTerm_colorGraph_eq_allDiffOn n U0 f hU0_p.2.2.2]; exact hdiff
        have hFout_t : evalFamily Fout (colorGraph n f) = true :=
          evalFamily_mem_true Fout (colorGraph n f) U0 hU0_mem hU0t
        have hCf : evalMonCirc C (colorGraph n f) = false := hComp.2 f hf
        unfold evalMonCirc at hCf
        have hWne : evalWires C (colorGraph n f) ≠ [] := by
          intro h; have := evalWires_length C (colorGraph n f); rw [h] at this; simp at this
          exact hCne (List.eq_nil_of_length_eq_zero this.symm)
        rw [getLastD_eq_getD_last _ false hWne, evalWires_length] at hCf
        have hCpos : C.length > 0 := by cases C with | nil => exact absurd rfl hCne | cons _ _ => simp
        refine List.any_eq_true.mpr ⟨C.length - 1, List.mem_range.mpr (by rw [evalWires_length]; omega), ?_⟩
        rw [hCf, ← hFout_eq, hFout_t]; rfl
      have hlb := ext_count_allDiffAvoiding_ge_ell c n ℓ hℓc U0 [] (fun _ => none)
        (isSorted_nodup hU0_p.1) (fun x hx => ⟨hU0_p.2.2.2 x hx, rfl⟩) (by simp [hU0_p.2.1])
      rw [← allColorings, allColorings_length] at hlb
      exact Nat.le_trans hlb (Nat.mul_le_mul_right _ hsub)
    -- Multiply `hfp_ge` by `(c ^ ℓ) ^ (p - 1)` and chain with `happ_fp`, then cancel `c ^ n > 0`!
    have hpow_split : c ^ ℓ * (c ^ ℓ) ^ (p - 1) = (c ^ ℓ) ^ p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc c ^ ℓ * (c ^ ℓ) ^ (p - 1) = (c ^ ℓ) ^ (p - 1) * c ^ ℓ := Nat.mul_comm _ _
        _ = (c ^ ℓ) ^ ((p - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = (c ^ ℓ) ^ p := by rw [← hp1]
    have hmul :
        c ^ n * ((c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1)) ≤
        c ^ n * (C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p) := by
      calc c ^ n * ((c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1))
          = (c ^ n * (c - ℓ) ^ ℓ) * (c ^ ℓ) ^ (p - 1) := by ac_rfl
        _ ≤ (((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length * c ^ ℓ) *
            (c ^ ℓ) ^ (p - 1) := Nat.mul_le_mul_right _ hfp_ge
        _ = ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length *
            (c ^ ℓ * (c ^ ℓ) ^ (p - 1)) := by ac_rfl
        _ = ((allColorings c n).filter (fun f => badNeg (colorGraph n f) (evalWires C (colorGraph n f)) approx)).length *
            (c ^ ℓ) ^ p := by rw [hpow_split]
        _ ≤ C.length * M_lim ^ 2 * c ^ n * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p := happ_fp
        _ = c ^ n * (C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p) := by ac_rfl
    have hcn_pos : c ^ n > 0 := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_left hmul hcn_pos

/-- Pure-`Nat` Bernoulli lower bound: for `b ≤ a`, `a ^ m ≤ (a - b) ^ m + m * b * a ^ (m - 1)`. -/
theorem pow_sub_bernoulli (a b : Nat) (hba : b ≤ a) :
    ∀ m : Nat, a ^ m ≤ (a - b) ^ m + m * b * a ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m' ih =>
    cases m' with
    | zero => simp; omega
    | succ m'' =>
      have h1 : a ^ (m'' + 2) = a * a ^ (m'' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : a * a ^ (m'' + 1) ≤ a * ((a - b) ^ (m'' + 1) + (m'' + 1) * b * a ^ m'') :=
        Nat.mul_le_mul_left a ih
      have ha_split : a = (a - b) + b := by omega
      have h3 : a * (a - b) ^ (m'' + 1) = (a - b) ^ (m'' + 2) + b * (a - b) ^ (m'' + 1) := by
        calc a * (a - b) ^ (m'' + 1)
            = ((a - b) + b) * (a - b) ^ (m'' + 1) := by rw [← ha_split]
          _ = (a - b) * (a - b) ^ (m'' + 1) + b * (a - b) ^ (m'' + 1) := Nat.add_mul _ _ _
          _ = (a - b) ^ (m'' + 2) + b * (a - b) ^ (m'' + 1) := by
              rw [Nat.pow_succ (a - b) (m'' + 1), Nat.mul_comm ((a - b) ^ (m'' + 1)) (a - b)]
      have h4 : b * (a - b) ^ (m'' + 1) ≤ b * a ^ (m'' + 1) :=
        Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) _)
      have h5 : a * ((m'' + 1) * b * a ^ m'') = (m'' + 1) * b * a ^ (m'' + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have h6 : b * a ^ (m'' + 1) + (m'' + 1) * b * a ^ (m'' + 1) = (m'' + 2) * b * a ^ (m'' + 1) := by
        rw [← Nat.add_mul, Nat.succ_mul (m'' + 1) b]; ac_rfl
      simp only [Nat.add_sub_cancel]
      change a ^ (m'' + 2) ≤ (a - b) ^ (m'' + 2) + (m'' + 2) * b * a ^ (m'' + 1)
      rw [h1]
      rw [Nat.mul_add, h3, h5] at h2
      omega

theorem nat_le_two_pow : ∀ m : Nat, m ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Nat.pow_succ]
    have hpos : 2 ^ m' ≥ 1 := Nat.pow_pos (by omega)
    omega

/-- **Theorem 2 (Unconditional Exponential Monotone Circuit Lower Bound for `CLIQUE_{n, k}`):**
    For EVERY integer `ℓ ≥ 2`, with explicit polynomial parameters
      - `k := 2 * ℓ ^ 2 + 1`
      - `p := 8 * ℓ ^ 2 + 8 * ℓ`
      - `n := 2 * k * ℓ ^ 2 * p ^ 2`  (note `n = O(ℓ ^ 8)`, so `ℓ = Ω(n ^ (1 / 8))`),
    EVERY monotone DAG circuit `C` computing `CLIQUE_{n, k}` has size:
      **`C.length ≥ 2 ^ ℓ`  (`= 2 ^ Ω(n ^ (1 / 8))`)**! -/
theorem razborov_monotone_clique_exp_lower_bound (ℓ : Nat) (hℓ : ℓ ≥ 2) :
    let k := 2 * ℓ ^ 2 + 1
    let p := 8 * ℓ ^ 2 + 8 * ℓ
    let n := 2 * k * ℓ ^ 2 * p ^ 2
    ∀ C : MonCirc, ComputesClique n k C → C.length ≥ 2 ^ ℓ := by
  intro k p n C hComp
  let c := k - 1
  let M_lim := fact ℓ * (p - 1) ^ ℓ
  have hc_eq : c = 2 * ℓ ^ 2 := by dsimp only [c, k]; omega
  have hℓ2_ge4 : ℓ ^ 2 ≥ 4 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hℓ hℓ
  have hp_ge48 : p ≥ 48 := by dsimp only [p]; omega
  have hkn : k ≤ n := by
    have hpos : 2 * ℓ ^ 2 * p ^ 2 ≥ 1 := by
      have hp2 : p ^ 2 ≥ 1 := Nat.pow_pos (by omega)
      have h1 : 2 * ℓ ^ 2 ≥ 1 := by omega
      exact Nat.mul_pos h1 hp2
    have hmul : k * 1 ≤ k * (2 * ℓ ^ 2 * p ^ 2) := Nat.mul_le_mul_left k hpos
    have heq : n = k * (2 * ℓ ^ 2 * p ^ 2) := by dsimp only [n]; ac_rfl
    rw [heq]; omega
  have hℓk : ℓ + 1 ≤ k := by
    have h1 : ℓ ≤ ℓ ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right ℓ (by omega)
    dsimp only [k]; omega
  have hM_pos : M_lim > 0 := Nat.mul_pos (fact_pos ℓ) (Nat.pow_pos (by omega))
  have hM2_pos : M_lim ^ 2 > 0 := Nat.pow_pos hM_pos
  have hM_le : M_lim ≤ (ℓ * p) ^ ℓ := by
    have h1 : fact ℓ ≤ ℓ ^ ℓ := fact_le_pow ℓ
    have h2 : (p - 1) ^ ℓ ≤ p ^ ℓ := Nat.pow_le_pow_left (by omega) ℓ
    have h3 : fact ℓ * (p - 1) ^ ℓ ≤ ℓ ^ ℓ * p ^ ℓ := Nat.mul_le_mul h1 h2
    rw [← Nat.mul_pow] at h3
    exact h3
  have hmaster := razborov_monotone_clique_master_bound n k ℓ p hkn hℓ hℓk (by omega) C hComp
  rcases hmaster with hCase1 | hCase2
  · -- **Case 1:** `n ^ (ℓ + 1) ≤ C.length * M_lim ^ 2 * k ^ (ℓ + 1)`
    -- Show `2 ^ ℓ * M_lim ^ 2 * k ^ (ℓ + 1) ≤ n ^ (ℓ + 1)`!
    have hM2_le : M_lim ^ 2 ≤ (ℓ ^ 2 * p ^ 2) ^ (ℓ + 1) := by
      have h1 : M_lim ^ 2 ≤ ((ℓ * p) ^ ℓ) ^ 2 := Nat.pow_le_pow_left hM_le 2
      have h2 : ((ℓ * p) ^ ℓ) ^ 2 = (ℓ ^ 2 * p ^ 2) ^ ℓ := by
        rw [← Nat.pow_mul, Nat.mul_comm ℓ 2, Nat.pow_mul, Nat.mul_pow]
      have hbase_pos : ℓ ^ 2 * p ^ 2 ≥ 1 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have h3 : (ℓ ^ 2 * p ^ 2) ^ ℓ ≤ (ℓ ^ 2 * p ^ 2) ^ (ℓ + 1) := Nat.pow_le_pow_right hbase_pos (by omega)
      exact Nat.le_trans h1 (by rw [h2]; exact h3)
    have h2_le : 2 ^ ℓ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn_pow : n ^ (ℓ + 1) = 2 ^ (ℓ + 1) * (ℓ ^ 2 * p ^ 2) ^ (ℓ + 1) * k ^ (ℓ + 1) := by
      have heq : n = 2 * (ℓ ^ 2 * p ^ 2) * k := by dsimp only [n]; ac_rfl
      rw [heq, Nat.mul_pow, Nat.mul_pow]
    have hchain : 2 ^ ℓ * (M_lim ^ 2 * k ^ (ℓ + 1)) ≤ C.length * (M_lim ^ 2 * k ^ (ℓ + 1)) := by
      calc 2 ^ ℓ * (M_lim ^ 2 * k ^ (ℓ + 1))
          = (2 ^ ℓ * M_lim ^ 2) * k ^ (ℓ + 1) := by ac_rfl
        _ ≤ (2 ^ (ℓ + 1) * (ℓ ^ 2 * p ^ 2) ^ (ℓ + 1)) * k ^ (ℓ + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h2_le hM2_le)
        _ = n ^ (ℓ + 1) := hn_pow.symm
        _ ≤ C.length * M_lim ^ 2 * k ^ (ℓ + 1) := hCase1
        _ = C.length * (M_lim ^ 2 * k ^ (ℓ + 1)) := by ac_rfl
    have hpos : M_lim ^ 2 * k ^ (ℓ + 1) > 0 := Nat.mul_pos hM2_pos (Nat.pow_pos (by dsimp only [k]; omega))
    exact Nat.le_of_mul_le_mul_right hchain hpos
  · -- **Case 2:** `(c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1) ≤ C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p`
    -- Step 2a: Prove `c ^ ℓ ≤ 2 * (c - ℓ) ^ ℓ` via pure-`Nat` Bernoulli!
    have hℓ_le_c : ℓ ≤ c := by
      have : ℓ ≤ ℓ ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right ℓ (by omega)
      omega
    have hbern := pow_sub_bernoulli c ℓ hℓ_le_c ℓ
    have h2_bern : 2 * (ℓ * ℓ * c ^ (ℓ - 1)) = c ^ ℓ := by
      have h1 : 2 * (ℓ * ℓ) = c := by rw [hc_eq, Nat.pow_two]
      have h2 : c * c ^ (ℓ - 1) = c ^ ℓ := by
        have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
        calc c * c ^ (ℓ - 1) = c ^ (ℓ - 1) * c := Nat.mul_comm _ _
          _ = c ^ ((ℓ - 1) + 1) := (Nat.pow_succ _ _).symm
          _ = c ^ ℓ := by rw [← hℓ1]
      calc 2 * (ℓ * ℓ * c ^ (ℓ - 1)) = (2 * (ℓ * ℓ)) * c ^ (ℓ - 1) := by ac_rfl
        _ = c * c ^ (ℓ - 1) := by rw [h1]
        _ = c ^ ℓ := h2
    have hhalf_lb : c ^ ℓ ≤ 2 * (c - ℓ) ^ ℓ := by
      have h2 := Nat.mul_le_mul_left 2 hbern
      rw [Nat.mul_add, h2_bern] at h2
      omega
    have hhalf_ub : 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ≤ c ^ ℓ := by
      have hle : (c - ℓ) ^ ℓ ≤ c ^ ℓ := Nat.pow_le_pow_left (by omega) ℓ
      omega
    -- Step 2b: Deduce `2 ^ (p - 1) ≤ C.length * M_lim ^ 2`!
    have hpow2_ub : 2 ^ p * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p ≤ (c ^ ℓ) ^ p := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hhalf_ub p
    have hpow_c_split : c ^ ℓ * (c ^ ℓ) ^ (p - 1) = (c ^ ℓ) ^ p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc c ^ ℓ * (c ^ ℓ) ^ (p - 1) = (c ^ ℓ) ^ (p - 1) * c ^ ℓ := Nat.mul_comm _ _
        _ = (c ^ ℓ) ^ ((p - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = (c ^ ℓ) ^ p := by rw [← hp1]
    have hpow_2_split : 2 * 2 ^ (p - 1) = 2 ^ p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc 2 * 2 ^ (p - 1) = 2 ^ (p - 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ ((p - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = 2 ^ p := by rw [← hp1]
    have h2p_mul : 2 ^ (p - 1) * (2 * (c ^ ℓ) ^ p) ≤ (C.length * M_lim ^ 2) * (2 * (c ^ ℓ) ^ p) := by
      calc 2 ^ (p - 1) * (2 * (c ^ ℓ) ^ p)
          = (2 * 2 ^ (p - 1)) * (c ^ ℓ * (c ^ ℓ) ^ (p - 1)) := by rw [hpow_c_split]; ac_rfl
        _ = 2 ^ p * (c ^ ℓ * (c ^ ℓ) ^ (p - 1)) := by rw [hpow_2_split]
        _ ≤ 2 ^ p * ((2 * (c - ℓ) ^ ℓ) * (c ^ ℓ) ^ (p - 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hhalf_lb)
        _ = (2 * 2 ^ p) * ((c - ℓ) ^ ℓ * (c ^ ℓ) ^ (p - 1)) := by ac_rfl
        _ ≤ (2 * 2 ^ p) * (C.length * M_lim ^ 2 * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p) :=
              Nat.mul_le_mul_left _ hCase2
        _ = (C.length * M_lim ^ 2) * (2 * (2 ^ p * (c ^ ℓ - (c - ℓ) ^ ℓ) ^ p)) := by ac_rfl
        _ ≤ (C.length * M_lim ^ 2) * (2 * (c ^ ℓ) ^ p) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hpow2_ub)
    have hdenom_pos : 2 * (c ^ ℓ) ^ p > 0 := Nat.mul_pos (by omega) (Nat.pow_pos (Nat.pow_pos (by omega)))
    have h2p_le : 2 ^ (p - 1) ≤ C.length * M_lim ^ 2 := Nat.le_of_mul_le_mul_right h2p_mul hdenom_pos
    -- Step 2c: Show `2 ^ ℓ * M_lim ^ 2 ≤ 2 ^ (p - 1)`!
    -- `p = 8*ℓ^2 + 8*ℓ ≤ 16*ℓ^2`, `ℓ * p ≤ 16 * ℓ^3 ≤ 2^4 * (2^ℓ)^3 = 2^(3*ℓ + 4)`,
    -- so `M_lim^2 ≤ (ℓ*p)^(2*ℓ) ≤ 2^((3*ℓ + 4) * 2*ℓ) = 2^(6*ℓ^2 + 8*ℓ)`,
    -- and `ℓ + (6*ℓ^2 + 8*ℓ) ≤ 8*ℓ^2 + 8*ℓ - 1 = p - 1` for all `ℓ ≥ 2`!
    have hp_le_16 : p ≤ 16 * ℓ ^ 2 := by
      have : ℓ ≤ ℓ ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right ℓ (by omega)
      dsimp only [p]; omega
    have hℓp_le : ℓ * p ≤ 2 ^ (3 * ℓ + 4) := by
      have h1 : ℓ * p ≤ 16 * ℓ ^ 3 := by
        have hm := Nat.mul_le_mul_left ℓ hp_le_16
        have hpow3 : ℓ * (16 * ℓ ^ 2) = 16 * ℓ ^ 3 := by rw [Nat.pow_succ ℓ 2]; ac_rfl
        rw [hpow3] at hm; exact hm
      have h2 : ℓ ^ 3 ≤ (2 ^ ℓ) ^ 3 := Nat.pow_le_pow_left (nat_le_two_pow ℓ) 3
      have h3 : 16 * ℓ ^ 3 ≤ 2 ^ 4 * (2 ^ ℓ) ^ 3 := Nat.mul_le_mul (by decide) h2
      have h4 : 2 ^ 4 * (2 ^ ℓ) ^ 3 = 2 ^ (3 * ℓ + 4) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      exact Nat.le_trans h1 (by rw [← h4]; exact h3)
    have hM2_pow : M_lim ^ 2 ≤ 2 ^ (6 * ℓ ^ 2 + 8 * ℓ) := by
      have h1 : M_lim ^ 2 ≤ ((ℓ * p) ^ ℓ) ^ 2 := Nat.pow_le_pow_left hM_le 2
      have h2 : ((ℓ * p) ^ ℓ) ^ 2 = (ℓ * p) ^ (2 * ℓ) := by rw [← Nat.pow_mul, Nat.mul_comm ℓ 2]
      have h3 : (ℓ * p) ^ (2 * ℓ) ≤ (2 ^ (3 * ℓ + 4)) ^ (2 * ℓ) := Nat.pow_le_pow_left hℓp_le (2 * ℓ)
      have h4 : (2 ^ (3 * ℓ + 4)) ^ (2 * ℓ) = 2 ^ (6 * ℓ ^ 2 + 8 * ℓ) := by
        rw [← Nat.pow_mul]; congr 1
        rw [Nat.add_mul, Nat.pow_two]
        have h6 : 3 * ℓ * (2 * ℓ) = 6 * (ℓ * ℓ) := by ac_rfl
        have h8 : 4 * (2 * ℓ) = 8 * ℓ := by ac_rfl
        omega
      exact Nat.le_trans h1 (by rw [h2]; exact Nat.le_trans h3 (by rw [h4]; exact Nat.le_refl _))
    have hexp_le : ℓ + (6 * ℓ ^ 2 + 8 * ℓ) ≤ p - 1 := by
      have : ℓ + 1 ≤ 2 * ℓ ^ 2 := by
        have h1 : ℓ ≤ ℓ ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right ℓ (by omega)
        omega
      dsimp only [p]; omega
    have hfinal : 2 ^ ℓ * M_lim ^ 2 ≤ C.length * M_lim ^ 2 := by
      calc 2 ^ ℓ * M_lim ^ 2
          ≤ 2 ^ ℓ * 2 ^ (6 * ℓ ^ 2 + 8 * ℓ) := Nat.mul_le_mul_left _ hM2_pow
        _ = 2 ^ (ℓ + (6 * ℓ ^ 2 + 8 * ℓ)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.length * M_lim ^ 2 := h2p_le
    exact Nat.le_of_mul_le_mul_right hfinal hM2_pos

end RazborovMonotoneCliqueLowerBound

