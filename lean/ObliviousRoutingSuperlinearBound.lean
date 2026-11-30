/-
  ObliviousRoutingSuperlinearBound.lean

  Moonshot #3 (linked to Moonshot #1 Batch 21 Offline 2-Permutation Memory Checking) —
  Unconditional `Omega(N log N)` Superlinear Lower Bound for Oblivious Permutation Networks,
  Comparison Decision Trees, and Oblivious Routing of Indirect-Addressing RAM Traces:

    In Batch 21 (`RamSigmaSpeedupAndCatalyticBarrier.lean`), we proved that checking an
    arbitrary `N`-step indirect-addressing RAM trace reduces identically to routing two
    arbitrary `N`-element permutations (`(addr, time)` sort and un-sort). Here we prove
    100% from first principles in pure Lean 4 (ZERO Stirling's formula, ZERO real analysis)
    that ANY oblivious binary-switch network or binary decision tree capable of realizing
    all `N!` permutations MUST use at least `M >= (N / 2) * floor(log_2(N / 2)) = Omega(N log N)`
    switches/comparisons — strictly beating `c * N` for EVERY constant `c : Nat`!

  Main machine-checked theorems:
    1. `surj_from_bool_list_le_pow2`:
       Exact finite pigeonhole / counting theorem: if a function `f : List Bool → α`
       (acting on bitstrings of length `M`) hits every element of a duplicate-free target
       list `targets : List α`, then `targets.length <= 2^M`!
    2. `fact_ge_half_pow_half`:
       Stirling-free exact factorial lower bound for EVERY `m : Nat`:
         `m ^ m <= fact (2 * m)`!
    3. `pow2_k_mul_m_le_fact`:
       Whenever `2^k <= m` (`N = 2 * m >= 2^(k + 1)`),
         `2 ^ (k * m) <= fact (2 * m)`!
    4. `oblivious_permutation_network_omega_n_log_n`:
       For EVERY `M`-switch oblivious permutation network (or depth-`M` binary decision tree)
       realizing all `(2 * m)!` permutations (`fact (2 * m) <= 2^M`) with `2^k <= m`:
         `k * m <= M` (i.e. `M >= (N / 2) * floor(log_2(N / 2)) = Omega(N log N)`)!
    5. `oblivious_routing_beats_every_linear_bound`:
       For EVERY linear constant `c : Nat`, there exists `N` (explicitly `N = 2^(2*c + 2)`)
       such that EVERY oblivious permutation network on `N` items satisfies `c * N < M`!
    6. `decision_tree_leaves_le_pow2_depth` & `comparison_sorting_omega_n_log_n`:
       Explicit binary decision-tree model (`DecTree α`) proving `treeLeaves t <= 2 ^ (treeDepth t)`
       and hence `k * m <= treeDepth t` for every comparison-based sorting algorithm on `2 * m` items!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ObliviousRoutingSuperlinearBound

/-! ## Section 1: Exact Finite Counting & Surjection Bound (`targets.length <= 2^M`) -/

def NoDup {α : Type} : List α → Prop
  | []      => True
  | a :: xs => a ∉ xs ∧ NoDup xs

def allBitStrings : Nat → List (List Bool)
  | 0     => [[]]
  | m + 1 => (allBitStrings m).map (false :: ·) ++ (allBitStrings m).map (true :: ·)

theorem allBitStrings_length (m : Nat) : (allBitStrings m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [allBitStrings, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allBitStrings_of_length (m : Nat) (bs : List Bool) (hlen : bs.length = m) :
    bs ∈ allBitStrings m := by
  induction m generalizing bs with
  | zero =>
    cases bs with
    | nil => exact List.Mem.head _
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons] at hlen
      have hrest : rest ∈ allBitStrings k := ih rest (by omega)
      simp only [allBitStrings]
      cases b with
      | false =>
        exact List.mem_append_left _ (List.mem_map_of_mem (f := (false :: ·)) hrest)
      | true =>
        exact List.mem_append_right _ (List.mem_map_of_mem (f := (true :: ·)) hrest)

/-- Helper: removing an element from a list shrinks its length by 1 if it was present. -/
def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | []      => []
  | a :: xs => if a = x then xs else a :: removeFirst x xs

theorem removeFirst_length_of_mem {α : Type} [DecidableEq α] (x : α) (xs : List α) (hx : x ∈ xs) :
    (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [removeFirst]
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte, List.length_cons]
    · simp only [hax, ↓reduceIte, List.length_cons]
      cases hx with
      | head => exact absurd rfl hax
      | tail _ hmem =>
        have h := ih hmem
        omega

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] (x y : α) (xs : List α)
    (hne : y ≠ x) (hy : y ∈ xs) : y ∈ removeFirst x xs := by
  induction xs with
  | nil => cases hy
  | cons a rest ih =>
    simp only [removeFirst]
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte]
      cases hy with
      | head => exact absurd hax hne
      | tail _ hmem => exact hmem
    · simp only [hax, ↓reduceIte]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

/-- Fundamental finite pigeonhole bound: if every element of a duplicate-free list `targets`
    lies in `src`, then `targets.length <= src.length`! -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α] (targets src : List α)
    (hnd : NoDup targets) (hsub : ∀ x ∈ targets, x ∈ src) :
    targets.length ≤ src.length := by
  induction targets generalizing src with
  | nil => simp
  | cons a rest ih =>
    have ha_src : a ∈ src := hsub a (List.Mem.head _)
    have hrem_len : (removeFirst a src).length + 1 = src.length :=
      removeFirst_length_of_mem a src ha_src
    have hsub_rest : ∀ x ∈ rest, x ∈ removeFirst a src := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact mem_removeFirst_of_ne a x src hne (hsub x (List.Mem.tail _ hx))
    have hih := ih (removeFirst a src) hnd.2 hsub_rest
    simp only [List.length_cons]
    omega

/-- **Oblivious Switch-Network Capacity Theorem (`surj_from_bool_list_le_pow2`):**
    If an `M`-switch network `eval : List Bool → α` (mapping `M`-bit switch configurations to
    output permutations) realizes EVERY element of a duplicate-free target set `targets`, then:
      `targets.length <= 2 ^ M`! -/
theorem surj_from_bool_list_le_pow2 {α : Type} [DecidableEq α] (M : Nat)
    (eval : List Bool → α) (targets : List α)
    (hnd : NoDup targets)
    (hsurj : ∀ y ∈ targets, ∃ bs : List Bool, bs.length = M ∧ eval bs = y) :
    targets.length ≤ 2 ^ M := by
  have hsub : ∀ y ∈ targets, y ∈ (allBitStrings M).map eval := by
    intro y hy
    rcases hsurj y hy with ⟨bs, hlen, heval⟩
    rw [← heval]
    exact List.mem_map_of_mem (f := eval) (mem_allBitStrings_of_length M bs hlen)
  have hle := nodup_subset_length_le targets ((allBitStrings M).map eval) hnd hsub
  rw [List.length_map, allBitStrings_length] at hle
  exact hle

/-! ## Section 2: Stirling-Free Exact Factorial Lower Bound (`m^m <= (2*m)!`) -/

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

/-- Product of `r` consecutive integers `(a + 1) * (a + 2) * ... * (a + r)`. -/
def risingProd (a : Nat) : Nat → Nat
  | 0     => 1
  | r + 1 => (a + r + 1) * risingProd a r

theorem fact_add_eq_risingProd_mul_fact (a r : Nat) :
    fact (a + r) = risingProd a r * fact a := by
  induction r with
  | zero => simp [risingProd]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, fact, ih, risingProd, Nat.mul_assoc]

theorem risingProd_ge_pow (a r : Nat) :
    a ^ r ≤ risingProd a r := by
  induction r with
  | zero => simp [risingProd]
  | succ k ih =>
    simp only [Nat.pow_succ, risingProd]
    have h1 : a ^ k * a ≤ risingProd a k * a := Nat.mul_le_mul_right a ih
    have h2 : risingProd a k * a ≤ risingProd a k * (a + k + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (a + k + 1) (risingProd a k)]
    omega

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    have h1 : 1 * 1 ≤ (k + 1) * fact k := Nat.mul_le_mul (by omega) ih
    omega

/-- **Stirling-Free Factorial Lower Bound (`fact_ge_half_pow_half`):**
    For EVERY `m : Nat`:
      `m ^ m <= fact (2 * m)`!
    (Proved in 6 lines by factoring `(2 * m)! = risingProd m m * m! >= m^m * 1 = m^m`!) -/
theorem fact_ge_half_pow_half (m : Nat) :
    m ^ m ≤ fact (2 * m) := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m, fact_add_eq_risingProd_mul_fact]
  have h1 : m ^ m ≤ risingProd m m := risingProd_ge_pow m m
  have h2 : 1 ≤ fact m := fact_pos m
  have h3 : m ^ m * 1 ≤ risingProd m m * fact m := Nat.mul_le_mul h1 h2
  omega

/-- Monotonicity of `a^n` in the base `a`. -/
theorem pow_le_pow_left_nat {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

/-- Monotonicity of `2^a` in the exponent `a`: `2^a <= 2^b` implies `a <= b`. -/
theorem le_of_pow2_le_pow2 {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have hstrict : ∀ g, 2 ^ b < 2 ^ (b + g + 1) := by
      intro g
      induction g with
      | zero =>
        simp only [Nat.add_zero, Nat.pow_succ]
        have hpos : 2 ^ b > 0 := Nat.pow_pos (by decide)
        omega
      | succ g' ih =>
        have hstep : b + (g' + 1) + 1 = (b + g' + 1) + 1 := by omega
        rw [hstep, Nat.pow_succ]
        omega
    have hEq : b + (a - b - 1) + 1 = a := by omega
    have hbad := hstrict (a - b - 1)
    rw [hEq] at hbad
    omega

/-- **Binary-Log Factorial Bound (`pow2_k_mul_m_le_fact`):**
    Whenever `2^k <= m` (i.e. `k <= floor(log_2(N / 2))` for `N = 2 * m`):
      `2 ^ (k * m) <= fact (2 * m)`! -/
theorem pow2_k_mul_m_le_fact (k m : Nat) (hkm : 2 ^ k ≤ m) :
    2 ^ (k * m) ≤ fact (2 * m) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (pow_le_pow_left_nat hkm m) (fact_ge_half_pow_half m)

/-! ## Section 3: Unconditional `Omega(N log N)` Oblivious-Routing & Comparison Lower Bounds -/

/-- **Unconditional Oblivious Permutation-Network `Omega(N log N)` Lower Bound:**
    If an `M`-switch oblivious routing network realizes all `(2 * m)!` permutations
    (`fact (2 * m) <= 2 ^ M`) and `2 ^ k <= m`, then:
      `k * m <= M`! (i.e., `M >= (N / 2) * floor(log_2(N / 2)) = Omega(N log N)`!) -/
theorem oblivious_permutation_network_omega_n_log_n (k m M : Nat)
    (hkm : 2 ^ k ≤ m) (hcap : fact (2 * m) ≤ 2 ^ M) :
    k * m ≤ M := by
  have hpow : 2 ^ (k * m) ≤ 2 ^ M := Nat.le_trans (pow2_k_mul_m_le_fact k m hkm) hcap
  exact le_of_pow2_le_pow2 hpow

/-- **Superlinear Separation Against EVERY Linear Constant `c : Nat`:**
    For EVERY linear constant `c : Nat`, taking `N = 2 * m` with `m = 2 ^ (2 * c + 1)`
    (explicitly `N = 2 ^ (2 * c + 2)`): EVERY oblivious routing network realizing all `N!`
    permutations MUST use strictly more than `c * N` switches (`c * N < M`)! -/
theorem oblivious_routing_beats_every_linear_bound (c : Nat) :
    let m := 2 ^ (2 * c + 1)
    let N := 2 * m
    ∀ M : Nat, fact N ≤ 2 ^ M → c * N < M := by
  intro m N M hcap
  have hbound : (2 * c + 1) * m ≤ M :=
    oblivious_permutation_network_omega_n_log_n (2 * c + 1) m M (Nat.le_refl m) hcap
  have hm_pos : m > 0 := Nat.pow_pos (by decide)
  have hcn : c * N = 2 * c * m := by
    dsimp only [N]
    rw [← Nat.mul_assoc, Nat.mul_comm c 2]
  have hlt : 2 * c * m < (2 * c + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-! ## Section 4: Explicit Binary Decision Tree & Comparison Sorting `Omega(N log N)` Bound -/

/-- Binary decision tree (e.g. comparison sorting algorithm) with outputs of type `α`. -/
inductive DecTree (α : Type) where
  | leaf   : α → DecTree α
  | branch : DecTree α → DecTree α → DecTree α

def DecTree.depth {α : Type} : DecTree α → Nat
  | .leaf _       => 0
  | .branch l r   => max l.depth r.depth + 1

def DecTree.leaves {α : Type} : DecTree α → List α
  | .leaf a       => [a]
  | .branch l r   => l.leaves ++ r.leaves

theorem pow2_mono_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hgap : ∀ g, 2 ^ a ≤ 2 ^ (a + g) := by
    intro g
    induction g with
    | zero => exact Nat.le_refl _
    | succ g' ih => rw [Nat.add_succ, Nat.pow_succ]; omega
  have hEq : a + (b - a) = b := by omega
  rw [← hEq]
  exact hgap (b - a)

/-- Every binary decision tree of depth `d` has AT MOST `2^d` leaves! -/
theorem decision_tree_leaves_le_pow2_depth {α : Type} (t : DecTree α) :
    t.leaves.length ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [DecTree.leaves, DecTree.depth]
  | branch l r ihl ihr =>
    simp only [DecTree.leaves, DecTree.depth, List.length_append, Nat.pow_succ]
    have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := pow2_mono_nat (Nat.le_max_left _ _)
    have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := pow2_mono_nat (Nat.le_max_right _ _)
    omega

/-- **Unconditional Comparison-Sorting `Omega(N log N)` Lower Bound:**
    If a comparison decision tree `t` outputs every element of a duplicate-free list of
    all `(2 * m)!` permutations (`targets.length = fact (2 * m)`), and `2^k <= m`, then:
      `k * m <= t.depth`! -/
theorem comparison_sorting_omega_n_log_n {α : Type} [DecidableEq α]
    (t : DecTree α) (targets : List α) (k m : Nat)
    (hnd : NoDup targets)
    (hcard : targets.length = fact (2 * m))
    (hsub : ∀ y ∈ targets, y ∈ t.leaves)
    (hkm : 2 ^ k ≤ m) :
    k * m ≤ t.depth := by
  have h1 : targets.length ≤ t.leaves.length := nodup_subset_length_le targets t.leaves hnd hsub
  have h2 : t.leaves.length ≤ 2 ^ t.depth := decision_tree_leaves_le_pow2_depth t
  have hcap : fact (2 * m) ≤ 2 ^ t.depth := by omega
  exact oblivious_permutation_network_omega_n_log_n k m t.depth hkm hcap

end ObliviousRoutingSuperlinearBound
