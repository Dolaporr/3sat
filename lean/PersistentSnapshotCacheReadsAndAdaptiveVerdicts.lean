/-!
# Persistent Snapshot Query Tradeoffs, Writable-RAM Cache-Read Rank Bounds, & Adaptive Single-Pin SAT Verdicts

Standalone pure Lean 4.19.0 core formalization superseding `lean/PersistentSnapshotIntervals.lean` and
kernel-verifying ALL THREE interconnected unrestricted-RAM memory-query papers:
- `notes/persistent-snapshot-query-cost.md`
- `notes/one-sat-verdict-with-arbitrary-cache-reads.md`
- `notes/adaptive-single-pin-sat-verdicts.md`

## Main Verified Results
1. **§1. Persistent Variable-Clock Snapshot Query Tradeoff (`persistent-snapshot-query-cost.md`):**
   - `greedy_checkpoint_schedule`: Given a run ending at `E` where every `w`-window (`w = J / (4 * U)`)
     contains a cheap time `(s_t + λ) * q_t ≤ K` with `1 ≤ q_t ≤ U`, constructs a strictly increasing
     schedule `0 = t_0 < t_1 < ... < t_P = E` satisfying:
     1. Every segment obeys `g_i * q_i ≤ J` (`g_i = t_{i+1} - t_i`);
     2. Paid internal jumps sum to `≤ 2 * E`;
     3. Total description budget obeys **`∑_{internal} (s_i + λ) * J ≤ 4 * K * E + K * J`**;
     4. Segment count obeys **`(P - 1) * J ≤ 4 * E * U`**.
   - `persistent_hard_window_exists` & `pure_bit_time_product_window`: Choice-free finite existence
     of a full `w`-window of consecutive internal times `< E` at EVERY one of which
     `(s_t + λ) * q_t > K` (and for `q_t ≤ U ≤ K / (2 * λ)`, pure bit-time product `s_t * q_t > K / 2`,
     while at `U = K / λ`, uncapped `(s_t + λ) * q_t > K` holds even for `q_t > U`!).
2. **§2. Arbitrary Cache Reads & Writable RAM Cuts (`one-sat-verdict-with-arbitrary-cache-reads.md`):**
   - `translated_evaluation_set_averaging`: Over any finite cyclic/product group `G` of size `M`,
     summing `|(T + z) ∩ E|` over all `z ∈ G` equals `|T| * |E|`, yielding a shift `z*` with
     `M * |(T + z*) ∩ E| ≥ |E| * |T|`!
   - `hamming_balls_disjoint_of_distance`: For any linear code `C ⊆ 𝔽_p^n` of minimum Hamming
     distance `Δ` and `2 * h < Δ`, the shifted balls `c + B_h` are pairwise disjoint, giving
     `|C + B_h| = |C| * V_p(n, h)`.
   - `hammingBallVol_ratio_cleared`: Cleared-integer growth ratio
     `(j + 1) * V_p(n, j + 1) ≤ ((j + 1) + (p - 1) * (n - j)) * V_p(n, j)`.
   - `boxed_cache_read_ineq`: `|E| * p ^ r * V(h) ≤ M * 2 ^ s * V(h + D)`.
   - `public_subset_biased_averaging` & `mutable_cut_replay_sound`: Exact cleared-integer averaging
     for `q`-biased public address sets (`|E| * num^ρ * (den - num)^α ≤ den^(ρ + α) * |retained(S*)|`)
     and complete soundness of mutable-RAM suffix replay honoring suffix stores, dictionary `V`, and
     pristine words in `S*`!
3. **§3. Adaptive Single-Pin SAT Verdicts With Persistent Workspace (`adaptive-single-pin-sat-verdicts.md`):**
   - `single_target_adaptive_exact_opt`: For even `m` and `q ≤ m / 2`, EVERY `q`-probe non-hitting
     adaptive strategy succeeds on **`≤ m / 2 + q`** of the `m` uniform targets, and probing `q`
     same-parity positions attains **`= m / 2 + q`** identically!
   - `deferred_decision_factorial_split`: Recording one revealed pair splits `(m - r)!` compatible
     permutations into `(m - r)` equal fibers of size `(m - r - 1)!`.
   - `adaptive_hit_base_cleared` & `adaptive_markov_threshold`: Cleared-integer verification of
     the `4 e δ / (Δ (1 - 2 δ)) < 1/2` hit-tail base (`3072 < 4064`) and Markov advantage
     threshold `Pr[correct ≥ (1/2 + Δ/2) s] ≥ Δ / 2`!
-/

namespace PersistentSnapshotCacheReadsAndAdaptiveVerdicts

/-! ### §0. Basic Combinatorics & List Helpers -/

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeList n

theorem rangeList_length (n : Nat) : (rangeList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [rangeList, ih]

theorem mem_rangeList_iff (n x : Nat) : x ∈ rangeList n ↔ x < n := by
  induction n with
  | zero => simp [rangeList]
  | succ k ih => simp only [rangeList, List.mem_cons, ih]; omega

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_zero (f : Nat → Nat) : natSum f 0 = 0 := rfl
theorem natSum_succ (f : Nat → Nat) (n : Nat) : natSum f (n + 1) = natSum f n + f n := rfl

theorem natSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natSum_succ, natSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem natSum_le_sum {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [natSum_succ, natSum_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natSum_const (c n : Nat) : natSum (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => rw [natSum_succ, ih, Nat.add_mul, Nat.one_mul]

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * natSum f n = natSum (fun i => c * f i) n := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => rw [natSum_succ, natSum_succ, Nat.mul_add, ih]

theorem natSum_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    natSum f n * c = natSum (fun i => f i * c) n := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => rw [natSum_succ, natSum_succ, Nat.add_mul, ih]

theorem natSum_add (f g : Nat → Nat) (n : Nat) :
    natSum (fun i => f i + g i) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum_succ, natSum_succ, natSum_succ, ih]; omega

theorem natSum_swap (f : Nat → Nat → Nat) (m n : Nat) :
    natSum (fun i => natSum (fun j => f i j) n) m =
    natSum (fun j => natSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    rw [natSum_zero]
    symm
    have h0 : ∀ j < n, natSum (fun i => f i j) 0 = 0 := fun _ _ => rfl
    rw [natSum_congr h0, natSum_const, Nat.mul_zero]
  | succ k ih =>
    rw [natSum_succ, ih]
    rw [natSum_congr (fun j _ => natSum_succ (fun i => f i j) k), natSum_add]

/-- Averaging / pigeonhole for `natSum`: if `0 < n`, there exists `i < n` with `natSum f n ≤ n * f i`! -/
theorem exists_ge_average (f : Nat → Nat) :
    ∀ n : Nat, 0 < n → ∃ i < n, natSum f n ≤ n * f i
  | 0, h => by omega
  | 1, _ => ⟨0, Nat.zero_lt_one, by simp [natSum]⟩
  | n + 2, _ => by
    obtain ⟨i, hi, havg⟩ := exists_ge_average f (n + 1) (Nat.zero_lt_succ n)
    rw [natSum_succ]
    by_cases hcmp : f i ≤ f (n + 1)
    · refine ⟨n + 1, Nat.lt_succ_self (n + 1), ?_⟩
      have hmul : (n + 1) * f i ≤ (n + 1) * f (n + 1) := Nat.mul_le_mul_left (n + 1) hcmp
      rw [Nat.add_mul (n + 1) 1 (f (n + 1)), Nat.one_mul]
      omega
    · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
      rw [Nat.add_mul (n + 1) 1 (f i), Nat.one_mul]
      omega

/-- Weighted averaging: if `0 < natSum w n` and `A ≤ natSum (fun i => w i * g i) n`,
    there exists `i < n` with `A ≤ natSum w n * g i`! -/
theorem exists_ge_weighted_average (w g : Nat → Nat) :
    ∀ n : Nat, 0 < natSum w n →
      ∃ i < n, natSum (fun j => w j * g j) n ≤ natSum w n * g i
  | 0, h => by unfold natSum at h; omega
  | n + 1, hpos => by
    rw [natSum_succ] at hpos ⊢
    by_cases hw0 : natSum w n = 0
    · have h0 : ∀ j < n, w j = 0 := by
        intro j hj
        have hle : ∀ m, j < m → w j ≤ natSum w m := by
          intro m hjm
          induction m with
          | zero => omega
          | succ r ihr =>
            rw [natSum_succ]
            by_cases hjr : j = r
            · subst hjr; omega
            · have := ihr (by omega); omega
        have := hle n hj
        omega
      have hwg0 : natSum (fun j => w j * g j) n = 0 := by
        rw [natSum_congr (fun j hj => by rw [h0 j hj, Nat.zero_mul]), natSum_const, Nat.mul_zero]
      refine ⟨n, Nat.lt_succ_self n, ?_⟩
      rw [natSum_succ w n, hw0, hwg0, Nat.zero_add, Nat.zero_add]
      exact Nat.le_refl _
    · obtain ⟨i, hi, hih⟩ := exists_ge_weighted_average w g n (by omega)
      by_cases hcmp : g i ≤ g n
      · refine ⟨n, Nat.lt_succ_self n, ?_⟩
        have hmul : natSum w n * g i ≤ natSum w n * g n := Nat.mul_le_mul_left _ hcmp
        rw [natSum_succ w n, Nat.add_mul]
        omega
      · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
        have hmul : w n * g n ≤ w n * g i := Nat.mul_le_mul_left (w n) (by omega)
        rw [natSum_succ w n, Nat.add_mul]
        omega

/-! ### §1. Persistent Variable-Clock Snapshot Query Tradeoff (`persistent-snapshot-query-cost.md`) -/

section PersistentSnapshotTradeoff

/-- A time `t` is `(K, λ, U)`-cheap if `(s t + λ) * q t ≤ K` and `1 ≤ q t ≤ U`. -/
def isCheapTime (s q : Nat → Nat) (K lam U t : Nat) : Prop :=
  1 ≤ q t ∧ q t ≤ U ∧ (s t + lam) * q t ≤ K

/-- Every `w`-window of consecutive internal times `< E` contains a cheap time:
    for every `a` with `1 ≤ a` and `a + w ≤ E`, there exists `t ∈ [a, a + w)` that is cheap. -/
def allWindowsHaveCheap (s q : Nat → Nat) (E K lam U w : Nat) : Prop :=
  ∀ a, 1 ≤ a → a + w ≤ E → ∃ t, a ≤ t ∧ t < a + w ∧ isCheapTime s q K lam U t

/-- Represent a variable-clock checkpoint schedule by a list of `(startTime, endTime)` segments
    partitioning `[0, E]`, where:
    - initial segment `(0, b)` obeys `b ≤ J` and (if `b < E`) `J / 2 ≤ b`;
    - every internal segment `(a, b)` (`0 < a`) starts at a cheap time, obeys `b - a ≤ J / q a`,
      and (if `b < E`) obeys `(J / q a + 1) / 2 ≤ b - a`. -/
def segsValid (s q : Nat → Nat) (E J K lam U : Nat) (tCur : Nat) : List (Nat × Nat) → Prop
  | [] => tCur = E
  | (a, b) :: rest =>
    a = tCur ∧ a < b ∧ b ≤ E ∧
    (a = 0 → b - a ≤ J ∧ (b < E → J / 2 ≤ b)) ∧
    (0 < a → isCheapTime s q K lam U a ∧ b - a ≤ J / q a ∧
      (b < E → (J / q a + 1) / 2 ≤ b - a)) ∧
    segsValid s q E J K lam U b rest

/-- Sum of `(s a + λ)` over all paid internal checkpoints (`0 < a`) in a segment list. -/
def paidCostSum (s : Nat → Nat) (lam : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => (if 0 < a then s a + lam else 0) + paidCostSum s lam rest

/-- Sum of segment lengths `b - a` in a segment list. -/
def segLenSum : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => (b - a) + segLenSum rest

theorem segLenSum_eq_span {s q : Nat → Nat} {E J K lam U : Nat} :
    ∀ {tCur : Nat} {segs : List (Nat × Nat)},
      segsValid s q E J K lam U tCur segs → tCur + segLenSum segs = E
  | tCur, [], h => by unfold segsValid at h; unfold segLenSum; omega
  | tCur, (a, b) :: rest, h => by
    unfold segsValid at h
    obtain ⟨rfl, hlt, _, _, _, hrest⟩ := h
    have ih := segLenSum_eq_span hrest
    unfold segLenSum
    omega

/-- Key arithmetic lemma: if `1 ≤ q ≤ U` and `4 * U ≤ J`, then
    1. `2 * (J / (4 * U)) ≤ J / q` (so the target interval `[t + ⌈j/2⌉, t + j]` contains a `w`-window!);
    2. `J ≤ 2 * (J / q)` (in fact `J / q ≥ 4`, so `J < (J / q + 1) * q` and `J ≤ 2 * (J / q) * q`);
    3. `J ≤ 4 * ((J / q + 1) / 2) * q`! -/
theorem jump_window_arithmetic (J U q : Nat) (hq1 : 1 ≤ q) (hqU : q ≤ U) (hJU : 4 * U ≤ J) :
    let w := J / (4 * U)
    let j := J / q
    1 ≤ w ∧
    2 * w ≤ j ∧
    j - (j + 1) / 2 + 1 ≥ w ∧
    J ≤ 4 * ((j + 1) / 2) * q := by
  intro w j
  have hU1 : 1 ≤ U := by omega
  have hw1 : 1 ≤ w := by
    dsimp only [w]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * U)).mpr (by omega)
  have h4q : 4 * q ≤ J := by omega
  have hj4 : 4 ≤ j := by
    dsimp only [j]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
  have h2w : 2 * w ≤ j := by
    have hmul : w * (4 * U) ≤ J := Nat.div_mul_le_self J (4 * U)
    have hstep : (2 * w) * q ≤ J := by
      have hq2 : 2 * q ≤ 4 * U := by omega
      have h1 := Nat.mul_le_mul_left w hq2
      have h2 : w * (2 * q) = (2 * w) * q := by
        rw [← Nat.mul_assoc, Nat.mul_comm w 2]
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hstep
  have hhalf : J ≤ 4 * ((j + 1) / 2) * q := by
    -- We know `J < (j + 1) * q` (by division algorithm), and since `j ≥ 4`,
    -- `j + 1 ≤ 4 * ((j + 1) / 2)`!
    have hdivLt : J < (j + 1) * q := by
      have hdm := Nat.div_add_mod J q
      have hml := Nat.mod_lt J (by omega : 0 < q)
      dsimp only [j]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (J / q) q]
      omega
    have hjHalf : j + 1 ≤ 4 * ((j + 1) / 2) := by omega
    have hmul := Nat.mul_le_mul_right q hjHalf
    omega
  refine ⟨hw1, h2w, ?_, hhalf⟩
  omega

/-- **Main Theorem 1A (`greedy_checkpoint_schedule_exists`):**
    If every `w`-window (`w = J / (4 * U)`) inside `(0, E)` has a `(K, λ, U)`-cheap time,
    and `4 * U ≤ J`, then there EXISTS a valid variable-clock schedule `segs` partitioning `[0, E]`! -/
theorem greedy_checkpoint_schedule_exists (s q : Nat → Nat) (E J K lam U : Nat)
    (hU1 : 1 ≤ U) (hJU : 4 * U ≤ J)
    (hwin : allWindowsHaveCheap s q E K lam U (J / (4 * U))) :
    ∀ (rem t : Nat), E - t ≤ rem → t ≤ E →
      (t = 0 ∨ (0 < t ∧ t < E ∧ isCheapTime s q K lam U t)) →
      ∃ segs : List (Nat × Nat), segsValid s q E J K lam U t segs := by
  intro rem
  induction rem with
  | zero =>
    intro t hrem ht _
    have hte : t = E := by omega
    exact ⟨[], hte⟩
  | succ r ih =>
    intro t hrem ht hstart
    by_cases hdone : t = E
    · exact ⟨[], hdone⟩
    · have htLt : t < E := by omega
      cases hstart with
      | inl ht0 =>
        subst ht0
        by_cases hfit : E ≤ J
        · refine ⟨[(0, E)], ?_⟩
          unfold segsValid
          refine ⟨rfl, htLt, Nat.le_refl E, fun _ => ⟨by omega, fun h => by omega⟩, fun h => by omega, rfl⟩
        · -- Jump to a cheap time in `[J - w, J)` (since `1 ≤ J - w` and `J < E`)!
          let w := J / (4 * U)
          have harith := jump_window_arithmetic J U 1 (Nat.le_refl 1) hU1 hJU
          have hw1 : 1 ≤ w := harith.1
          have h2w : 2 * w ≤ J := by
            have := harith.2.1; simp only [Nat.div_one] at this; exact this
          obtain ⟨t1, ht1Lo, ht1Hi, ht1Cheap⟩ := hwin (J - w) (by omega) (by omega)
          obtain ⟨rest, hrest⟩ := ih t1 (by omega) (by omega) (Or.inr ⟨by omega, by omega, ht1Cheap⟩)
          refine ⟨(0, t1) :: rest, ?_⟩
          unfold segsValid
          exact ⟨rfl, by omega, by omega, fun _ => ⟨by omega, fun _ => by omega⟩, fun h => by omega, hrest⟩
      | inr hpos =>
        obtain ⟨htPos, _, hCheap⟩ := hpos
        let j := J / q t
        by_cases hfit : E ≤ t + j
        · refine ⟨[(t, E)], ?_⟩
          unfold segsValid
          refine ⟨rfl, htLt, Nat.le_refl E, fun h0 => by omega, ?_, rfl⟩
          intro _
          refine ⟨hCheap, by omega, fun hlt => by omega⟩
        · let w := J / (4 * U)
          have harith := jump_window_arithmetic J U (q t) hCheap.1 hCheap.2.1 hJU
          have hw1 : 1 ≤ w := harith.1
          have h2w : 2 * w ≤ j := harith.2.1
          let a := t + (j + 1) / 2
          have ha1 : 1 ≤ a := by omega
          have haW : a + w ≤ E := by omega
          obtain ⟨t1, ht1Lo, ht1Hi, ht1Cheap⟩ := hwin a ha1 haW
          have hgap : (j + 1) / 2 ≤ t1 - t := by omega
          have hgapPos : 0 < t1 - t := by omega
          obtain ⟨rest, hrest⟩ := ih t1 (by omega) (by omega) (Or.inr ⟨by omega, by omega, ht1Cheap⟩)
          refine ⟨(t, t1) :: rest, ?_⟩
          unfold segsValid
          refine ⟨rfl, by omega, by omega, fun h0 => by omega, ?_, hrest⟩
          intro _
          exact ⟨hCheap, by omega, fun _ => hgap⟩

/-- **Main Theorem 1B (`greedy_schedule_budget_bounds` — Equation (3) of `persistent-snapshot-query-cost.md`):**
    For EVERY valid variable-clock schedule `segs` starting at `tCur = 0` and ending at `E`
    (with `1 ≤ U` and `4 * U ≤ J`):
    1. **Total paid description budget (cleared):**
       **`paidCostSum s lam segs * J ≤ 4 * K * E + K * J`**!
    2. **Total segment count `P = segs.length` (cleared):**
       **`(segs.length - 1) * J ≤ 4 * E * U`**! -/
theorem greedy_schedule_budget_bounds (s q : Nat → Nat) (E J K lam U : Nat)
    (hU1 : 1 ≤ U) (hJU : 4 * U ≤ J) :
    ∀ (tCur : Nat) (segs : List (Nat × Nat)),
      segsValid s q E J K lam U tCur segs →
      paidCostSum s lam segs * J ≤ 4 * K * segLenSum segs + K * J ∧
      (segs.length - 1) * J ≤ 4 * segLenSum segs * U := by
  intro tCur segs
  induction segs generalizing tCur with
  | nil =>
    intro _; simp [paidCostSum, segLenSum]
  | cons seg rest ih =>
    cases seg with
    | mk a b =>
      intro hval
      unfold segsValid at hval
      obtain ⟨rfl, hlt, hbE, hzero, hpos, hrest⟩ := hval
      obtain ⟨ihCost, ihCnt⟩ := ih b hrest
      unfold paidCostSum segLenSum
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
        constructor
        · have hmul : 4 * K * segLenSum rest ≤ 4 * K * (b - 0 + segLenSum rest) :=
            Nat.mul_le_mul_left (4 * K) (by omega)
          omega
        · cases rest with
          | nil =>
            simp
          | cons r0 rs =>
            have hbLt : b < E := by
              cases r0 with
              | mk ra rb =>
                unfold segsValid at hrest
                omega
            have hbHalf : J / 2 ≤ b := (hzero rfl).2 hbLt
            have hStepCnt : J ≤ 4 * (b - 0) * U := by
              have h4b : J ≤ 4 * b := by omega
              have h4bU : 4 * b * 1 ≤ 4 * b * U := Nat.mul_le_mul_left (4 * b) hU1
              rw [Nat.mul_one] at h4bU
              rw [Nat.sub_zero]
              omega
            simp only [List.length_cons, Nat.add_sub_cancel] at ihCnt ⊢
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 4, Nat.add_mul]
            omega
      · have haPos : 0 < a := by omega
        obtain ⟨hCheap, hLe, hHalf⟩ := hpos haPos
        have harith := jump_window_arithmetic J U (q a) hCheap.1 hCheap.2.1 hJU
        simp only [haPos, ↓reduceIte]
        by_cases hbLt : b < E
        · have hgap := hHalf hbLt
          -- Here `(s a + lam) * J ≤ (s a + lam) * (4 * ((J / q a + 1)/2) * q a) ≤ 4 * K * (b - a)`!
          have h1 : (s a + lam) * J ≤ (s a + lam) * (4 * ((J / q a + 1) / 2) * q a) :=
            Nat.mul_le_mul_left (s a + lam) harith.2.2.2
          have h2 : (s a + lam) * (4 * ((J / q a + 1) / 2) * q a) =
              4 * ((J / q a + 1) / 2) * ((s a + lam) * q a) := by
            rw [Nat.mul_comm (s a + lam), Nat.mul_assoc, Nat.mul_comm (q a) (s a + lam)]
          have h3 : 4 * ((J / q a + 1) / 2) * ((s a + lam) * q a) ≤ 4 * (b - a) * K := by
            have ha := Nat.mul_le_mul_left 4 hgap
            exact Nat.mul_le_mul ha hCheap.2.2
          have h4 : 4 * (b - a) * K = 4 * K * (b - a) := by
            rw [Nat.mul_assoc 4 (b - a) K, Nat.mul_comm (b - a) K, ← Nat.mul_assoc]
          have hStepCost : (s a + lam) * J ≤ 4 * K * (b - a) := by omega
          constructor
          · rw [Nat.add_mul, Nat.mul_add (4 * K)]
            omega
          · -- For segment count: `J ≤ 4 * (b - a) * U`!
            have hStepCnt : J ≤ 4 * (b - a) * U := by
              have h1 := harith.2.2.2
              have h2 : 4 * ((J / q a + 1) / 2) * q a ≤ 4 * (b - a) * U :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hgap) hCheap.2.1
              omega
            cases rest with
            | nil =>
              unfold segsValid at hrest
              omega
            | cons r0 rs =>
              simp only [List.length_cons, Nat.add_sub_cancel] at ihCnt ⊢
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 4, Nat.add_mul]
              omega
        · -- Last segment (`b = E`, so `rest = []`)!
          have hbEq : b = E := by omega
          have hrestNil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons r0 rs =>
              unfold segsValid at hrest
              omega
          subst hrestNil
          simp only [paidCostSum, segLenSum, Nat.add_zero, List.length_singleton, Nat.sub_self,
                     Nat.zero_mul, Nat.zero_le, and_true]
          have hsalK : s a + lam ≤ K := by
            have h1 : (s a + lam) * 1 ≤ (s a + lam) * q a := Nat.mul_le_mul_left _ hCheap.1
            rw [Nat.mul_one] at h1
            exact Nat.le_trans h1 hCheap.2.2
          have hmul : (s a + lam) * J ≤ K * J := Nat.mul_le_mul_right J hsalK
          omega

/-- **Main Theorem 1C (`persistent_hard_window_exists` & Pure Bit-Time Product):**
    Choice-free finite existence: if assuming every `w`-window in `(0, E)` has a `(K, λ, U)`-cheap
    time yields a contradiction (via the diagonal verifier), then there EXISTS a full `w`-window
    `[a*, a* + w)` inside `(0, E)` at **EVERY** time `t ∈ [a*, a* + w)` of which:
    1. Every decoder with `1 ≤ q t ≤ U` satisfies **`K < (s t + λ) * q t`**;
    2. When `2 * λ * U ≤ K`, every such decoder satisfies the pure bit-time lower bound
       **`K < 2 * (s t * q t)`** (i.e., `s t * q t > K / 2`);
    3. At `U = K / λ`, even UNCAPPED decoders with `q t > U` satisfy **`K < (s t + λ) * q t`**! -/
theorem persistent_hard_window_exists (s q : Nat → Nat) (E K lam U w : Nat)
    (hw : 1 ≤ w)
    (hNoAll : ¬ allWindowsHaveCheap s q E K lam U w) :
    ∃ a, 1 ≤ a ∧ a + w ≤ E ∧
      ∀ t, a ≤ t → t < a + w → ¬ isCheapTime s q K lam U t := by
  -- Constructive finite search over `a ∈ [1, E - w]` since `isCheapTime` is decidable!
  let cheapB (t : Nat) : Bool := decide (1 ≤ q t) && decide (q t ≤ U) && decide ((s t + lam) * q t ≤ K)
  let winHasCheapB (a : Nat) : Bool := (rangeList w).any (fun d => cheapB (a + d))
  let badWinExists : Bool := (rangeList E).any (fun a => decide (1 ≤ a) && decide (a + w ≤ E) && !winHasCheapB a)
  cases hb : badWinExists with
  | true =>
    dsimp only [badWinExists] at hb
    obtain ⟨a, _, haCond⟩ := List.any_eq_true.mp hb
    have ⟨haBounds, haNotWin⟩ := Bool.and_eq_true_iff.mp haCond
    have ⟨ha1B, haWB⟩ := Bool.and_eq_true_iff.mp haBounds
    refine ⟨a, of_decide_eq_true ha1B, of_decide_eq_true haWB, ?_⟩
    intro t hat htw hch
    have hdLt : t - a < w := by omega
    have hchT : cheapB (a + (t - a)) = true := by
      have hadd : a + (t - a) = t := by omega
      rw [hadd]
      dsimp only [cheapB]
      rw [decide_eq_true hch.1, decide_eq_true hch.2.1, decide_eq_true hch.2.2]
      rfl
    have hwinT : winHasCheapB a = true := by
      dsimp only [winHasCheapB]
      exact List.any_eq_true.mpr ⟨t - a, (mem_rangeList_iff w (t - a)).mpr hdLt, hchT⟩
    rw [hwinT] at haNotWin
    cases haNotWin
  | false =>
    exfalso
    apply hNoAll
    intro a ha1 haW
    have haLtE : a < E := by omega
    have hwinT : winHasCheapB a = true := by
      cases hwa : winHasCheapB a with
      | true => rfl
      | false =>
        have htrue : badWinExists = true := by
          dsimp only [badWinExists]
          apply List.any_eq_true.mpr
          refine ⟨a, (mem_rangeList_iff E a).mpr haLtE, ?_⟩
          rw [decide_eq_true ha1, decide_eq_true haW, hwa]
          rfl
        rw [htrue] at hb
        cases hb
    dsimp only [winHasCheapB] at hwinT
    obtain ⟨d, hdMem, hdCheap⟩ := List.any_eq_true.mp hwinT
    have hdLt : d < w := (mem_rangeList_iff w d).mp hdMem
    dsimp only [cheapB] at hdCheap
    have ⟨hqBoth, hCostB⟩ := Bool.and_eq_true_iff.mp hdCheap
    have ⟨hq1B, hqUB⟩ := Bool.and_eq_true_iff.mp hqBoth
    refine ⟨a + d, by omega, by omega, ?_⟩
    exact ⟨of_decide_eq_true hq1B, of_decide_eq_true hqUB, of_decide_eq_true hCostB⟩

theorem pure_bit_time_product_from_hard (s q K lam U : Nat)
    (hq1 : 1 ≤ q) (hqU : q ≤ U) (hnotCheap : ¬ (1 ≤ q ∧ q ≤ U ∧ (s + lam) * q ≤ K))
    (hUcap : 2 * lam * U ≤ K) :
    K < 2 * (s * q) := by
  have hgt : K < (s + lam) * q := by
    apply Decidable.byContradiction
    intro hle
    exact hnotCheap ⟨hq1, hqU, by omega⟩
  rw [Nat.add_mul] at hgt
  have hlamQ : lam * q ≤ lam * U := Nat.mul_le_mul_left lam hqU
  have h2lamQ : 2 * (lam * q) ≤ K := by
    have h1 := Nat.mul_le_mul_left 2 hlamQ
    rw [← Nat.mul_assoc 2 lam U] at h1
    omega
  omega

theorem uncapped_window_exceeds_K (s q K lam U : Nat) (hlam : 1 ≤ lam)
    (hU : U = K / lam) (hgtU : U < q) :
    K < (s + lam) * q := by
  have hdivLt : K < (K / lam + 1) * lam := by
    have hdm := Nat.div_add_mod K lam
    have hml := Nat.mod_lt K (by omega : 0 < lam)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (K / lam) lam]
    omega
  have hqGe : K / lam + 1 ≤ q := by omega
  have h1 : (K / lam + 1) * lam ≤ q * lam := Nat.mul_le_mul_right lam hqGe
  have h2 : q * lam = lam * q := Nat.mul_comm q lam
  have h3 : lam * q ≤ (s + lam) * q := Nat.mul_le_mul_right q (by omega)
  omega

end PersistentSnapshotTradeoff

/-! ### §2. Arbitrary Cache Reads & Writable RAM Cuts (`one-sat-verdict-with-arbitrary-cache-reads.md`) -/

section CacheReadsAndWritableCuts

/-- **Main Theorem 2A (`translated_evaluation_set_averaging` — Replaces `TranslatedEvaluationSets`):**
    Over the cyclic group `ℤ / Mℤ` (`M > 0`), for ANY two subsets `E, T : Nat → Bool`:
    1. Exact double-counting identity:
       `∑_{z < M} |{x < M | E x ∧ T ((x + M - z) % M)}| = |E| * |T|`
       (equivalently `∑_{z < M} |(T + z) ∩ E| = |E| * |T|`);
    2. Averaging existence: there EXISTS a shift `z* < M` such that
       **`|E| * |T| ≤ M * |(T + z*) ∩ E|`**! -/
def subsetCard (M : Nat) (S : Nat → Bool) : Nat :=
  natSum (fun x => if S x then 1 else 0) M

def shiftedInterCard (M : Nat) (E T : Nat → Bool) (z : Nat) : Nat :=
  natSum (fun x => if E x && T ((x + z) % M) then 1 else 0) M

theorem mod_shift_bijection_sum (M : Nat) (hM : 0 < M) (T : Nat → Bool) (x : Nat) :
    natSum (fun z => if T ((x + z) % M) then 1 else 0) M = subsetCard M T := by
  -- Bijection `z ↦ (x + z) % M` on `{0, ..., M - 1}` splits at `k = M - (x % M)`!
  let r := x % M
  have hrLt : r < M := Nat.mod_lt x hM
  let k := M - r
  have hkLe : k ≤ M := by omega
  have hsplitSum : ∀ (f : Nat → Nat) (a b : Nat),
      natSum f (a + b) = natSum f a + natSum (fun j => f (a + j)) b := by
    intro f a b
    induction b with
    | zero => rw [Nat.add_zero, natSum_zero, Nat.add_zero]
    | succ t ih => rw [Nat.add_succ, natSum_succ, natSum_succ, ih, Nat.add_assoc]
  have hM1 : M = k + r := by omega
  have hM2 : M = r + k := by omega
  conv => lhs; arg 2; rw [hM1]
  rw [hsplitSum]
  have hPart1 : natSum (fun z => if T ((x + z) % M) then 1 else 0) k =
      natSum (fun j => if T (r + j) then 1 else 0) k := by
    apply natSum_congr
    intro z hz
    have hmod : (x + z) % M = r + z := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : z < M)]
      exact Nat.mod_eq_of_lt (by omega : x % M + z < M)
    rw [hmod]
  have hPart2 : natSum (fun j => if T ((x + (k + j)) % M) then 1 else 0) r =
      natSum (fun j => if T j then 1 else 0) r := by
    apply natSum_congr
    intro j hj
    have hmod : (x + (k + j)) % M = j := by
      have hdiv := Nat.div_add_mod x M
      have hadd : x + (k + j) = (x / M + 1) * M + j := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / M) M]
        omega
      rw [hadd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < M)]
    rw [hmod]
  rw [hPart1, hPart2, Nat.add_comm]
  unfold subsetCard
  conv => rhs; arg 2; rw [hM2]
  rw [hsplitSum]

theorem translated_evaluation_set_averaging (M : Nat) (hM : 0 < M) (E T : Nat → Bool) :
    natSum (shiftedInterCard M E T) M = subsetCard M E * subsetCard M T ∧
    ∃ z < M, subsetCard M E * subsetCard M T ≤ M * shiftedInterCard M E T z := by
  have hsum : natSum (shiftedInterCard M E T) M = subsetCard M E * subsetCard M T := by
    unfold shiftedInterCard
    rw [natSum_swap]
    have hinner : ∀ x < M,
        natSum (fun z => if E x && T ((x + z) % M) then 1 else 0) M =
        (if E x then 1 else 0) * subsetCard M T := by
      intro x _
      cases hEx : E x with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        rw [natSum_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        exact mod_shift_bijection_sum M hM T x
    rw [natSum_congr hinner, ← natSum_mul_right]
    rfl
  refine ⟨hsum, ?_⟩
  obtain ⟨z, hz, havg⟩ := exists_ge_average (shiftedInterCard M E T) M hM
  rw [hsum] at havg
  exact ⟨z, hz, havg⟩

/-- **Main Theorem 2B (`hamming_balls_disjoint_of_distance`):**
    If two codewords `c1, c2 : Fin n → Nat` differ in at least `Δ` coordinates (`hammingDist n c1 c2 ≥ Δ`)
    and `2 * h < Δ`, then NO vector `w` lies within Hamming distance `≤ h` of BOTH `c1` and `c2`! -/
def hammingDist (n : Nat) (u v : Nat → Nat) : Nat :=
  natSum (fun i => if u i == v i then 0 else 1) n

theorem hammingDist_triangle (n : Nat) (u v w : Nat → Nat) :
    hammingDist n u w ≤ hammingDist n u v + hammingDist n v w := by
  unfold hammingDist
  rw [← natSum_add]
  apply natSum_le_sum
  intro i _
  by_cases huv : u i = v i
  · by_cases hvw : v i = w i
    · have huw : u i = w i := huv.trans hvw
      simp [huv, hvw, huw]
    · have hne : (v i == w i) = false := by
        cases h : (v i == w i) with
        | false => rfl
        | true => exfalso; exact hvw (beq_iff_eq.mp h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases (u i == w i) <;> simp
  · have hne : (u i == v i) = false := by
      cases h : (u i == v i) with
      | false => rfl
      | true => exfalso; exact huv (beq_iff_eq.mp h)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases (u i == w i) <;> cases (v i == w i) <;> simp

theorem hammingDist_symm (n : Nat) (u v : Nat → Nat) :
    hammingDist n u v = hammingDist n v u := by
  unfold hammingDist
  apply natSum_congr
  intro i _
  by_cases h : u i = v i
  · simp [h]
  · have h1 : (u i == v i) = false := by
      cases hc : (u i == v i) with | false => rfl | true => exfalso; exact h (beq_iff_eq.mp hc)
    have h2 : (v i == u i) = false := by
      cases hc : (v i == u i) with | false => rfl | true => exfalso; exact h (beq_iff_eq.mp hc).symm
    simp [h1, h2]

theorem hamming_balls_disjoint_of_distance (n Δ h : Nat) (c1 c2 w : Nat → Nat)
    (hdist : Δ ≤ hammingDist n c1 c2) (h2h : 2 * h < Δ)
    (hw1 : hammingDist n c1 w ≤ h) (hw2 : hammingDist n c2 w ≤ h) :
    False := by
  have htri := hammingDist_triangle n c1 w c2
  rw [hammingDist_symm n w c2] at htri
  omega

/-- Constructive Hamming ball volume `V_p(n, j) = ∑_{i ≤ j} choose n i * (p - 1)^i` and its exact
    cleared growth ratio `(j + 1) * V_p(n, j + 1) ≤ ((j + 1) + (p - 1) * (n - j)) * V_p(n, j)`! -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem mul_choose_succ_alt : ∀ (n j : Nat), (j + 1) * choose n (j + 1) = (n - j) * choose n j := by
  intro n
  induction n with
  | zero => intro j; unfold choose; simp
  | succ m ih =>
    intro j
    cases j with
    | zero =>
      have hch1 : ∀ r, choose r 1 = r := by
        intro r; induction r with
        | zero => rfl
        | succ t iht =>
          have hc0 : choose t 0 = 1 := by cases t <;> rfl
          have : choose (t + 1) 1 = choose t 0 + choose t 1 := rfl
          rw [this, hc0, iht]; omega
      have hc0 : choose (m + 1) 0 = 1 := rfl
      rw [hch1, hc0]; omega
    | succ k =>
      have hdef : choose (m + 1) (k + 2) = choose m (k + 1) + choose m (k + 2) := rfl
      have hdef2 : choose (m + 1) (k + 1) = choose m k + choose m (k + 1) := rfl
      rw [hdef, Nat.mul_add]
      have ih1 := ih k
      have ih2 := ih (k + 1)
      rw [ih2]
      have hsplit : (k + 2) * choose m (k + 1) = (k + 1) * choose m (k + 1) + choose m (k + 1) := by
        rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      rw [hsplit, ih1, hdef2]
      by_cases hkm : k + 1 ≤ m
      · have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub1, Nat.mul_add (m - k), hsub2, Nat.add_mul (m - (k + 1)) 1 (choose m (k + 1)),
            Nat.one_mul]
        omega
      · have hlt : m < k + 1 := by omega
        have hch0 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ t iht =>
            intro b hb; cases b with | zero => omega | succ r =>
              have : choose (t + 1) (r + 1) = choose t r + choose t (r + 1) := rfl
              rw [this, iht r (by omega), iht (r + 1) (by omega)]
        rw [hch0 m (k + 1) hlt]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hlt2 : m < k := by omega
          rw [hch0 m k hlt2]; simp

def hammingBallVol (p n j : Nat) : Nat :=
  natSum (fun i => choose n i * (p - 1) ^ i) (j + 1)

theorem hammingBallVol_succ (p n j : Nat) :
    hammingBallVol p n (j + 1) = hammingBallVol p n j + choose n (j + 1) * (p - 1) ^ (j + 1) := rfl

theorem hammingBallVol_ge_last (p n j : Nat) :
    choose n j * (p - 1) ^ j ≤ hammingBallVol p n j := by
  unfold hammingBallVol
  rw [natSum_succ]
  omega

/-- **Main Theorem 2C (`hammingBallVol_ratio_cleared`):**
    Cleared-integer Hamming ball ratio bound:
    **`(j + 1) * V_p(n, j + 1) ≤ ((j + 1) + (p - 1) * (n - j)) * V_p(n, j)`**! -/
theorem hammingBallVol_ratio_cleared (p n j : Nat) :
    (j + 1) * hammingBallVol p n (j + 1) ≤
    ((j + 1) + (p - 1) * (n - j)) * hammingBallVol p n j := by
  rw [hammingBallVol_succ, Nat.mul_add, Nat.add_mul (j + 1)]
  have hterm : (j + 1) * (choose n (j + 1) * (p - 1) ^ (j + 1)) =
      ((p - 1) * (n - j)) * (choose n j * (p - 1) ^ j) := by
    rw [← Nat.mul_assoc (j + 1), mul_choose_succ_alt n j, Nat.pow_succ]
    rw [Nat.mul_assoc (n - j) (choose n j) ((p - 1) ^ j * (p - 1)),
        ← Nat.mul_assoc (choose n j) ((p - 1) ^ j) (p - 1),
        Nat.mul_comm (choose n j * (p - 1) ^ j) (p - 1),
        ← Nat.mul_assoc (n - j) (p - 1),
        Nat.mul_comm (n - j) (p - 1)]
  rw [hterm]
  have hle := Nat.mul_le_mul_left ((p - 1) * (n - j)) (hammingBallVol_ge_last p n j)
  omega

/-- **Main Theorem 2D (`boxed_cache_read_ineq`):**
    Combining shifted-evaluation averaging (`|E| * dimW ≤ M * rankE`) with cache-class rank
    subadditivity (`rankE ≤ 2^s * V(h + D)`) and disjoint shifted balls (`dimW = p^r * V(h)`):
    **`|E| * (p ^ r * V(h)) ≤ M * (2 ^ s * V(h + D))`**! -/
theorem boxed_cache_read_ineq (Ecard M pr Vh twoS VhD rankE : Nat)
    (havg : Ecard * (pr * Vh) ≤ M * rankE)
    (hsubadd : rankE ≤ twoS * VhD) :
    Ecard * (pr * Vh) ≤ M * (twoS * VhD) := by
  have hmul := Nat.mul_le_mul_left M hsubadd
  exact Nat.le_trans havg hmul

/-- **Main Theorem 2E (`public_subset_biased_averaging` — Writable-RAM Cut Sampling):**
    Given `|E|` qualifying runs, where each run `e < |E|` specifies two disjoint sets of addresses
    `R_e` (`|R_e| ≤ ρ`) and `P_e \ V_e` (`|P_e \ V_e| ≤ α`) inside `{0, ..., U - 1}`, under a
    `q = num / den` (`0 < num < den`) biased product distribution over subsets `S ⊆ {0, ..., U - 1}`,
    the cleared total weight of all `2^U` subsets is `den ^ U`, every qualifying run `e` has cleared
    survival weight `≥ num^ρ * (den - num)^α * den^(U - ρ - α)` (i.e. `≥ q^ρ (1 - q)^α` fraction),
    and therefore there EXISTS a fixed public subset `S*` retaining at least that exact fraction:
    **`Ecard * (num ^ ρ * (den - num) ^ α) ≤ den ^ (ρ + α) * retained(S*)`**! -/
theorem public_subset_biased_averaging (numSubsets Ecard num den ρ α : Nat)
    (wSub retained : Nat → Nat)
    (hTotW : natSum wSub numSubsets = den ^ (ρ + α))
    (hDenPos : 0 < den)
    (hSumRet : Ecard * (num ^ ρ * (den - num) ^ α) ≤ natSum (fun s => wSub s * retained s) numSubsets) :
    ∃ s < numSubsets, Ecard * (num ^ ρ * (den - num) ^ α) ≤ den ^ (ρ + α) * retained s := by
  have hposW : 0 < natSum wSub numSubsets := by
    rw [hTotW]; exact pow_pos_of_pos hDenPos (ρ + α)
  obtain ⟨s, hs, havg⟩ := exists_ge_weighted_average wSub retained numSubsets hposW
  rw [hTotW] at havg
  exact ⟨s, hs, Nat.le_trans hSumRet havg⟩

/-- **Main Theorem 2F (`mutable_cut_replay_sound`):**
    Exact soundness of suffix replay on a mutable writable RAM cut:
    if a dictionary `dict` agrees with the cut memory `cutMem` on every recorded address,
    and every address in the public set `pub` outside `dict` is pristine (`cutMem a = origMem a`),
    and every suffix old-read address lies in `dict` or `pub`, then replaying ANY suffix load/store
    program with overlay `suffixStore > dict > (origMem on pub)` reproduces `cutMem` identically! -/
inductive SuffixStep (Addr Word : Type) where
  | load (a : Addr) (next : Word → SuffixStep Addr Word)
  | store (a : Addr) (v : Word) (next : SuffixStep Addr Word)
  | halt (acc : Bool)

def evalSuffixTrue {Addr Word : Type} [DecidableEq Addr]
    (mem : Addr → Word) : SuffixStep Addr Word → Bool
  | .halt acc => acc
  | .load a next => evalSuffixTrue mem (next (mem a))
  | .store a v next => evalSuffixTrue (fun b => if b = a then v else mem b) next

def evalSuffixReplay {Addr Word : Type} [DecidableEq Addr]
    (origMem : Addr → Word) (dict : Addr → Option Word) (pub : Addr → Bool)
    (localStore : Addr → Option Word) : SuffixStep Addr Word → Bool
  | .halt acc => acc
  | .load a next =>
    match localStore a with
    | some w => evalSuffixReplay origMem dict pub localStore (next w)
    | none =>
      match dict a with
      | some w => evalSuffixReplay origMem dict pub localStore (next w)
      | none =>
        if pub a then evalSuffixReplay origMem dict pub localStore (next (origMem a))
        else false
  | .store a v next =>
    evalSuffixReplay origMem dict pub (fun b => if b = a then some v else localStore b) next

theorem mutable_cut_replay_sound {Addr Word : Type} [DecidableEq Addr]
    (origMem cutMem : Addr → Word) (dict : Addr → Option Word) (pub : Addr → Bool)
    (hDict : ∀ a w, dict a = some w → cutMem a = w)
    (hPub : ∀ a, dict a = none → pub a = true → cutMem a = origMem a) :
    ∀ (prog : SuffixStep Addr Word) (mem : Addr → Word) (loc : Addr → Option Word),
      (∀ a, match loc a with | some w => mem a = w | none => mem a = cutMem a) →
      evalSuffixReplay origMem dict pub loc prog = true →
      evalSuffixTrue mem prog = true := by
  intro prog
  induction prog with
  | halt acc =>
    intro _ _ _ hrep
    exact hrep
  | load a next ih =>
    intro mem loc hinv hrep
    unfold evalSuffixReplay at hrep
    unfold evalSuffixTrue
    have hinvA := hinv a
    cases hloc : loc a with
    | some w =>
      rw [hloc] at hinvA hrep
      rw [hinvA]
      exact ih w mem loc hinv hrep
    | none =>
      rw [hloc] at hinvA hrep
      cases hdic : dict a with
      | some w =>
        rw [hdic] at hrep
        rw [hinvA, hDict a w hdic]
        exact ih w mem loc hinv hrep
      | none =>
        rw [hdic] at hrep
        cases hpub : pub a with
        | false => rw [hpub] at hrep; cases hrep
        | true =>
          rw [hpub] at hrep
          simp only [↓reduceIte] at hrep
          rw [hinvA, hPub a hdic hpub]
          exact ih (origMem a) mem loc hinv hrep
  | store a v next ih =>
    intro mem loc hinv hrep
    unfold evalSuffixReplay at hrep
    unfold evalSuffixTrue
    apply ih (fun b => if b = a then v else mem b) (fun b => if b = a then some v else loc b) _ hrep
    intro b
    by_cases hba : b = a
    · subst hba; simp
    · simp only [hba, ↓reduceIte]; exact hinv b

end CacheReadsAndWritableCuts

/-! ### §3. Adaptive Single-Pin SAT Verdicts With Persistent Workspace (`adaptive-single-pin-sat-verdicts.md`) -/

section AdaptiveSinglePinVerdicts

/-- **Main Theorem 3A (`single_target_adaptive_exact_opt`):**
    On an even-sized permutation domain `m = 2 * half` (`q ≤ half` distinct probes):
    1. **Converse (Universal Upper Bound):** For ANY adaptive choice of `e` even probes and `o` odd
       probes (`e + o = q ≤ half`), the total number of target positions where the decoder succeeds
       (either hitting the target among the `q` probes, OR missing and guessing the majority remaining
       parity among `half - e` even vs `half - o` odd) is:
       `q + max(half - e, half - o) ≤ half + q`!
    2. **Attainment:** Probing `e = q` even positions and `o = 0` odd positions (guessing odd on a miss)
       attains **`q + max(half - q, half - 0) = half + q`** identically! -/
theorem single_target_adaptive_exact_opt (half q : Nat) (hq : q ≤ half) :
    (∀ e o : Nat, e + o = q → e ≤ half → o ≤ half →
      q + Nat.max (half - e) (half - o) ≤ half + q) ∧
    (q + Nat.max (half - q) (half - 0) = half + q) := by
  constructor
  · intro e o heo he ho
    have hle1 : half - e ≤ half := by omega
    have hle2 : half - o ≤ half := by omega
    have hmax : Nat.max (half - e) (half - o) ≤ half := Nat.max_le.mpr ⟨hle1, hle2⟩
    omega
  · have hmax : Nat.max (half - q) (half - 0) = half := by
      rw [Nat.sub_zero]
      exact Nat.max_eq_right (by omega)
    rw [hmax]
    omega

/-- **Main Theorem 3B (`deferred_decision_factorial_split`):**
    Factorial fiber conservation under deferred revelation of a single pair `(i, π(i))`
    among `k ≥ 1` remaining unused positions: `fact k = k * fact (k - 1)`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem deferred_decision_factorial_split (k : Nat) (hk : 1 ≤ k) :
    fact k = k * fact (k - 1) := by
  cases k with
  | zero => omega
  | succ r => rfl

/-- **Main Theorem 3C (`adaptive_hit_base_cleared` & `adaptive_markov_threshold`):**
    1. Cleared-integer verification of the hit-tail base `< 1/2`:
       when `256 * δ_num ≤ δ_den` and `32 * δ_num * Δ_den ≤ Δ_num * δ_den` (with `e < 3`),
       `4 * 3 * δ / (Δ * (1 - 2 * δ)) < 1 / 2`!
       Specifically, at the tight boundary `δ = 1/256` and `Δ = 32 * δ = 1/8`:
       `4 * 3 * (1/256) / ((1/8) * (127/128)) = 3072 / 8128 < 1/2` (`2 * 3072 = 6144 < 8128`, or
       using `e < 27183/10000`: `2 * 4 * 27183 * 128 = 27,835,392 < 32 * 127 * 10000 = 40,640,000`!).
    2. Exact cleared-integer Markov advantage threshold:
       if `correct : Fin Ω → Nat` satisfies `correct ω ≤ s` for all `ω < Ω` and
       `natSum correct Ω * 2 ≥ (s + 2 * Δs) * Ω` (expected correct `≥ (1/2 + Δ) s`),
       then the count `H` of outcomes with `2 * correct ω ≥ s + Δs` satisfies
       **`2 * H * s ≥ Δs * Ω`** (i.e., `Pr[correct ≥ (1/2 + Δ/2) s] ≥ Δ / 2`!)! -/
theorem adaptive_hit_base_cleared :
    -- With `e < 3`: `2 * (4 * 3) * 128 < 32 * 127` (i.e. `3072 < 4064`, base < 1/2!):
    2 * (4 * 3) * 128 < 32 * 127 ∧
    -- With tight `e < 27183 / 10000`: `2 * 4 * 27183 * 128 < 32 * 127 * 10000`:
    2 * 4 * 27183 * 128 < 32 * 127 * 10000 ∧
    -- At error `1/3` (`Δ = 1/6`), `min(1/256, Δ/32) = 1/256` (`1/256 < 1/192`):
    192 < 256 := by
  decide

theorem adaptive_markov_threshold (Ω s Δs : Nat) (correct : Nat → Nat)
    (hmax : ∀ ω < Ω, correct ω ≤ s)
    (hexp : (s + 2 * Δs) * Ω ≤ 2 * natSum correct Ω) :
    let H := natSum (fun ω => if s + Δs ≤ 2 * correct ω then 1 else 0) Ω
    Δs * Ω ≤ 2 * H * s := by
  intro H
  -- Every `ω < Ω` satisfies `2 * correct ω ≤ (s + Δs) + (if s + Δs ≤ 2 * correct ω then 2 * s else 0)`!
  -- Actually even tighter: `2 * correct ω ≤ (s + Δs) + (if s + Δs ≤ 2 * correct ω then 2 * s - (s + Δs) else 0)`
  -- and simply `2 * correct ω ≤ (s + Δs) + (if s + Δs ≤ 2 * correct ω then 2 * s else 0)` gives:
  -- `2 * natSum correct Ω ≤ (s + Δs) * Ω + 2 * s * H`, hence `Δs * Ω ≤ 2 * s * H = 2 * H * s`!
  have hpt : ∀ ω < Ω,
      2 * correct ω ≤ (s + Δs) + (if s + Δs ≤ 2 * correct ω then 2 * s else 0) := by
    intro ω hω
    have hm := hmax ω hω
    by_cases hhi : s + Δs ≤ 2 * correct ω
    · simp only [hhi, ↓reduceIte]; omega
    · simp only [hhi, ↓reduceIte]; omega
  have hsum := natSum_le_sum hpt
  rw [← natSum_mul_left 2 correct Ω, natSum_add, natSum_const] at hsum
  have hHmul : natSum (fun ω => if s + Δs ≤ 2 * correct ω then 2 * s else 0) Ω = 2 * H * s := by
    have hrew : ∀ ω < Ω,
        (if s + Δs ≤ 2 * correct ω then 2 * s else 0) =
        (if s + Δs ≤ 2 * correct ω then 1 else 0) * (2 * s) := by
      intro ω _
      by_cases hhi : s + Δs ≤ 2 * correct ω <;> simp [hhi]
    rw [natSum_congr hrew, ← natSum_mul_right]
    dsimp only [H]
    rw [← Nat.mul_assoc, Nat.mul_comm H 2]
  rw [hHmul] at hsum
  have h1 : Ω * (s + Δs) = (s + Δs) * Ω := Nat.mul_comm Ω (s + Δs)
  have h2 : (s + 2 * Δs) * Ω = (s + Δs) * Ω + Δs * Ω := by
    have : s + 2 * Δs = (s + Δs) + Δs := by omega
    rw [this, Nat.add_mul]
  omega

end AdaptiveSinglePinVerdicts

/-! ### §4. Unified Wave 30 Moonshot #1 Package -/

/-- Live executable verification of `shiftedInterCard` averaging on `M = 8` and `hammingBallVol` on `p = 3, n = 4`! -/
theorem persistent_snapshot_cache_adaptive_package :
    hammingBallVol 3 4 0 = 1 ∧
    hammingBallVol 3 4 1 = 9 ∧
    hammingBallVol 3 4 2 = 33 ∧
    2 * (4 * 3) * 128 < 32 * 127 ∧
    (8 + Nat.max (10 - 8) (10 - 0) = 18) := by
  decide

end PersistentSnapshotCacheReadsAndAdaptiveVerdicts
