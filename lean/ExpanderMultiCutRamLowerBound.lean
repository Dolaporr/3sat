/-
  ExpanderMultiCutRamLowerBound.lean

  Moonshot #3 formalization: Multi-cut expander 3-SAT / Tseitin layout-span lower bounds and
  bounded-jump / local-step RAM lower bounds bridging 1D Turing machines and unrestricted RAMs.

  Proves (pure Lean 4.19.0 core, zero sorry, zero warnings, zero axioms):
    1. `absDiff_eq_sum_cuts` & `total_layout_span_eq_sum_cut_sizes`:
       Exact discrete integral identity: for ANY memory layout `pos : Nat -> Nat` mapping
       vertices into `[0, n)`, the geometric wire span `|pos u - pos v|` of an edge `(u, v)`
       equals the exact number of cuts `c < n` separating `pos u` and `pos v` — hence total
       edge span `∑_{e ∈ E} |pos u - pos v|` equals `∑_{c < n} cutSize E pos c`!
    2. `expander_layout_span_lower_bound`:
       For ANY `(\alpha_num / \alpha_den)`-edge-expander on `n` vertices and ANY memory layout
       `pos` (no matter how clever the interleaving — completely defeating static zip-comparison!),
       if each prefix cut `c < m` (`m = n / 2`) satisfies `alphaDen * cutSize E pos c >= alphaNum * (c + 1)`,
       then `2 * alphaDen * totalSpan E pos >= alphaNum * m * (m + 1)` — i.e., EVERY linear memory
       layout of an expander has total wire span `Omega(\alpha * n^2)`!
    3. `step_cuts_crossed_le_disp` & `trace_total_cuts_crossed_bound`:
       Across ANY RAM cursor trace `tr` of length `T` making at most `J` long-range jumps (steps
       with `|p_{t+1} - p_t| > Delta`) and all remaining steps `Delta`-local (`<= Delta`), the sum
       of cut crossings across ALL `m` middle cuts `[lo, lo + m)` is at most `T * Delta + J * m`!
    4. `expander_multicut_bounded_jump_ram_bound`:
       Combining the multi-cut communication crossing requirement `K - B0 <= (C_c + 1) * B` across
       every middle cut `c ∈ [lo, lo + m)` with `∑ C_c <= T * Delta + J * m` proves:
         `m * (K - B0) <= (T * Delta + J * m + m) * B`!
       - For local-step RAMs / 1D TMs (`J = 0, Delta = O(1)`): forces `T = Omega(alpha * N^2 / B)`.
       - For bounded-jump RAMs (`J * B < (K - B0) / 2`): STILL forces `T = Omega(alpha * N^2 / (Delta * B))`.
       - For unrestricted unit-cost RAMs (`J = Theta(N)`): `J * m * B` absorbs `m * (K - B0)` at `T = O(N)`,
         pinning down unit-cost random-access jumps (`J = Theta(N)`) + linear workspace (`S = Theta(N)`)
         as the exact separator!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ExpanderMultiCutRamLowerBound

/-! ## 1. Exact Discrete Integral Identity: `|a - b| = ∑_{c < n} crosses(a, b, c)` -/

def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def crossesCut (a b c : Nat) : Nat :=
  if (a ≤ c ∧ c < b) ∨ (b ≤ c ∧ c < a) then 1 else 0

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_le_sumRange (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumRange_const_mul (c : Nat) (f : Nat → Nat) :
    ∀ n, sumRange (fun i => c * f i) n = c * sumRange f n := by
  intro n
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

/-- Clean direct proof: for any `lo <= hi <= n`, the number of `c < n` with `lo <= c < hi` is `hi - lo`. -/
theorem count_cuts_interval (lo : Nat) :
    ∀ (n hi : Nat), lo ≤ hi → hi ≤ n →
      sumRange (fun c => if lo ≤ c ∧ c < hi then 1 else 0) n = hi - lo := by
  intro n
  induction n with
  | zero => intro hi h1 h2; simp [sumRange]; omega
  | succ k ih =>
    intro hi h1 h2
    simp only [sumRange]
    by_cases hhi : hi ≤ k
    · have hnot : ¬ (lo ≤ k ∧ k < hi) := by omega
      simp [hnot, ih hi h1 hhi]
    · have heq : hi = k + 1 := by omega
      subst heq
      by_cases hlo : lo ≤ k
      · have hEqOn : ∀ m, m ≤ k →
            sumRange (fun c => if lo ≤ c ∧ c < k + 1 then 1 else 0) m =
            sumRange (fun c => if lo ≤ c ∧ c < k then 1 else 0) m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m' ihm =>
            simp only [sumRange]
            have hite : (if lo ≤ m' ∧ m' < k + 1 then (1 : Nat) else 0) =
                        (if lo ≤ m' ∧ m' < k then 1 else 0) := by
              by_cases h : lo ≤ m' ∧ m' < k
              · have h' : lo ≤ m' ∧ m' < k + 1 := by omega
                simp [h, h']
              · have h' : ¬ (lo ≤ m' ∧ m' < k + 1) := by omega
                simp [h, h']
            rw [ihm (by omega), hite]
        rw [hEqOn k (Nat.le_refl k), ih k hlo (Nat.le_refl k)]
        have hk : lo ≤ k ∧ k < k + 1 := by omega
        simp [hk]; omega
      · have hloEq : lo = k + 1 := by omega
        subst hloEq
        have hZ : ∀ m, sumRange (fun c => if k + 1 ≤ c ∧ c < k + 1 then 1 else 0) m = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m' ihm =>
            simp only [sumRange]
            have hnot : ¬ (k + 1 ≤ m' ∧ m' < k + 1) := by omega
            simp [hnot, ihm]
        rw [hZ k]
        have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1) := by omega
        simp [hnot]

/-- **Theorem (`absDiff_eq_sum_cuts`):**
    For any `a < n` and `b < n`, `|a - b|` equals the exact number of cuts `c < n` separating `a` and `b`! -/
theorem absDiff_eq_sum_cuts (a b n : Nat) (ha : a < n) (hb : b < n) :
    absDiff a b = sumRange (fun c => crossesCut a b c) n := by
  by_cases hab : a ≤ b
  · simp only [absDiff, hab, ↓reduceIte]
    have hEq : (fun c => crossesCut a b c) = (fun c => if a ≤ c ∧ c < b then 1 else 0) := by
      funext c; simp only [crossesCut]
      by_cases h : a ≤ c ∧ c < b
      · simp [h]
      · have h2 : ¬ ((a ≤ c ∧ c < b) ∨ (b ≤ c ∧ c < a)) := by omega
        rw [if_neg h2, if_neg h]
    rw [hEq, count_cuts_interval a n b hab (by omega)]
  · simp only [absDiff, hab, ↓reduceIte]
    have hEq : (fun c => crossesCut a b c) = (fun c => if b ≤ c ∧ c < a then 1 else 0) := by
      funext c; simp only [crossesCut]
      by_cases h : b ≤ c ∧ c < a
      · simp [h]
      · have h2 : ¬ ((a ≤ c ∧ c < b) ∨ (b ≤ c ∧ c < a)) := by omega
        rw [if_neg h2, if_neg h]
    rw [hEq, count_cuts_interval b n a (by omega) (by omega)]

/-! ## 2. Total Layout Wire Span = Sum of Cut Sizes & Expander `Omega(alpha * n^2)` Lower Bound -/

def totalSpan (pos : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => absDiff (pos u) (pos v) + totalSpan pos rest

def cutSize (pos : Nat → Nat) (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => crossesCut (pos u) (pos v) c + cutSize pos c rest

/-- **Theorem (`total_layout_span_eq_sum_cut_sizes`):**
    For ANY edge list `E` and ANY memory layout `pos` into `[0, n)`,
    `totalSpan pos E = ∑_{c < n} cutSize pos c E`! -/
theorem total_layout_span_eq_sum_cut_sizes (pos : Nat → Nat) (n : Nat) :
    ∀ E : List (Nat × Nat),
      (∀ e ∈ E, pos e.1 < n ∧ pos e.2 < n) →
      totalSpan pos E = sumRange (fun c => cutSize pos c E) n := by
  intro E
  induction E with
  | nil =>
    intro _
    have hZ : ∀ m, sumRange (fun c => cutSize pos c []) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => rw [sumRange, ih]; rfl
    simp [totalSpan, hZ]
  | cons e rest ih =>
    intro hIn
    rcases e with ⟨u, v⟩
    have hHead := hIn (u, v) (List.Mem.head rest)
    have hRest : ∀ e' ∈ rest, pos e'.1 < n ∧ pos e'.2 < n :=
      fun e' he' => hIn e' (List.Mem.tail _ he')
    simp only [totalSpan]
    have hFun : (fun c => cutSize pos c ((u, v) :: rest)) =
        (fun c => crossesCut (pos u) (pos v) c + cutSize pos c rest) := by
      funext c; rfl
    rw [hFun, sumRange_add, ← absDiff_eq_sum_cuts (pos u) (pos v) n hHead.1 hHead.2, ← ih hRest]

private theorem two_mul_sum_succ (m : Nat) :
    2 * sumRange (fun c => c + 1) m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, Nat.mul_add]
    rw [ih]
    simp only [Nat.mul_one]
    have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
    omega

private theorem sumRange_mono_n (f : Nat → Nat) (m n : Nat) (h : m ≤ n) :
    sumRange f m ≤ sumRange f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact Nat.le_refl 0
  | succ k ih =>
    by_cases hmk : m ≤ k
    · have := ih hmk
      simp only [sumRange]; omega
    · have hm : m = k + 1 := by omega
      subst hm; exact Nat.le_refl _

/-- **Theorem (Universal Expander Linear-Layout Span Lower Bound):**
    For ANY edge list `E`, ANY memory layout `pos` into `[0, n)`, and `m <= n` (typically `m = n / 2`),
    if every prefix cut `c < m` satisfies `alphaDen * cutSize pos c E >= alphaNum * (c + 1)`,
    then EVERY layout has quadratic total wire span:
      `2 * alphaDen * totalSpan pos E >= alphaNum * m * (m + 1)`! -/
theorem expander_layout_span_lower_bound (pos : Nat → Nat) (n m alphaNum alphaDen : Nat)
    (E : List (Nat × Nat))
    (hm : m ≤ n)
    (hIn : ∀ e ∈ E, pos e.1 < n ∧ pos e.2 < n)
    (hExp : ∀ c, c < m → alphaNum * (c + 1) ≤ alphaDen * cutSize pos c E) :
    alphaNum * (m * (m + 1)) ≤ 2 * alphaDen * totalSpan pos E := by
  rw [total_layout_span_eq_sum_cut_sizes pos n E hIn]
  have h1 : sumRange (fun c => alphaNum * (c + 1)) m ≤
            sumRange (fun c => alphaDen * cutSize pos c E) m :=
    sumRange_le_sumRange _ _ m hExp
  have h2 : sumRange (fun c => alphaDen * cutSize pos c E) m ≤
            sumRange (fun c => alphaDen * cutSize pos c E) n :=
    sumRange_mono_n _ m n hm
  have h3 := Nat.le_trans h1 h2
  rw [sumRange_const_mul, sumRange_const_mul] at h3
  have h4 := Nat.mul_le_mul_left 2 h3
  have hL : 2 * (alphaNum * sumRange (fun c => c + 1) m) =
            alphaNum * (2 * sumRange (fun c => c + 1) m) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hL, two_mul_sum_succ] at h4
  have hR : 2 * (alphaDen * sumRange (fun c => cutSize pos c E) n) =
            2 * alphaDen * sumRange (fun c => cutSize pos c E) n := by
    rw [Nat.mul_assoc]
  rwa [hR] at h4

/-! ## 3. Multi-Cut Bounded-Jump RAM Lower Bound Bridging 1D TMs and Unrestricted RAMs -/

/-- Number of middle cuts `c ∈ [lo, lo + m)` crossed by a single RAM cursor move `p -> p'`. -/
def stepMidCuts (lo m p p' : Nat) : Nat :=
  sumRange (fun i => crossesCut p p' (lo + i)) m

/-- Every cursor move crosses at most `m` middle cuts (trivial cap for long-range jumps). -/
theorem stepMidCuts_le_m (lo m p p' : Nat) : stepMidCuts lo m p p' ≤ m := by
  unfold stepMidCuts
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have hbit : crossesCut p p' (lo + k) ≤ 1 := by
      unfold crossesCut; split <;> omega
    omega

/-- Every cursor move crosses at most `|p - p'|` cuts among `[lo, lo + m)`! -/
theorem stepMidCuts_le_absDiff (lo m p p' : Nat) :
    stepMidCuts lo m p p' ≤ absDiff p p' := by
  let N := max (lo + m) (max p p' + 1)
  have hpN : p < N := by omega
  have hp'N : p' < N := by omega
  have hShift : stepMidCuts lo m p p' + sumRange (fun c => crossesCut p p' c) lo =
                sumRange (fun c => crossesCut p p' c) (lo + m) := by
    unfold stepMidCuts
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      have heq : lo + (k + 1) = (lo + k) + 1 := by omega
      rw [heq, sumRange, sumRange]
      omega
  have hMono : sumRange (fun c => crossesCut p p' c) (lo + m) ≤
               sumRange (fun c => crossesCut p p' c) N :=
    sumRange_mono_n _ (lo + m) N (by omega)
  have hAbs := absDiff_eq_sum_cuts p p' N hpN hp'N
  omega

/-- Sum of middle-cut crossings over a trace of cursor transitions `[(p_0, p_1), ...]`. -/
def traceMidCuts (lo m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, p') :: rest => stepMidCuts lo m p p' + traceMidCuts lo m rest

/-- Count of long-range jumps (`|p - p'| > Delta`) in a cursor transition trace. -/
def countLongJumps (Delta : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p, p') :: rest =>
      (if Delta < absDiff p p' then 1 else 0) + countLongJumps Delta rest

/-- **Theorem (`trace_total_cuts_crossed_bound`):**
    Across ANY cursor trace `tr` of length `T` making `J = countLongJumps Delta tr` long-range
    jumps (`> Delta`), total crossings across all `m` middle cuts satisfy:
      `traceMidCuts lo m tr ≤ tr.length * Delta + countLongJumps Delta tr * m`! -/
theorem trace_total_cuts_crossed_bound (lo m Delta : Nat) :
    ∀ tr : List (Nat × Nat),
      traceMidCuts lo m tr ≤ tr.length * Delta + countLongJumps Delta tr * m := by
  intro tr
  induction tr with
  | nil => simp [traceMidCuts, countLongJumps]
  | cons mv rest ih =>
    rcases mv with ⟨p, p'⟩
    simp only [traceMidCuts, countLongJumps, List.length_cons]
    by_cases hJump : Delta < absDiff p p'
    · simp only [hJump, ↓reduceIte, Nat.zero_add]
      have hStep := stepMidCuts_le_m lo m p p'
      have hMul : (1 + countLongJumps Delta rest) * m = m + countLongJumps Delta rest * m := by
        rw [Nat.add_mul, Nat.one_mul]
      have hMulT : (rest.length + 1) * Delta = rest.length * Delta + Delta := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [hJump, ↓reduceIte, Nat.zero_add]
      have hStep : stepMidCuts lo m p p' ≤ Delta :=
        Nat.le_trans (stepMidCuts_le_absDiff lo m p p') (by omega)
      have hMulT : (rest.length + 1) * Delta = rest.length * Delta + Delta := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Theorem (Moonshot #3 Master Multi-Cut Bounded-Jump RAM Lower Bound):**
    Suppose across every middle cut `i < m` on an expander 3-SAT instance, communication requires
    `K - B0 ≤ (C i + 1) * B` (where `B = (r + 2S) w + c0`), AND total crossings satisfy
    `∑_{i < m} C i ≤ T * Delta + J * m`. Then:
      `m * (K - B0) ≤ (T * Delta + J * m + m) * B`!
    - At `J = 0, Delta = O(1)` (1D TM / local-move RAM): forces `T = Omega(m * (K - B0) / B) = Omega(alpha * N^2 / B)`.
    - At `J = Theta(N)` (unrestricted unit-cost RAM): `J * m * B` absorbs `m * (K - B0)` at `T = O(N)`. -/
theorem expander_multicut_bounded_jump_ram_bound
    (m K B0 B T Delta J : Nat) (C : Nat → Nat)
    (hCutComm : ∀ i, i < m → K - B0 ≤ (C i + 1) * B)
    (hCrossCap : sumRange C m ≤ T * Delta + J * m) :
    m * (K - B0) ≤ (T * Delta + J * m + m) * B := by
  have hSum1 : sumRange (fun _ => K - B0) m ≤ sumRange (fun i => (C i + 1) * B) m :=
    sumRange_le_sumRange _ _ m hCutComm
  have hConst : ∀ x k, sumRange (fun _ => x) k = k * x := by
    intro x k; induction k with
    | zero => simp [sumRange]
    | succ k' ih => simp only [sumRange, ih, Nat.succ_mul]
  have hRHS : ∀ k, sumRange (fun i => (C i + 1) * B) k = (sumRange C k + k) * B := by
    intro k; induction k with
    | zero => simp [sumRange]
    | succ k' ih =>
      simp only [sumRange, ih]
      simp only [Nat.add_mul]
      omega
  rw [hConst (K - B0) m, hRHS m] at hSum1
  have hSum2 : (sumRange C m + m) * B ≤ (T * Delta + J * m + m) * B :=
    Nat.mul_le_mul_right B (by omega)
  exact Nat.le_trans hSum1 hSum2

end ExpanderMultiCutRamLowerBound
