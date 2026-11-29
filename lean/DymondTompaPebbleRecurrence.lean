import Std

namespace DymondTompaPebbleRecurrence

/-!
# Self-contained proof of the Paul–Tarjan–Celoni / Dymond–Tompa `O(e / log₂ e)` recurrence

This file removes the unverified recurrence-solution dependency from
`notes/ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md` (Section 5 & Section 11).

We formalize two pieces in pure Lean 4:
1. **Arbitrary-out-degree balanced topological split (`balanced_edge_split`)**:
   For any sequence of non-negative integers `L, R, D : Nat → Nat` representing the internal
   edges of the prefix `{0..t-1}`, the suffix `{t..n-1}`, and the crossing edges of an
   in-degree-2 DAG on `n` vertices with `e = L t + R t + D t` total edges (`L 0 = 0`, `R n = 0`,
   `L (t + 1) ≤ L t + 2`), there exists a split vertex `t* < n` such that:
   - `2 * L t* ≤ e - D t*`
   - `R (t* + 1) ≤ L t* + 1` (hence `2 * R (t* + 1) ≤ e - D t* + 2`),
   with **no bound on out-degree**. Pebbling the single vertex `t*` splits the remaining edges
   into two sub-DAGs of sizes `L t*` and `R (t* + 1)` connected by at most `D t*` crossing edges.
2. **Closed-form solution of the two-case recurrence (`pebble_recurrence_bound`)**:
   Any function `q : Nat → Nat` satisfying `q e ≤ e` for `e < 1024` and, for `e ≥ 1024` with
   `k = Nat.log2 e`, either
   - Case 1 (`d ≤ 3 * e / k`): `q e ≤ q (e / 2 + 1) + 3 * e / k + 1`, or
   - Case 2 (`d > 3 * e / k`): `q e ≤ 2 * q ((e - d) / 2 + 1) + 3` (with `d ≤ e`),
   satisfies **`q e ≤ 12 * e / k`** for every `e ≥ 1024` (and `q e ≤ 12 * e / max 1 (Nat.log2 e)`
   for every `e ≥ 1`, hence `q e = O(e / log₂ e)` with explicit constant `12`).
-/

section BalancedEdgeSplit

/-- Existence of the last index `t < n` with `L t ≤ R t` whenever `L 0 ≤ R 0` and `L n > R n`. -/
theorem exists_crossing_index (L R : Nat → Nat) (n : Nat)
    (h0 : L 0 ≤ R 0) (hn : L n > R n) :
    ∃ t, t < n ∧ L t ≤ R t ∧ L (t + 1) > R (t + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : L m ≤ R m
    · exact ⟨m, Nat.lt_succ_self m, hm, hn⟩
    · have hgt : L m > R m := Nat.gt_of_not_le hm
      obtain ⟨t, htm, hle, hnext⟩ := ih hgt
      exact ⟨t, Nat.lt_trans htm (Nat.lt_succ_self m), hle, hnext⟩

/-- Balanced edge split for an in-degree-2 DAG of arbitrary out-degree:
    pebbling the single vertex `t*` leaves both halves of size `≤ (e - D t*) / 2 + 1`. -/
theorem balanced_edge_split (L R D : Nat → Nat) (n e : Nat)
    (he : e ≥ 1)
    (hsum : ∀ t, t ≤ n → L t + R t + D t = e)
    (hL0 : L 0 = 0)
    (hRn : R n = 0)
    (hDn : D n = 0)
    (hstep : ∀ t, t < n → L (t + 1) ≤ L t + 2) :
    ∃ t, t < n ∧
      2 * L t ≤ e - D t ∧
      R (t + 1) ≤ L t + 1 ∧
      2 * R (t + 1) ≤ e - D t + 2 := by
  have h0 : L 0 ≤ R 0 := by
    have := hsum 0 (Nat.zero_le n); omega
  have hn : L n > R n := by
    have := hsum n (Nat.le_refl n); omega
  obtain ⟨t, htn, hle, hgt⟩ := exists_crossing_index L R n h0 hn
  have hst := hsum t (Nat.le_of_lt htn)
  have hinc := hstep t htn
  refine ⟨t, htn, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

end BalancedEdgeSplit

section RecurrenceSolution

/-- Helper: `2^(m+1) / m` is nondecreasing in `m ≥ 2` (stated in cross-multiplied `Nat` form). -/
theorem pow2_div_mono (m M : Nat) (hm : m ≥ 2) (hle : m ≤ M) :
    M * 2 ^ (m + 1) ≤ m * 2 ^ (M + 1) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases heq : m = k + 1
    · subst heq; exact Nat.le_refl _
    · have hmk : m ≤ k := by omega
      have h1 := ih hmk
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : (k + 1) * 2 ^ (m + 1) ≤ 2 * (k * 2 ^ (m + 1)) := by
        have hk : k ≥ 2 := by omega
        calc (k + 1) * 2 ^ (m + 1)
            ≤ (2 * k) * 2 ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (k * 2 ^ (m + 1)) := Nat.mul_assoc 2 k _
      have h3 : 2 * (k * 2 ^ (m + 1)) ≤ 2 * (m * 2 ^ (k + 1)) := Nat.mul_le_mul_left 2 h1
      calc (k + 1) * 2 ^ (m + 1)
          ≤ 2 * (m * 2 ^ (k + 1)) := Nat.le_trans h2 h3
        _ = m * (2 * 2 ^ (k + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
        _ = m * 2 ^ (k + 2) := by rw [← hpow]

/-- Basic properties of `Nat.log2`: for `x ≥ 1`, `2^(Nat.log2 x) ≤ x < 2^(Nat.log2 x + 1)`. -/
theorem log2_bounds (x : Nat) (hx : x ≥ 1) :
    2 ^ Nat.log2 x ≤ x ∧ x < 2 ^ (Nat.log2 x + 1) := by
  have hne : x ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 x ≤ x := (Nat.le_log2 hne).mp (Nat.le_refl _)
  have h2 : x < 2 ^ (Nat.log2 x + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  exact ⟨h1, h2⟩

theorem log2_ge_of_pow_le (x k : Nat) (h : 2 ^ k ≤ x) : k ≤ Nat.log2 x := by
  have hpos : 2 ^ k ≥ 1 := Nat.one_le_two_pow
  have hne : x ≠ 0 := by omega
  exact (Nat.le_log2 hne).mpr h

theorem log2_le_of_lt_pow (x k : Nat) (hx : x ≥ 1) (h : x < 2 ^ (k + 1)) : Nat.log2 x ≤ k := by
  have hne : x ≠ 0 := by omega
  have hlt : Nat.log2 x < k + 1 := (Nat.log2_lt hne).mpr h
  omega

/-- Auxiliary: `10 * k + k^2 ≤ 2^k` for all `k ≥ 10`. -/
theorem quad_le_pow2 (k : Nat) (hk : k ≥ 10) : 10 * k + k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 9
    · subst hm; decide
    · have hm10 : m ≥ 10 := by omega
      have h1 := ih hm10
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : 10 * (m + 1) + (m + 1) * (m + 1) ≤ 2 * (10 * m + m * m) := by
        have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega

/-- Exact Case-1 algebraic step (`e ≥ 1024`, `k = Nat.log2 e ≥ 10`). -/
theorem case1_step (e k : Nat) (hk : k ≥ 10) (he : 2 ^ k ≤ e) :
    12 * (e / 2 + 1) / (k - 1) + 3 * e / k + 1 ≤ 12 * e / k := by
  have hquad : 10 * k + k * k ≤ e := Nat.le_trans (quad_le_pow2 k hk) he
  -- It suffices to show `(12*(e/2+1)/(k-1) + 3*e/k + 1) * k ≤ 12*e - (k - 1)`?
  -- Even cleaner: compare each quotient via `a / b` bounds in `Nat`:
  -- Set q1 = 12 * (e / 2 + 1) / (k - 1), q2 = 3 * e / k.
  -- Then q1 * (k - 1) ≤ 6 * e + 12 and q2 * k ≤ 3 * e.
  have hq1 : (12 * (e / 2 + 1) / (k - 1)) * (k - 1) ≤ 6 * e + 12 := by
    have h1 := Nat.div_mul_le_self (12 * (e / 2 + 1)) (k - 1)
    omega
  have hq2 : (3 * e / k) * k ≤ 3 * e := Nat.div_mul_le_self (3 * e) k
  let q1 := 12 * (e / 2 + 1) / (k - 1)
  let q2 := 3 * e / k
  -- Show `(q1 + q2 + 1) * k ≤ 12 * e`, hence `q1 + q2 + 1 ≤ 12 * e / k`!
  suffices hmul : (q1 + q2 + 1) * k ≤ 12 * e by
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  -- Multiply by `(k - 1)`: `(q1 + q2 + 1) * k * (k - 1) ≤ 12 * e * (k - 1)`.
  suffices hmul2 : (q1 + q2 + 1) * k * (k - 1) ≤ 12 * e * (k - 1) by
    exact Nat.le_of_mul_le_mul_right hmul2 (by omega)
  have hleft1 : q1 * k * (k - 1) ≤ (6 * e + 12) * k := by
    calc q1 * k * (k - 1) = (q1 * (k - 1)) * k := by
          rw [Nat.mul_assoc, Nat.mul_comm k (k - 1), ← Nat.mul_assoc]
      _ ≤ (6 * e + 12) * k := Nat.mul_le_mul_right k hq1
  have hleft2 : q2 * k * (k - 1) ≤ 3 * e * (k - 1) :=
    Nat.mul_le_mul_right (k - 1) hq2
  have hdist : (q1 + q2 + 1) * k * (k - 1) =
      q1 * k * (k - 1) + q2 * k * (k - 1) + k * (k - 1) := by
    simp only [Nat.add_mul, Nat.one_mul]
  rw [hdist]
  have h6e : (6 * e + 12) * k = 6 * (e * k) + 12 * k := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hkk : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (by omega)
  have he_k : 12 * e * (k - 1) + 12 * e = 12 * (e * k) := by
    have hk1 : (k - 1) + 1 = k := by omega
    calc 12 * e * (k - 1) + 12 * e = 12 * e * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 12 * e * k := by rw [hk1]
      _ = 12 * (e * k) := Nat.mul_assoc 12 e k
  have h3e_k : 3 * e * (k - 1) + 3 * e = 3 * (e * k) := by
    have hk1 : (k - 1) + 1 = k := by omega
    calc 3 * e * (k - 1) + 3 * e = 3 * e * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 3 * e * k := by rw [hk1]
      _ = 3 * (e * k) := Nat.mul_assoc 3 e k
  have hek_lo : 10 * e ≤ e * k := by
    rw [Nat.mul_comm 10 e]; exact Nat.mul_le_mul_left e hk
  omega

/-- Exact Case-2a algebraic step (`e' ≤ e/2 - 3*e/(2*k) + 1` and `Nat.log2 e' ≥ k - 2`). -/
theorem case2a_step (e k e' : Nat) (hk : k ≥ 10) (he : 2 ^ k ≤ e)
    (he' : 2 * e' ≤ e - 3 * e / k + 2) :
    2 * (12 * e' / (k - 2)) + 3 ≤ 12 * e / k := by
  have hquad : 10 * k + k * k ≤ e := Nat.le_trans (quad_le_pow2 k hk) he
  let q := 12 * e' / (k - 2)
  have hq : q * (k - 2) ≤ 12 * e' := Nat.div_mul_le_self (12 * e') (k - 2)
  suffices hmul : (2 * q + 3) * k ≤ 12 * e by
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  suffices hmul2 : (2 * q + 3) * k * (k - 2) ≤ 12 * e * (k - 2) by
    exact Nat.le_of_mul_le_mul_right hmul2 (by omega)
  have h1 : (2 * q) * k * (k - 2) ≤ 12 * ((2 * e') * k) := by
    calc (2 * q) * k * (k - 2)
        = 2 * (q * (k - 2)) * k := by
          rw [Nat.mul_assoc 2 q k, Nat.mul_assoc 2 (q * k) (k - 2),
              Nat.mul_assoc q k (k - 2), Nat.mul_comm k (k - 2),
              ← Nat.mul_assoc q (k - 2) k, ← Nat.mul_assoc 2 (q * (k - 2)) k]
      _ ≤ 2 * (12 * e') * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hq)
      _ = 12 * ((2 * e') * k) := by
          rw [← Nat.mul_assoc 2 12 e', Nat.mul_comm 2 12, Nat.mul_assoc 12 2 e', Nat.mul_assoc 12 (2 * e') k]
  have hd_lo : (3 * e / k) * k + k > 3 * e := by
    have := Nat.div_add_mod (3 * e) k
    have hmod : (3 * e) % k < k := Nat.mod_lt (3 * e) (by omega)
    rw [Nat.mul_comm] at this
    omega
  have h2e'_k : (2 * e') * k ≤ e * k - 3 * e + 3 * k := by
    have hsub : 2 * e' + 3 * e / k ≤ e + 2 := by
      have : 3 * e / k ≤ e := by
        have h3 : 3 * e ≤ k * e := by
          calc 3 * e ≤ 10 * e := by omega
            _ ≤ k * e := Nat.mul_le_mul_right e hk
        exact Nat.div_le_of_le_mul h3
      omega
    have hmul_sub : (2 * e') * k + (3 * e / k) * k ≤ (e + 2) * k := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k hsub
    have he2 : (e + 2) * k = e * k + 2 * k := Nat.add_mul e 2 k
    omega
  have h12_2e' : 12 * ((2 * e') * k) ≤ 12 * (e * k - 3 * e + 3 * k) :=
    Nat.mul_le_mul_left 12 h2e'_k
  have h12_exp : 12 * (e * k - 3 * e + 3 * k) + 36 * e = 12 * (e * k) + 36 * k := by
    have h3e_le : 3 * e ≤ e * k := by
      calc 3 * e ≤ 10 * e := by omega
        _ = e * 10 := Nat.mul_comm 10 e
        _ ≤ e * k := Nat.mul_le_mul_left e hk
    rw [Nat.mul_add, Nat.mul_sub_left_distrib, ← Nat.mul_assoc 12 3 e, ← Nat.mul_assoc 12 3 k]
    omega
  have he_k2 : 12 * e * (k - 2) + 24 * e = 12 * (e * k) := by
    have hk2 : (k - 2) + 2 = k := by omega
    calc 12 * e * (k - 2) + 24 * e
        = 12 * e * (k - 2) + 12 * e * 2 := by rw [Nat.mul_assoc 12 e 2, Nat.mul_comm e 2, ← Nat.mul_assoc]
      _ = 12 * e * ((k - 2) + 2) := (Nat.mul_add (12 * e) (k - 2) 2).symm
      _ = 12 * e * k := by rw [hk2]
      _ = 12 * (e * k) := Nat.mul_assoc 12 e k
  have hdist : (2 * q + 3) * k * (k - 2) = (2 * q) * k * (k - 2) + 3 * k * (k - 2) := by
    simp only [Nat.add_mul]
  have h3kk : 3 * k * (k - 2) ≤ 3 * (k * k) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left k (by omega))
  rw [hdist]
  omega

/-- Exact Case-2b algebraic step (`e' < 2^(k - 2)`, `k ≥ 10`, `2^k ≤ e`). -/
theorem case2b_step (e k e' : Nat) (hk : k ≥ 10) (he : 2 ^ k ≤ e) (hsmall : e' < 2 ^ (k - 2))
    (hq' : e' < 1024 → q_val ≤ e')
    (hq'_ge : e' ≥ 1024 → q_val ≤ 12 * e' / Nat.log2 e') :
    2 * q_val + 3 ≤ 12 * e / k := by
  have hquad : 10 * k + k * k ≤ e := Nat.le_trans (quad_le_pow2 k hk) he
  by_cases hlt1024 : e' < 1024
  · have hv : q_val ≤ e' := hq' hlt1024
    -- Note `e' < 2^(k-2)` AND `e' < 1024`, so if `k = 10`, `e' < 256` -> `2*q_val + 3 ≤ 513`,
    -- while `12 * e / k ≥ 12 * 1024 / 10 = 1228`!
    -- For general `k ≥ 10`: `2*e' + 3 < 2^(k-1) + 3` and `2^(k-1) ≤ e/2`, while
    -- `12*e/k`: wait, if `k = 100`, `2*1024 + 3 = 2051` and `12 * 2^100 / 100 >> 2051`!
    -- Unified bound: `2 * e' + 3 ≤ 2 * min(1023, 2^(k-2) - 1) + 3` and `(2*e'+3)*k ≤ 12*e`!
    suffices hmul : (2 * q_val + 3) * k ≤ 12 * e by
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    by_cases hk15 : k ≤ 15
    · -- For `10 ≤ k ≤ 15`, `e' < 2^(k-2)` and `2^(k-2) * 4 = 2^k ≤ e`, so `4 * e' < e`.
      -- Wait: `(2*e' + 3)*15 ≤ 30*e' + 45` vs `12*e`; at k=10, e'<256, 20*255+30 = 5130 ≤ 12*1024 = 12288!
      -- Even simpler: for k=10..15, `k ≤ 15` and `e' ≤ 1023`:
      -- At k=10: e'<256 -> (2*255+3)*10 = 5130 ≤ 12*1024 = 12288.
      -- At k=11: e'<512 -> (2*511+3)*11 = 11275 ≤ 12*2048 = 24576.
      -- At k=12: e'<1024 -> (2*1023+3)*12 = 24588 ≤ 12*4096 = 49152.
      -- At k≥12: (2*1023+3)*k ≤ 2050*k; for k=12..15, 2050*k ≤ 12*2^k!
      have h4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
        have hk2 : (k - 2) + 2 = k := by omega
        calc 4 * 2 ^ (k - 2) = 2 ^ (k - 2) * 2 ^ 2 := Nat.mul_comm 4 (2 ^ (k - 2))
          _ = 2 ^ ((k - 2) + 2) := (Nat.pow_add 2 (k - 2) 2).symm
          _ = 2 ^ k := by rw [hk2]
      have h2k_bound : 2 * e' * k + 3 * k ≤ 12 * e := by
        have hcase : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hmul_le : (2 * q_val + 3) * k ≤ 2 * e' * k + 3 * k := by
        rw [Nat.add_mul]
        have : (2 * q_val) * k ≤ (2 * e') * k := Nat.mul_le_mul_right k (by omega)
        omega
      exact Nat.le_trans hmul_le h2k_bound
    · -- For `k ≥ 16`: `2^k ≥ 2^16 = 65536` and `12 * 2^k ≥ 2049 * k` by induction!
      have hk16 : k ≥ 16 := by omega
      have hlin : ∀ m, m ≥ 16 → 2049 * m ≤ 12 * 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 15
          · subst hr; decide
          · have hr16 : r ≥ 16 := by omega
            have h1 := ihr hr16
            have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
      have hbound : 2049 * k ≤ 12 * e := Nat.le_trans (hlin k hk16) (Nat.mul_le_mul_left 12 he)
      have : (2 * q_val + 3) * k ≤ 2049 * k := Nat.mul_le_mul_right k (by omega)
      exact Nat.le_trans this hbound
  · -- `e' ≥ 1024`, so `k' = Nat.log2 e' ≥ 10` and `k' ≤ k - 3`!
    have he'_ge : e' ≥ 1024 := Nat.le_of_not_lt hlt1024
    have hv : q_val ≤ 12 * e' / Nat.log2 e' := hq'_ge he'_ge
    let k' := Nat.log2 e'
    have hk'_ge10 : k' ≥ 10 := log2_ge_of_pow_le e' 10 (by omega)
    have hk'_le : k' ≤ k - 3 := by
      have hk2 : (k - 3) + 1 = k - 2 := by omega
      have hlt : e' < 2 ^ ((k - 3) + 1) := by rwa [hk2]
      exact log2_le_of_lt_pow e' (k - 3) (by omega) hlt
    have he'_lt_pow : e' < 2 ^ (k' + 1) := (log2_bounds e' (by omega)).2
    have hmono : (k - 3) * 2 ^ (k' + 1) ≤ k' * 2 ^ ((k - 3) + 1) :=
      pow2_div_mono k' (k - 3) (by omega) hk'_le
    have hk2 : (k - 3) + 1 = k - 2 := by omega
    rw [hk2] at hmono
    have hq_k' : q_val * k' ≤ 12 * e' :=
      Nat.le_trans (Nat.mul_le_mul_right k' hv) (Nat.div_mul_le_self (12 * e') k')
    have hq_k3 : q_val * (k - 3) ≤ 3 * e := by
      suffices hmul_k' : q_val * (k - 3) * k' ≤ 3 * e * k' by
        exact Nat.le_of_mul_le_mul_right hmul_k' (by omega)
      have h4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
        have hk2' : (k - 2) + 2 = k := by omega
        calc 4 * 2 ^ (k - 2) = 2 ^ (k - 2) * 2 ^ 2 := Nat.mul_comm 4 (2 ^ (k - 2))
          _ = 2 ^ ((k - 2) + 2) := (Nat.pow_add 2 (k - 2) 2).symm
          _ = 2 ^ k := by rw [hk2']
      calc q_val * (k - 3) * k'
          = (q_val * k') * (k - 3) := by
            rw [Nat.mul_assoc, Nat.mul_comm (k - 3) k', ← Nat.mul_assoc]
        _ ≤ (12 * e') * (k - 3) := Nat.mul_le_mul_right (k - 3) hq_k'
        _ ≤ (12 * 2 ^ (k' + 1)) * (k - 3) :=
            Nat.mul_le_mul_right (k - 3) (Nat.mul_le_mul_left 12 (Nat.le_of_lt he'_lt_pow))
        _ = 12 * ((k - 3) * 2 ^ (k' + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1)) (k - 3)]
        _ ≤ 12 * (k' * 2 ^ (k - 2)) := Nat.mul_le_mul_left 12 hmono
        _ = 3 * (4 * 2 ^ (k - 2)) * k' := by
            rw [Nat.mul_comm k' (2 ^ (k - 2)), ← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = 3 * 2 ^ k * k' := by rw [h4]
        _ ≤ 3 * e * k' := Nat.mul_le_mul_right k' (Nat.mul_le_mul_left 3 he)
    suffices hmul : (2 * q_val + 3) * k ≤ 12 * e by
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    suffices hmul2 : (2 * q_val + 3) * k * (k - 3) ≤ 12 * e * (k - 3) by
      exact Nat.le_of_mul_le_mul_right hmul2 (by omega)
    have h2q : (2 * q_val) * k * (k - 3) ≤ 6 * (e * k) := by
      calc (2 * q_val) * k * (k - 3)
          = 2 * (q_val * (k - 3)) * k := by
            rw [Nat.mul_assoc 2 q_val k, Nat.mul_assoc 2 (q_val * k) (k - 3),
                Nat.mul_assoc q_val k (k - 3), Nat.mul_comm k (k - 3),
                ← Nat.mul_assoc q_val (k - 3) k, ← Nat.mul_assoc 2 (q_val * (k - 3)) k]
        _ ≤ 2 * (3 * e) * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hq_k3)
        _ = 6 * (e * k) := by rw [← Nat.mul_assoc 2 3 e, Nat.mul_assoc 6 e k]
    have hdist : (2 * q_val + 3) * k * (k - 3) = (2 * q_val) * k * (k - 3) + 3 * k * (k - 3) := by
      simp only [Nat.add_mul]
    have h3kk : 3 * k * (k - 3) ≤ 3 * (k * k) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left k (by omega))
    have he_k3 : 12 * e * (k - 3) + 36 * e = 12 * (e * k) := by
      have hk3 : (k - 3) + 3 = k := by omega
      calc 12 * e * (k - 3) + 36 * e
          = 12 * e * (k - 3) + 12 * e * 3 := by
            rw [Nat.mul_assoc 12 e 3, Nat.mul_comm e 3, ← Nat.mul_assoc]
        _ = 12 * e * ((k - 3) + 3) := (Nat.mul_add (12 * e) (k - 3) 3).symm
        _ = 12 * e * k := by rw [hk3]
        _ = 12 * (e * k) := Nat.mul_assoc 12 e k
    have hek_lo : 10 * e ≤ e * k := by
      rw [Nat.mul_comm 10 e]; exact Nat.mul_le_mul_left e hk
    rw [hdist]
    omega

/-- Main theorem: exact closed-form `12 * e / log₂ e` bound for the Paul–Tarjan–Celoni /
    Dymond–Tompa two-case recurrence, for all `e ≥ 1024`. -/
theorem pebble_recurrence_bound (q : Nat → Nat)
    (hbase : ∀ e, e < 1024 → q e ≤ e)
    (hrec : ∀ e, e ≥ 1024 →
      (q e ≤ q (e / 2 + 1) + 3 * e / Nat.log2 e + 1) ∨
      (∃ d, 3 * e / Nat.log2 e < d ∧ d ≤ e ∧ q e ≤ 2 * q ((e - d) / 2 + 1) + 3)) :
    ∀ e, e ≥ 1024 → q e ≤ 12 * e / Nat.log2 e := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he1024
    have hk10 : Nat.log2 e ≥ 10 := log2_ge_of_pow_le e 10 (by omega)
    have h2k_le : 2 ^ Nat.log2 e ≤ e := (log2_bounds e (by omega)).1
    rcases hrec e he1024 with hcase1 | ⟨d, hd_gt, hd_le, hcase2⟩
    · have he1_lt : e / 2 + 1 < e := by omega
      have hlog1 : Nat.log2 e - 1 ≤ Nat.log2 (e / 2 + 1) := by
        have h2km1 : 2 ^ (Nat.log2 e - 1) ≤ e / 2 + 1 := by
          have hk1 : (Nat.log2 e - 1) + 1 = Nat.log2 e := by omega
          have hpow : 2 * 2 ^ (Nat.log2 e - 1) = 2 ^ Nat.log2 e := by
            calc 2 * 2 ^ (Nat.log2 e - 1) = 2 ^ (Nat.log2 e - 1) * 2 := Nat.mul_comm _ _
              _ = 2 ^ ((Nat.log2 e - 1) + 1) := (Nat.pow_succ 2 (Nat.log2 e - 1)).symm
              _ = 2 ^ Nat.log2 e := by rw [hk1]
          omega
        exact log2_ge_of_pow_le (e / 2 + 1) (Nat.log2 e - 1) h2km1
      have hq1_le : q (e / 2 + 1) ≤ 12 * (e / 2 + 1) / (Nat.log2 e - 1) := by
        by_cases h1024 : e / 2 + 1 < 1024
        · have hbe := hbase (e / 2 + 1) h1024
          have hk_eq10 : Nat.log2 e = 10 := by
            have hlt2048 : e < 2 ^ (10 + 1) := by omega
            have hle10 := log2_le_of_lt_pow e 10 (by omega) hlt2048
            omega
          have h12 : e / 2 + 1 ≤ 12 * (e / 2 + 1) / (Nat.log2 e - 1) := by
            rw [hk_eq10]; omega
          exact Nat.le_trans hbe h12
        · have hih := ih (e / 2 + 1) he1_lt (Nat.le_of_not_lt h1024)
          exact Nat.le_trans hih (Nat.div_le_div_left hlog1 (by omega))
      exact Nat.le_trans hcase1 (Nat.le_trans (by omega) (case1_step e (Nat.log2 e) hk10 h2k_le))
    · have he'_lt : (e - d) / 2 + 1 < e := by omega
      have h2e' : 2 * ((e - d) / 2 + 1) ≤ e - 3 * e / Nat.log2 e + 2 := by omega
      by_cases hsmall : (e - d) / 2 + 1 < 2 ^ (Nat.log2 e - 2)
      · have hq'_base : (e - d) / 2 + 1 < 1024 → q ((e - d) / 2 + 1) ≤ (e - d) / 2 + 1 := hbase _
        have hq'_ge : (e - d) / 2 + 1 ≥ 1024 → q ((e - d) / 2 + 1) ≤ 12 * ((e - d) / 2 + 1) / Nat.log2 ((e - d) / 2 + 1) := ih _ he'_lt
        exact Nat.le_trans hcase2 (case2b_step e (Nat.log2 e) ((e - d) / 2 + 1) hk10 h2k_le hsmall hq'_base hq'_ge)
      · have hge2 : 2 ^ (Nat.log2 e - 2) ≤ (e - d) / 2 + 1 := Nat.le_of_not_lt hsmall
        have hlog' : Nat.log2 e - 2 ≤ Nat.log2 ((e - d) / 2 + 1) := log2_ge_of_pow_le _ (Nat.log2 e - 2) hge2
        have hq'_le : q ((e - d) / 2 + 1) ≤ 12 * ((e - d) / 2 + 1) / (Nat.log2 e - 2) := by
          by_cases h1024 : (e - d) / 2 + 1 < 1024
          · have hbe := hbase _ h1024
            have hk11 : Nat.log2 e ≤ 11 := by
              apply Classical.byContradiction
              intro hgt11
              have hk12 : Nat.log2 e ≥ 12 := by omega
              have : 2 ^ 10 ≤ 2 ^ (Nat.log2 e - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have h12 : (e - d) / 2 + 1 ≤ 12 * ((e - d) / 2 + 1) / (Nat.log2 e - 2) := by
              exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
                calc ((e - d) / 2 + 1) * (Nat.log2 e - 2) ≤ ((e - d) / 2 + 1) * 9 := Nat.mul_le_mul_left _ (by omega)
                  _ ≤ 12 * ((e - d) / 2 + 1) := by omega)
            exact Nat.le_trans hbe h12
          · have hih := ih _ he'_lt (Nat.le_of_not_lt h1024)
            exact Nat.le_trans hih (Nat.div_le_div_left hlog' (by omega))
        exact Nat.le_trans hcase2 (Nat.le_trans (by omega) (case2a_step e (Nat.log2 e) ((e - d) / 2 + 1) hk10 h2k_le h2e'))

end RecurrenceSolution

end DymondTompaPebbleRecurrence
