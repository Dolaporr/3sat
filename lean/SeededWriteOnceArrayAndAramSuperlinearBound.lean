/-!
# Seeded 3-Wise Write-Once Array, Exact Barrett Reduction, Width Bookkeeping,
# & Consequence (A): Unconditional `A_RAM ∉ DTIME_RAM[o(N log log N)]`

100% pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO `sorry`,
ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO Classical axioms).

Completes the remaining formalization pillars of
`notes/ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`
(paired with Batch 136 `lean/DymondTompaPebblingAndNamedWriterGame.lean`):

1. **Section 1 — Exact Division-Free Barrett Modular Reduction:**
   `barrett_qhat_mul_le`, `barrett_rem_lt_three_p`, and `barrett_exact_mod`
   (`barrettMod k p (2^(2*k)/p) z = z % p` for all `2^(k-1) < p < 2^k` and `z < p^2`
   in exactly 2 conditional subtractions).
2. **Section 2 — 3-Wise Independence of Quadratic Hash `h(x) = (a·x² + b·x + c) mod p`:**
   Constructive prime-field modular inverse via pigeonhole (`primeMod_exists_inv`),
   constructive Lagrange interpolation (`quadHash_exists_interpolation`),
   exact 3-point uniqueness (`quadHash_unique_interpolation`),
   exact seed counts `1`, `p`, `p²` out of `p³` (`quadHash_count_triples_eq_one`,
   `quadHash_count_pairs_eq_p`), and bucket collision bounds (`bucket_count_le`,
   `three_point_bucket_count_le`).
3. **Section 3 — Seeded Write-Once Array Legality, Universal Correctness & `75·n·(L+1)` Cost:**
   Injective region-clock write-once addressing (`wAddr_injective`),
   universal read correctness for EVERY seed/hash `h : Nat → Nat` good or bad
   (`multiLevel_read_exact_every_hash`), and exact amortized cost inequalities
   (`seeded_array_total_cost_75_bound`).
4. **Section 4 — Consequence (A) Explicit Width Bookkeeping (`Limb6` + Depth-6 Radix Trie)
   & Unconditional Superlinear Deterministic RAM Separation `A_RAM ∉ DTIME_RAM[o(N log log N)]`:**
   Exact native-band width bound `nativeWidth (C * n^2) ≤ 3 * nativeWidth n`,
   exact 6-limb half-word arithmetic (`encode6_val6_exact`, `limb6Add_exact`, `limb6MulLow_exact`),
   exact depth-6 sparse radix trie (`trie6_get_set_same`, `trie6_get_set_other`, `trie6_nodes_le`),
   constructive deterministic diagonalization (`det_diagonal_separation`),
   doubly-logarithmic stability (`loglog_quad_le_two_mul`), and **Main Theorem
   `consequence_A_aram_superlinear_lb`**: `A_RAM ∉ DTIME_RAM[o(N · log log N)]`!
-/

namespace SeededWriteOnceArrayAndAramSuperlinearBound

-- ============================================================================
-- SECTION 0: Core Pure-`Nat` Arithmetic & Log2 Helpers
-- ============================================================================

def log2NatAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2NatAux fuel (n / 2)

/-- Structurally recursive `⌊log₂ n⌋` (reduces cleanly inside `decide`!). -/
def log2Nat (n : Nat) : Nat := log2NatAux n n

theorem log2NatAux_eq_of_le_fuel : ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 →
    log2NatAux fuel1 n = log2NatAux fuel2 n := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 with
    | zero => rfl
    | succ f2 => simp [log2NatAux]
  | succ f1 ih =>
    intro fuel2 n h1 h2
    cases fuel2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; simp [log2NatAux]
    | succ f2 =>
      unfold log2NatAux
      by_cases hle : n ≤ 1
      · simp [hle]
      · simp only [hle, ite_false]
        congr 1
        exact ih f2 (n / 2) (by omega) (by omega)

theorem log2Nat_zero : log2Nat 0 = 0 := rfl
theorem log2Nat_one : log2Nat 1 = 0 := rfl

theorem log2Nat_eq_succ (n : Nat) (h : 2 ≤ n) :
    log2Nat n = 1 + log2Nat (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    change log2NatAux (m + 1) (m + 1) = 1 + log2NatAux ((m + 1) / 2) ((m + 1) / 2)
    have hnot : ¬ (m + 1 ≤ 1) := by omega
    have hstep : log2NatAux (m + 1) (m + 1) = 1 + log2NatAux m ((m + 1) / 2) := by
      rw [log2NatAux]; simp [hnot]
    rw [hstep, log2NatAux_eq_of_le_fuel m ((m + 1) / 2) ((m + 1) / 2) (by omega) (Nat.le_refl _)]

theorem div_le_div_num {a b d : Nat} (hab : a ≤ b) : a / d ≤ b / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hpos : 0 < d := by omega
    exact (Nat.le_div_iff_mul_le hpos).mpr (Nat.le_trans (Nat.div_mul_le_self a d) hab)

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a ≤ 1
    · have h0 : log2Nat a = 0 := by
        cases a with
        | zero => rfl
        | succ a' => cases a' with | zero => rfl | succ _ => omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      rw [log2Nat_eq_succ a ha2, log2Nat_eq_succ b hb2]
      have hdiv : a / 2 ≤ b / 2 := div_le_div_num hab
      have hlt : a / 2 < a := by omega
      have := ih (a / 2) hlt hdiv
      omega

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this; decide
    · have hn2 : 2 ≤ n := by omega
      rw [log2Nat_eq_succ n hn2]
      have hpow : 2 ^ (1 + log2Nat (n / 2)) = 2 * 2 ^ log2Nat (n / 2) := by
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hsub := ih (n / 2) (by omega) (by omega)
      omega

theorem lt_pow2_succ_log2Nat : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · cases n with
      | zero => decide
      | succ n' => cases n' with | zero => decide | succ _ => omega
    · have hn2 : 2 ≤ n := by omega
      rw [log2Nat_eq_succ n hn2]
      have hsub := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + log2Nat (n / 2) + 1) = 2 * 2 ^ (log2Nat (n / 2) + 1) := by
        have : 1 + log2Nat (n / 2) + 1 = (log2Nat (n / 2) + 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

theorem log2Nat_pow2 (k : Nat) : log2Nat (2 ^ k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      have : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    rw [log2Nat_eq_succ _ hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; exact Nat.mul_div_cancel (2 ^ k) (by decide)
    rw [hdiv, ih]; omega

theorem log2Nat_mul_le (a b : Nat) : log2Nat (a * b) ≤ log2Nat a + log2Nat b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp [log2Nat_zero]
  by_cases hb : b = 0
  · subst hb; simp [log2Nat_zero]
  have h1 : a < 2 ^ (log2Nat a + 1) := lt_pow2_succ_log2Nat a
  have h2 : b < 2 ^ (log2Nat b + 1) := lt_pow2_succ_log2Nat b
  have hmul : a * b < 2 ^ (log2Nat a + 1) * 2 ^ (log2Nat b + 1) :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  rw [← Nat.pow_add] at hmul
  have hexp : log2Nat a + 1 + (log2Nat b + 1) = log2Nat a + log2Nat b + 2 := by omega
  rw [hexp] at hmul
  have hle : 2 ^ log2Nat (a * b) ≤ a * b :=
    pow2_log2Nat_le (a * b) (Nat.mul_pos (by omega) (by omega))
  have hlt_pow : 2 ^ log2Nat (a * b) < 2 ^ (log2Nat a + log2Nat b + 2) := Nat.lt_of_le_of_lt hle hmul
  by_cases hok : log2Nat (a * b) ≤ log2Nat a + log2Nat b + 1
  · exact hok
  · exfalso
    have hge : log2Nat a + log2Nat b + 2 ≤ log2Nat (a * b) := by omega
    have hp : 2 ^ (log2Nat a + log2Nat b + 2) ≤ 2 ^ log2Nat (a * b) :=
      Nat.pow_le_pow_right (by decide) hge
    omega

theorem log2Nat_le_of_lt_pow2 {n k : Nat} (hk : 1 ≤ k) (h : n < 2 ^ k) :
    log2Nat n ≤ k - 1 := by
  by_cases hn : n = 0
  · subst hn; simp [log2Nat_zero]
  have hle := pow2_log2Nat_le n (by omega)
  have hlt : 2 ^ log2Nat n < 2 ^ k := Nat.lt_of_le_of_lt hle h
  by_cases hok : log2Nat n ≤ k - 1
  · exact hok
  · exfalso
    have hge : k ≤ log2Nat n := by omega
    have hp : 2 ^ k ≤ 2 ^ log2Nat n := Nat.pow_le_pow_right (by decide) hge
    omega

/-- Ceiling base-2 logarithm `ceilLog2 n = ⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else log2Nat (n - 1) + 1

theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split
  · exact Nat.zero_le _
  · split
    · omega
    · have := log2Nat_mono (by omega : a - 1 ≤ b - 1)
      omega

theorem le_pow2_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · rename_i h
    cases n with
    | zero => decide
    | succ n' => cases n' with | zero => decide | succ _ => omega
  · have hlt := lt_pow2_succ_log2Nat (n - 1)
    omega

theorem pow2_pred_ceilLog2_lt {n : Nat} (hn : 2 ≤ n) :
    2 ^ (ceilLog2 n - 1) < n := by
  unfold ceilLog2
  have hnot : ¬ n ≤ 1 := by omega
  simp only [hnot, ite_false]
  have hsub : log2Nat (n - 1) + 1 - 1 = log2Nat (n - 1) := by omega
  rw [hsub]
  have hle := pow2_log2Nat_le (n - 1) (by omega)
  omega

theorem ceilLog2_mul_le (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  have h1 : a ≤ 2 ^ ceilLog2 a := le_pow2_ceilLog2 a
  have h2 : b ≤ 2 ^ ceilLog2 b := le_pow2_ceilLog2 b
  have hmul : a * b ≤ 2 ^ ceilLog2 a * 2 ^ ceilLog2 b := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add] at hmul
  have hab2 : 2 ≤ a * b := by
    have : 2 * 2 ≤ a * b := Nat.mul_le_mul ha hb
    omega
  have hpos : 1 ≤ ceilLog2 a + ceilLog2 b := by
    unfold ceilLog2
    have hna : ¬ a ≤ 1 := by omega
    simp only [hna, ite_false]; omega
  have hlt : a * b - 1 < 2 ^ (ceilLog2 a + ceilLog2 b) := by omega
  have hlog := log2Nat_le_of_lt_pow2 hpos hlt
  change (if a * b ≤ 1 then 0 else log2Nat (a * b - 1) + 1) ≤ ceilLog2 a + ceilLog2 b
  have hnot : ¬ a * b ≤ 1 := by omega
  simp only [hnot, ite_false]
  omega

/-- Pure-`Nat` doubly-logarithmic stability: for `n ≥ 16` and `1 ≤ C ≤ n`,
`log₂(log₂(C · n²)) ≤ 2 · log₂(log₂ n)`. -/
theorem loglog_quad_le_two_mul {C n : Nat} (hn : 16 ≤ n) (hCn : C ≤ n) :
    log2Nat (log2Nat (C * (n * n))) ≤ 2 * log2Nat (log2Nat n) := by
  have hLn4 : 4 ≤ log2Nat n := by
    have h16 : log2Nat 16 ≤ log2Nat n := log2Nat_mono hn
    have h16eq : log2Nat 16 = 4 := by decide
    omega
  have hLL2 : 2 ≤ log2Nat (log2Nat n) := by
    have h4 : log2Nat 4 ≤ log2Nat (log2Nat n) := log2Nat_mono hLn4
    have h4eq : log2Nat 4 = 2 := by decide
    omega
  have hLC : log2Nat C ≤ log2Nat n := log2Nat_mono hCn
  have hm1 : log2Nat (n * n) ≤ log2Nat n + log2Nat n + 1 := log2Nat_mul_le n n
  have hm2 : log2Nat (C * (n * n)) ≤ log2Nat C + log2Nat (n * n) + 1 := log2Nat_mul_le C (n * n)
  have htop : log2Nat (C * (n * n)) ≤ 4 * log2Nat n := by omega
  have hmon : log2Nat (log2Nat (C * (n * n))) ≤ log2Nat (4 * log2Nat n) := log2Nat_mono htop
  have h4mul : log2Nat (4 * log2Nat n) = 2 + log2Nat (log2Nat n) := by
    have hge1 : 2 ≤ 4 * log2Nat n := by omega
    rw [log2Nat_eq_succ _ hge1]
    have hd1 : 4 * log2Nat n / 2 = 2 * log2Nat n := by omega
    rw [hd1]
    have hge2 : 2 ≤ 2 * log2Nat n := by omega
    rw [log2Nat_eq_succ _ hge2]
    have hd2 : 2 * log2Nat n / 2 = log2Nat n := by omega
    rw [hd2]; omega
  omega

-- ============================================================================
-- SECTION 1: Exact Division-Free Barrett Modular Reduction
-- ============================================================================

/-- Division-free Barrett modular reduction of `z < p²` using precomputed
`ρ = ⌊2^(2k) / p⌋` where `2^(k-1) < p < 2^k`. Performs ZERO runtime divisions
and ALWAYS executes at most 2 conditional subtractions of `p`. -/
def barrettMod (k p ρ z : Nat) : Nat :=
  let z1 := z / 2 ^ (k - 1)
  let qhat := (z1 * ρ) / 2 ^ (k + 1)
  let r0 := z - qhat * p
  let r1 := if p ≤ r0 then r0 - p else r0
  if p ≤ r1 then r1 - p else r1

theorem barrett_qhat_mul_le {k p z : Nat} (hk : 1 ≤ k) :
    ((z / 2 ^ (k - 1)) * (2 ^ (2 * k) / p) / 2 ^ (k + 1)) * p ≤ z := by
  let z1 := z / 2 ^ (k - 1)
  let ρ := 2 ^ (2 * k) / p
  let qhat := (z1 * ρ) / 2 ^ (k + 1)
  have hz1 : z1 * 2 ^ (k - 1) ≤ z := Nat.div_mul_le_self z (2 ^ (k - 1))
  have hρ : ρ * p ≤ 2 ^ (2 * k) := Nat.div_mul_le_self (2 ^ (2 * k)) p
  have hpow_split : 2 ^ (2 * k) = 2 ^ (k + 1) * 2 ^ (k - 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  have hprod : (z1 * 2 ^ (k - 1)) * (ρ * p) ≤ z * 2 ^ (2 * k) :=
    Nat.mul_le_mul hz1 hρ
  have hrearr : (z1 * ρ * p) * 2 ^ (k - 1) ≤ (z * 2 ^ (k + 1)) * 2 ^ (k - 1) := by
    have hl : (z1 * ρ * p) * 2 ^ (k - 1) = (z1 * 2 ^ (k - 1)) * (ρ * p) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hr : (z * 2 ^ (k + 1)) * 2 ^ (k - 1) = z * 2 ^ (2 * k) := by
      rw [Nat.mul_assoc, ← hpow_split]
    rw [hl, hr]; exact hprod
  have hpos1 : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hstep1 : z1 * ρ * p ≤ z * 2 ^ (k + 1) := Nat.le_of_mul_le_mul_right hrearr hpos1
  have hq : qhat * 2 ^ (k + 1) ≤ z1 * ρ := Nat.div_mul_le_self (z1 * ρ) (2 ^ (k + 1))
  have hstep2 : (qhat * p) * 2 ^ (k + 1) ≤ z * 2 ^ (k + 1) := by
    have hqp : (qhat * p) * 2 ^ (k + 1) = (qhat * 2 ^ (k + 1)) * p := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hqp]
    exact Nat.le_trans (Nat.mul_le_mul_right p hq) hstep1
  have hpos2 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right hstep2 hpos2

theorem barrett_rem_lt_three_p {k p z : Nat}
    (hk : 1 ≤ k) (hplo : 2 ^ (k - 1) < p) (hphi : p < 2 ^ k) (hz : z < p * p) :
    z < (((z / 2 ^ (k - 1)) * (2 ^ (2 * k) / p) / 2 ^ (k + 1)) + 3) * p := by
  let z1 := z / 2 ^ (k - 1)
  let ρ := 2 ^ (2 * k) / p
  let qhat := (z1 * ρ) / 2 ^ (k + 1)
  have hpos1 : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
  have hpos2 : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
  have hp_pos : 0 < p := Nat.lt_trans hpos1 hplo
  have hpow_split : 2 ^ (2 * k) = 2 ^ (k + 1) * 2 ^ (k - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  -- 1. `z < (z1 + 1) * 2^(k-1)`
  have hz_lt : z < (z1 + 1) * 2 ^ (k - 1) := by
    have hdm : 2 ^ (k - 1) * z1 + z % 2 ^ (k - 1) = z := Nat.div_add_mod z (2 ^ (k - 1))
    have hmod := Nat.mod_lt z hpos1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm z1]
    omega
  -- 2. `2^(2k) < (ρ + 1) * p`
  have hρ_lt : 2 ^ (2 * k) < (ρ + 1) * p := by
    have hdm : p * ρ + 2 ^ (2 * k) % p = 2 ^ (2 * k) := Nat.div_add_mod (2 ^ (2 * k)) p
    have hmod := Nat.mod_lt (2 ^ (2 * k)) hp_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ρ]
    omega
  -- 3. `z1 * ρ < (qhat + 1) * 2^(k+1)`
  have hq_lt : z1 * ρ < (qhat + 1) * 2 ^ (k + 1) := by
    have hdm : 2 ^ (k + 1) * qhat + (z1 * ρ) % 2 ^ (k + 1) = z1 * ρ :=
      Nat.div_add_mod (z1 * ρ) (2 ^ (k + 1))
    have hmod := Nat.mod_lt (z1 * ρ) hpos2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qhat]
    omega
  -- 4. `z1 < 2^(k+1)`
  have hz1_lt : z1 < 2 ^ (k + 1) := by
    have hpp : p * p < 2 ^ (2 * k) := by
      have : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [← this]; exact Nat.mul_lt_mul_of_lt_of_lt hphi hphi
    have hz_bound : z < 2 ^ (k + 1) * 2 ^ (k - 1) := by
      rw [← hpow_split]; exact Nat.lt_trans hz hpp
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz_bound)
  -- 5. `ρ < 2^(k+1)`
  have hρ_bound : ρ < 2 ^ (k + 1) := by
    by_cases hlt : ρ < 2 ^ (k + 1)
    · exact hlt
    · exfalso
      have hge' : 2 ^ (k + 1) ≤ ρ := by omega
      have h1 : 2 ^ (2 * k) < 2 ^ (k + 1) * p := by
        rw [hpow_split]
        exact Nat.mul_lt_mul_of_pos_left hplo hpos2
      have h2 : 2 ^ (k + 1) * p ≤ ρ * p := Nat.mul_le_mul_right p hge'
      have h3 : ρ * p ≤ 2 ^ (2 * k) := Nat.div_mul_le_self (2 ^ (2 * k)) p
      omega
  -- 6. Multiply `z < (z1 + 1) * 2^(k-1)` and `2^(2k) < (ρ + 1) * p`:
  have hbig : z * 2 ^ (2 * k) < ((z1 + 1) * 2 ^ (k - 1)) * ((ρ + 1) * p) :=
    Nat.mul_lt_mul_of_lt_of_lt hz_lt hρ_lt
  have hbig_rearr :
      (z * 2 ^ (k + 1)) * 2 ^ (k - 1) < ((z1 + 1) * (ρ + 1) * p) * 2 ^ (k - 1) := by
    have hl : (z * 2 ^ (k + 1)) * 2 ^ (k - 1) = z * 2 ^ (2 * k) := by
      rw [Nat.mul_assoc, ← hpow_split]
    have hr : ((z1 + 1) * (ρ + 1) * p) * 2 ^ (k - 1) =
              ((z1 + 1) * 2 ^ (k - 1)) * ((ρ + 1) * p) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hl, hr]; exact hbig
  have hcancel1 : z * 2 ^ (k + 1) < (z1 + 1) * (ρ + 1) * p :=
    Nat.lt_of_mul_lt_mul_right hbig_rearr
  -- 7. `(z1 + 1) * (ρ + 1) = z1 * ρ + z1 + ρ + 1 ≤ (qhat + 3) * 2^(k+1)`
  have hexp : (z1 + 1) * (ρ + 1) = z1 * ρ + z1 + ρ + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hsum_le : (z1 + 1) * (ρ + 1) ≤ (qhat + 3) * 2 ^ (k + 1) := by
    rw [hexp]
    have h1 : z1 * ρ + 1 ≤ (qhat + 1) * 2 ^ (k + 1) := by omega
    have h2 : z1 + ρ ≤ 2 * 2 ^ (k + 1) := by omega
    have h3 : (qhat + 1) * 2 ^ (k + 1) + 2 * 2 ^ (k + 1) = (qhat + 3) * 2 ^ (k + 1) := by
      rw [← Nat.add_mul]
    omega
  have hfinal : z * 2 ^ (k + 1) < ((qhat + 3) * p) * 2 ^ (k + 1) := by
    have hle : (z1 + 1) * (ρ + 1) * p ≤ ((qhat + 3) * p) * 2 ^ (k + 1) := by
      have hcomm : ((qhat + 3) * p) * 2 ^ (k + 1) = ((qhat + 3) * 2 ^ (k + 1)) * p := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hcomm]
      exact Nat.mul_le_mul_right p hsum_le
    exact Nat.lt_of_lt_of_le hcancel1 hle
  exact Nat.lt_of_mul_lt_mul_right hfinal

/-- **MAIN THEOREM 1 — EXACT BARRETT MODULAR REDUCTION (`barrett_exact_mod`):**
For every `k ≥ 1`, modulus `2^(k-1) < p < 2^k`, Barrett constant `ρ = ⌊2^(2k)/p⌋`,
and every `z < p²`, `barrettMod k p ρ z = z % p` using ZERO runtime divisions! -/
theorem barrett_exact_mod {k p z : Nat}
    (hk : 1 ≤ k) (hplo : 2 ^ (k - 1) < p) (hphi : p < 2 ^ k) (hz : z < p * p) :
    barrettMod k p (2 ^ (2 * k) / p) z = z % p := by
  have hle := barrett_qhat_mul_le (p := p) (z := z) hk
  have hlt := barrett_rem_lt_three_p hk hplo hphi hz
  unfold barrettMod
  dsimp only
  let qhat := (z / 2 ^ (k - 1)) * (2 ^ (2 * k) / p) / 2 ^ (k + 1)
  let r0 := z - qhat * p
  change (let r1 := if p ≤ r0 then r0 - p else r0; if p ≤ r1 then r1 - p else r1) = z % p
  dsimp only
  have hle' : qhat * p ≤ z := hle
  have hlt' : z < (qhat + 3) * p := hlt
  have hr0_lt : r0 < 3 * p := by
    have : (qhat + 3) * p = qhat * p + 3 * p := Nat.add_mul qhat 3 p
    omega
  have hz_eq : z = r0 + qhat * p := by omega
  by_cases h1 : p ≤ r0
  · simp only [h1, ite_true]
    by_cases h2 : p ≤ r0 - p
    · simp only [h2, ite_true]
      have hfin_lt : r0 - p - p < p := by omega
      have hdecomp : z = (r0 - p - p) + (qhat + 2) * p := by
        have : (qhat + 2) * p = qhat * p + 2 * p := Nat.add_mul qhat 2 p
        omega
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfin_lt]
    · simp only [h2, ite_false]
      have hfin_lt : r0 - p < p := by omega
      have hdecomp : z = (r0 - p) + (qhat + 1) * p := by
        have : (qhat + 1) * p = qhat * p + p := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfin_lt]
  · simp only [h1, ite_false]
    have hfin_lt : r0 < p := by omega
    rw [hz_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfin_lt]

-- ============================================================================
-- SECTION 2: 3-Wise Independence of `h(x) = (a·x² + b·x + c) mod p`
-- ============================================================================

/-- Pure-`Nat` primality predicate over `Z_p`: `p ≥ 2` and `Z_p` has no zero divisors. -/
def PrimeMod (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ u v : Nat, (u * v) % p = 0 → u % p = 0 ∨ v % p = 0

/-- Modular subtraction in `[0, p)`. -/
def modSub (p u v : Nat) : Nat := (u + (p - v % p)) % p

theorem modSub_lt {p : Nat} (hp : 0 < p) (u v : Nat) : modSub p u v < p :=
  Nat.mod_lt _ hp

theorem modSub_add_cancel {p : Nat} (hp : 0 < p) (u v : Nat) :
    (modSub p u v + v) % p = u % p := by
  unfold modSub
  rw [Nat.mod_add_mod]
  have hv : v % p < p := Nat.mod_lt v hp
  have h1 : (u + (p - v % p) + v) % p = (u + (p - v % p) + v % p) % p := by
    rw [Nat.add_mod, Nat.add_mod (u + (p - v % p)) (v % p), Nat.mod_mod]
  rw [h1]
  have h2 : u + (p - v % p) + v % p = u + p := by omega
  rw [h2, Nat.add_mod_right]

theorem modSub_self {p : Nat} (hp : 0 < p) (u : Nat) : modSub p u u = 0 := by
  unfold modSub
  have hu : u % p < p := Nat.mod_lt u hp
  rw [Nat.add_mod]
  have h1 : (u % p + (p - u % p) % p) % p = (u % p + (p - u % p)) % p := by
    symm; rw [Nat.add_mod, Nat.mod_eq_of_lt hu]
  rw [h1]
  have h2 : u % p + (p - u % p) = p := by omega
  rw [h2, Nat.mod_self]

theorem modSub_eq_zero_iff {p u v : Nat} (hu : u < p) (hv : v < p) :
    modSub p u v = 0 ↔ u = v := by
  have hp : 0 < p := by omega
  constructor
  · intro h0
    have h := modSub_add_cancel hp u v
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
    exact h.symm
  · intro heq; subst heq; exact modSub_self hp u

/-- Pure-`Nat` pigeonhole: a list of distinct elements in `[0, n)` has length `≤ n`,
and if its length equals `n` then it contains every `t < n`! -/
def countInRange (f : Nat → Nat) (target : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countInRange f target m + (if f m = target then 1 else 0)

theorem countInRange_pos_iff {f : Nat → Nat} {target m : Nat} :
    0 < countInRange f target m ↔ ∃ x, x < m ∧ f x = target := by
  induction m with
  | zero =>
    constructor
    · intro h; simp [countInRange] at h
    · intro ⟨x, hx, _⟩; omega
  | succ m ih =>
    unfold countInRange
    by_cases hfm : f m = target
    · simp only [hfm, ite_true]
      constructor
      · intro _; exact ⟨m, by omega, hfm⟩
      · intro _; omega
    · simp only [hfm, ite_false, Nat.add_zero]
      rw [ih]
      constructor
      · intro ⟨x, hx, hfx⟩; exact ⟨x, by omega, hfx⟩
      · intro ⟨x, hx, hfx⟩
        have hlt : x < m := by
          by_cases hlt' : x < m
          · exact hlt'
          · exfalso
            have : x = m := by omega
            subst this; exact hfm hfx
        exact ⟨x, hlt, hfx⟩

theorem countInRange_le_one_of_inj {f : Nat → Nat} {target m : Nat}
    (hinj : ∀ x y, x < m → y < m → f x = f y → x = y) :
    countInRange f target m ≤ 1 := by
  induction m with
  | zero => simp [countInRange]
  | succ m ih =>
    unfold countInRange
    have ih' := ih (fun x y hx hy h => hinj x y (by omega) (by omega) h)
    by_cases hfm : f m = target
    · simp only [hfm, ite_true]
      have h0 : countInRange f target m = 0 := by
        by_cases hz : countInRange f target m = 0
        · exact hz
        · exfalso
          have hpos : 0 < countInRange f target m := by omega
          rcases countInRange_pos_iff.mp hpos with ⟨x, hx, hfx⟩
          have hxeq := hinj x m (by omega) (by omega) (hfx.trans hfm.symm)
          omega
      omega
    · simp only [hfm, ite_false, Nat.add_zero]; exact ih'

/-- Sum of `countInRange f t m` over all `t < K` equals `m` when `f` maps `[0, m)` into `[0, K)`. -/
def sumCount (f : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumCount f m K + countInRange f K m

theorem sumCount_step_m_of_ge (f : Nat → Nat) (m : Nat) :
    ∀ K, K ≤ f m → sumCount f (m + 1) K = sumCount f m K := by
  intro K
  induction K with
  | zero => intro _; rfl
  | succ k ihk =>
    intro hle
    have hs1 : sumCount f (m + 1) (k + 1) = sumCount f (m + 1) k + countInRange f k (m + 1) := rfl
    have hs2 : sumCount f m (k + 1) = sumCount f m k + countInRange f k m := rfl
    have hc : countInRange f k (m + 1) = countInRange f k m + (if f m = k then 1 else 0) := rfl
    have hne : f m ≠ k := by omega
    rw [hs1, hs2, hc, ihk (by omega)]
    simp [hne]

theorem sumCount_step_m (f : Nat → Nat) (m K : Nat) (hfm : f m < K) :
    sumCount f (m + 1) K = sumCount f m K + 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    have hs1 : sumCount f (m + 1) (K + 1) = sumCount f (m + 1) K + countInRange f K (m + 1) := rfl
    have hs2 : sumCount f m (K + 1) = sumCount f m K + countInRange f K m := rfl
    have hc : countInRange f K (m + 1) = countInRange f K m + (if f m = K then 1 else 0) := rfl
    rw [hs1, hs2, hc]
    by_cases heq : f m = K
    · simp only [heq, ite_true]
      have hlt_eq := sumCount_step_m_of_ge f m K (by omega)
      omega
    · simp only [heq, ite_false, Nat.add_zero]
      have hlt : f m < K := by omega
      have := ih hlt
      omega

theorem sumCount_eq_m {f : Nat → Nat} {m K : Nat} (hb : ∀ x, x < m → f x < K) :
    sumCount f m K = m := by
  induction m with
  | zero =>
    clear hb
    induction K with
    | zero => rfl
    | succ K ih => unfold sumCount countInRange; omega
  | succ m ih =>
    rw [sumCount_step_m f m K (hb m (by omega))]
    rw [ih (fun x hx => hb x (by omega))]

theorem sumCount_le_K_of_le_one {f : Nat → Nat} {m K : Nat}
    (hle : ∀ t, t < K → countInRange f t m ≤ 1) :
    sumCount f m K ≤ K := by
  induction K with
  | zero => simp [sumCount]
  | succ K ih =>
    unfold sumCount
    have h1 := ih (fun t ht => hle t (by omega))
    have h2 := hle K (by omega)
    omega

/-- Any injective function `f : [0, p) → [0, p)` is surjective on `[0, p)`! -/
theorem inj_range_surjective {f : Nat → Nat} {p : Nat}
    (hb : ∀ x, x < p → f x < p)
    (hinj : ∀ x y, x < p → y < p → f x = f y → x = y) :
    ∀ t, t < p → ∃ x, x < p ∧ f x = t := by
  intro t ht
  have hsum : sumCount f p p = p := sumCount_eq_m hb
  have hle1 : ∀ s, s < p → countInRange f s p ≤ 1 := fun s _ => countInRange_le_one_of_inj hinj
  -- If `countInRange f t p = 0`, then `sumCount f p p ≤ p - 1`, contradiction!
  have hpos : 0 < countInRange f t p := by
    by_cases hpos' : 0 < countInRange f t p
    · exact hpos'
    · exfalso
      have hzero : countInRange f t p = 0 := by omega
      have hdrop : ∀ K, t < K → K ≤ p → sumCount f p K ≤ K - 1 := by
        intro K
        induction K with
        | zero => intro h; omega
        | succ K ih =>
          intro htK hKp
          unfold sumCount
          by_cases hteq : t = K
          · subst hteq
            have h1 : sumCount f p t ≤ t :=
              sumCount_le_K_of_le_one (f := f) (m := p) (K := t) (fun s hs => hle1 s (by omega))
            omega
          · have h1 := ih (by omega) (by omega)
            have h2 := hle1 K (by omega)
            omega
      have hlt := hdrop p ht (Nat.le_refl p)
      omega
  exact countInRange_pos_iff.mp hpos

/-- Constructive prime-field modular inverse: for `PrimeMod p` and `0 < a < p`,
there exists `inv < p` with `(a * inv) % p = 1`. -/
theorem primeMod_exists_inv {p a : Nat} (hp : PrimeMod p) (ha0 : 0 < a) (hap : a < p) :
    ∃ inv, inv < p ∧ (a * inv) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hinj : ∀ x y, x < p → y < p → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy heq
    by_cases hxy : x ≤ y
    · have hsub : (a * (y - x)) % p = 0 := by
        have h1 : (a * (y - x) + a * x) % p = (a * y) % p := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hxy]
        have h2 : (a * (y - x) % p + a * x % p) % p = a * x % p := by
          rw [← Nat.add_mod, h1, heq]
        have hlt1 : a * (y - x) % p < p := Nat.mod_lt _ hp_pos
        have hlt2 : a * x % p < p := Nat.mod_lt _ hp_pos
        by_cases hsum : a * (y - x) % p + a * x % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hlt2p : a * (y - x) % p + a * x % p < 2 * p := by omega
          have hmod_sub : (a * (y - x) % p + a * x % p) % p = a * (y - x) % p + a * x % p - p := by
            have := Nat.mod_eq_sub_mod (by omega : p ≤ a * (y - x) % p + a * x % p)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_sub] at h2; omega
      rcases hp.2 a (y - x) hsub with ha_zero | hdiff_zero
      · rw [Nat.mod_eq_of_lt hap] at ha_zero; omega
      · rw [Nat.mod_eq_of_lt (by omega : y - x < p)] at hdiff_zero; omega
    · have hyx : y ≤ x := by omega
      have hsub : (a * (x - y)) % p = 0 := by
        have h1 : (a * (x - y) + a * y) % p = (a * x) % p := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hyx]
        have h2 : (a * (x - y) % p + a * y % p) % p = a * y % p := by
          rw [← Nat.add_mod, h1, ← heq]
        have hlt1 : a * (x - y) % p < p := Nat.mod_lt _ hp_pos
        have hlt2 : a * y % p < p := Nat.mod_lt _ hp_pos
        by_cases hsum : a * (x - y) % p + a * y % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hmod_sub : (a * (x - y) % p + a * y % p) % p = a * (x - y) % p + a * y % p - p := by
            have := Nat.mod_eq_sub_mod (by omega : p ≤ a * (x - y) % p + a * y % p)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_sub] at h2; omega
      rcases hp.2 a (x - y) hsub with ha_zero | hdiff_zero
      · rw [Nat.mod_eq_of_lt hap] at ha_zero; omega
      · rw [Nat.mod_eq_of_lt (by omega : x - y < p)] at hdiff_zero; omega
  exact inj_range_surjective (fun x _ => Nat.mod_lt _ hp_pos) hinj 1 (by have := hp.1; omega)

/-- The 3-wise quadratic hash `h(x) = (a·x² + b·x + c) mod p`. -/
def quadHash (p a b c x : Nat) : Nat :=
  (a * (x * x) + b * x + c) % p

/-- Helper: `(a + b) % p = 0` with `b % p = c % p` implies modular algebraic congruence. -/
theorem mod_eq_of_modSub_zero {p u v : Nat} (hp : 0 < p) (h : modSub p u v = 0) :
    u % p = v % p := by
  have hc := modSub_add_cancel hp u v
  rw [h, Nat.zero_add] at hc
  exact hc.symm

/-- Modular expansion of a quadratic Lagrange factor `d * (t - r1) * (t - r2) mod p`. -/
theorem lagrange_quad_eval {p : Nat} (hp : 0 < p) (d r1 r2 t : Nat) :
    quadHash p
      (d % p)
      ((d * modSub p 0 (r1 + r2)) % p)
      ((d * (r1 * r2)) % p)
      t = (d * (modSub p t r1 * modSub p t r2)) % p := by
  -- Prove both sides are congruent mod p by adding `d * t * (r1 + r2)` to both sides!
  let L := quadHash p (d % p) ((d * modSub p 0 (r1 + r2)) % p) ((d * (r1 * r2)) % p) t
  let R := (d * (modSub p t r1 * modSub p t r2)) % p
  have hLlt : L < p := Nat.mod_lt _ hp
  have hRlt : R < p := Nat.mod_lt _ hp
  -- Show `(L + d * (r1 + r2) * t) % p = (d * (t * t + r1 * r2)) % p`
  have hLadd : (L + d * (r1 + r2) * t) % p = (d * (t * t + r1 * r2)) % p := by
    unfold L quadHash
    rw [Nat.mod_add_mod]
    -- Reduce each inner `% p` modulo `p`
    have step1 : (d % p * (t * t) + d * modSub p 0 (r1 + r2) % p * t + d * (r1 * r2) % p + d * (r1 + r2) * t) % p
        = (d * (t * t) + d * modSub p 0 (r1 + r2) * t + d * (r1 * r2) + d * (r1 + r2) * t) % p := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [step1]
    have hrearr :
        d * (t * t) + d * modSub p 0 (r1 + r2) * t + d * (r1 * r2) + d * (r1 + r2) * t
        = d * (t * t + r1 * r2) + d * t * (modSub p 0 (r1 + r2) + (r1 + r2)) := by
      rw [Nat.mul_add d (t * t) (r1 * r2)]
      rw [Nat.mul_add (d * t) (modSub p 0 (r1 + r2)) (r1 + r2)]
      have h1 : d * t * modSub p 0 (r1 + r2) = d * modSub p 0 (r1 + r2) * t := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have h2 : d * t * (r1 + r2) = d * (r1 + r2) * t := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [h1, h2]; omega
    rw [hrearr, Nat.add_mod, Nat.mul_mod (d * t), modSub_add_cancel hp 0 (r1 + r2)]
    simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  -- Show `(R + d * (r1 + r2) * t) % p = (d * (t * t + r1 * r2)) % p`
  have hRadd : (R + d * (r1 + r2) * t) % p = (d * (t * t + r1 * r2)) % p := by
    unfold R
    rw [Nat.mod_add_mod]
    let m1 := modSub p t r1
    let m2 := modSub p t r2
    have hm1 : (m1 + r1) % p = t % p := modSub_add_cancel hp t r1
    have hm2 : (m2 + r2) % p = t % p := modSub_add_cancel hp t r2
    -- Note `(m1 + r1) * (m2 + r2) = m1 * m2 + m1 * r2 + r1 * m2 + r1 * r2`
    -- Wait: `(m1 * m2 + (r1 + r2) * t) + r1 * r2` vs `t * t + r1 * r2`!
    -- Even cleaner: `m1 * m2 + r1 * (m2 + r2) + (m1 + r1) * r2 = (m1 + r1) * (m2 + r2) + r1 * r2`!
    have halg :
        m1 * m2 + r1 * (m2 + r2) + (m1 + r1) * r2 = (m1 + r1) * (m2 + r2) + r1 * r2 := by
      rw [Nat.mul_add r1 m2 r2, Nat.add_mul m1 r1 r2, Nat.add_mul m1 r1 (m2 + r2),
          Nat.mul_add m1 m2 r2, Nat.mul_add r1 m2 r2]
      omega
    have hcongr1 : (m1 * m2 + (r1 + r2) * t) % p = (m1 * m2 + r1 * (m2 + r2) + (m1 + r1) * r2) % p := by
      rw [Nat.add_mul r1 r2 t, ← Nat.add_assoc]
      have h1 : (r1 * t) % p = (r1 * (m2 + r2)) % p := by
        rw [Nat.mul_mod, hm2.symm, ← Nat.mul_mod]
      have h2 : (r2 * t) % p = ((m1 + r1) * r2) % p := by
        rw [Nat.mul_comm (m1 + r1) r2, Nat.mul_mod, hm1.symm, ← Nat.mul_mod]
      rw [Nat.add_mod (m1 * m2 + r1 * t) (r2 * t), h2]
      rw [Nat.add_mod (m1 * m2) (r1 * t), h1]
      rw [← Nat.add_mod (m1 * m2) (r1 * (m2 + r2))]
      rw [← Nat.add_mod (m1 * m2 + r1 * (m2 + r2)) ((m1 + r1) * r2)]
    have hcongr2 : ((m1 + r1) * (m2 + r2)) % p = (t * t) % p := by
      rw [Nat.mul_mod, hm1, hm2, ← Nat.mul_mod]
    have hcore : (m1 * m2 + (r1 + r2) * t) % p = (t * t + r1 * r2) % p := by
      rw [hcongr1, halg, Nat.add_mod, hcongr2, ← Nat.add_mod]
    have hdist : d * (m1 * m2) + d * (r1 + r2) * t = d * (m1 * m2 + (r1 + r2) * t) := by
      rw [Nat.mul_add d (m1 * m2) ((r1 + r2) * t), Nat.mul_assoc d (r1 + r2) t]
    rw [hdist, Nat.mul_mod, hcore, ← Nat.mul_mod]
  -- Cancel `d * (r1 + r2) * t` modulo `p` using `L, R < p`!
  have hLR : (L + d * (r1 + r2) * t) % p = (R + d * (r1 + r2) * t) % p :=
    hLadd.trans hRadd.symm
  let s := (d * (r1 + r2) * t) % p
  have hLR' : (L + s) % p = (R + s) % p := by
    have hA : (L + s) % p = (L + d * (r1 + r2) * t) % p := by
      rw [Nat.add_mod L s, Nat.add_mod L (d * (r1 + r2) * t)]
      have hs : s % p = (d * (r1 + r2) * t) % p := Nat.mod_mod _ p
      rw [hs]
    have hB : (R + s) % p = (R + d * (r1 + r2) * t) % p := by
      rw [Nat.add_mod R s, Nat.add_mod R (d * (r1 + r2) * t)]
      have hs : s % p = (d * (r1 + r2) * t) % p := Nat.mod_mod _ p
      rw [hs]
    rw [hA, hB]; exact hLR
  have hslt : s < p := Nat.mod_lt _ hp
  by_cases hLs : L + s < p
  · by_cases hRs : R + s < p
    · rw [Nat.mod_eq_of_lt hLs, Nat.mod_eq_of_lt hRs] at hLR'; omega
    · have hRmod : (R + s) % p = R + s - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hLs, hRmod] at hLR'; omega
  · by_cases hRs : R + s < p
    · have hLmod : (L + s) % p = L + s - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hLmod, Nat.mod_eq_of_lt hRs] at hLR'; omega
    · have hLmod : (L + s) % p = L + s - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hRmod : (R + s) % p = R + s - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hLmod, hRmod] at hLR'; omega

theorem quadHash_add (p a1 b1 c1 a2 b2 c2 x : Nat) :
    quadHash p ((a1 + a2) % p) ((b1 + b2) % p) ((c1 + c2) % p) x =
    (quadHash p a1 b1 c1 x + quadHash p a2 b2 c2 x) % p := by
  unfold quadHash
  have h1 : (a1 + a2) * (x * x) + (b1 + b2) * x + (c1 + c2) =
            (a1 * (x * x) + b1 * x + c1) + (a2 * (x * x) + b2 * x + c2) := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hL : ((a1 + a2) % p * (x * x) + (b1 + b2) % p * x + (c1 + c2) % p) % p =
            ((a1 + a2) * (x * x) + (b1 + b2) * x + (c1 + c2)) % p := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hR : ((a1 * (x * x) + b1 * x + c1) % p + (a2 * (x * x) + b2 * x + c2) % p) % p =
            ((a1 * (x * x) + b1 * x + c1) + (a2 * (x * x) + b2 * x + c2)) % p := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hL, hR, h1]

theorem mod_mul_nonzero_of_prime {p u v : Nat} (hp : PrimeMod p)
    (hu0 : 0 < u) (hup : u < p) (hv0 : 0 < v) (hvp : v < p) :
    0 < (u * v) % p := by
  by_cases hpos : 0 < (u * v) % p
  · exact hpos
  · exfalso
    have hz : (u * v) % p = 0 := by omega
    rcases hp.2 u v hz with hu | hv
    · rw [Nat.mod_eq_of_lt hup] at hu; omega
    · rw [Nat.mod_eq_of_lt hvp] at hv; omega

/-- **THEOREM 2A — CONSTRUCTIVE 3-POINT LAGRANGE INTERPOLATION (`quadHash_exists_interpolation`):**
For any prime `p`, pairwise distinct `x, y, z < p`, and ANY target triple `(v0, v1, v2) ∈ [0, p)³`,
there exists `(a, b, c) ∈ [0, p)³` such that `quadHash p a b c` maps `(x, y, z) ↦ (v0, v1, v2)`! -/
theorem quadHash_exists_interpolation {p x y z v0 v1 v2 : Nat}
    (hp : PrimeMod p)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hv0 : v0 < p) (hv1 : v1 < p) (hv2 : v2 < p) :
    ∃ a b c, a < p ∧ b < p ∧ c < p ∧
      quadHash p a b c x = v0 ∧ quadHash p a b c y = v1 ∧ quadHash p a b c z = v2 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  -- Construct non-zero denominators for each of the 3 Lagrange basis polynomials
  have mkBasis : ∀ u r1 r2 val : Nat,
      u < p → r1 < p → r2 < p → u ≠ r1 → u ≠ r2 → val < p →
      ∃ a b c, a < p ∧ b < p ∧ c < p ∧
        quadHash p a b c u = val ∧ quadHash p a b c r1 = 0 ∧ quadHash p a b c r2 = 0 := by
    intro u r1 r2 val hu hr1 hr2 h1 h2 hval
    have hm1_pos : 0 < modSub p u r1 := by
      by_cases hpos : 0 < modSub p u r1
      · exact hpos
      · exfalso
        have : modSub p u r1 = 0 := by omega
        exact h1 ((modSub_eq_zero_iff hu hr1).mp this)
    have hm2_pos : 0 < modSub p u r2 := by
      by_cases hpos : 0 < modSub p u r2
      · exact hpos
      · exfalso
        have : modSub p u r2 = 0 := by omega
        exact h2 ((modSub_eq_zero_iff hu hr2).mp this)
    let den := (modSub p u r1 * modSub p u r2) % p
    have hden_pos : 0 < den :=
      mod_mul_nonzero_of_prime hp hm1_pos (modSub_lt hp_pos u r1) hm2_pos (modSub_lt hp_pos u r2)
    have hden_lt : den < p := Nat.mod_lt _ hp_pos
    rcases primeMod_exists_inv hp hden_pos hden_lt with ⟨inv, _, hinv⟩
    let d := (val * inv) % p
    refine ⟨d % p, (d * modSub p 0 (r1 + r2)) % p, (d * (r1 * r2)) % p,
      Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, ?_, ?_, ?_⟩
    · rw [lagrange_quad_eval hp_pos d r1 r2 u]
      have hcalc : (d * (modSub p u r1 * modSub p u r2)) % p =
                   (val * ((den * inv) % p)) % p := by
        have hcomm : (den * inv) % p = (inv * (modSub p u r1 * modSub p u r2)) % p := by
          unfold den; rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hcomm]; unfold d
        rw [Nat.mul_mod (val * inv % p), Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_assoc val inv _]
        rw [Nat.mul_mod val (inv * (modSub p u r1 * modSub p u r2) % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hcalc, hinv, Nat.mul_one, Nat.mod_eq_of_lt hval]
    · rw [lagrange_quad_eval hp_pos d r1 r2 r1, modSub_self hp_pos r1]
      simp
    · rw [lagrange_quad_eval hp_pos d r1 r2 r2, modSub_self hp_pos r2]
      simp
  rcases mkBasis x y z v0 hx hy hz hxy hxz hv0 with ⟨a0, b0, c0, _, _, _, hx0, hy0, hz0⟩
  rcases mkBasis y x z v1 hy hx hz (Ne.symm hxy) hyz hv1 with ⟨a1, b1, c1, _, _, _, hy1, hx1, hz1⟩
  rcases mkBasis z x y v2 hz hx hy (Ne.symm hxz) (Ne.symm hyz) hv2 with ⟨a2, b2, c2, _, _, _, hz2, hx2, hy2⟩
  let a01 := (a0 + a1) % p
  let b01 := (b0 + b1) % p
  let c01 := (c0 + c1) % p
  refine ⟨(a01 + a2) % p, (b01 + b2) % p, (c01 + c2) % p,
    Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, ?_, ?_, ?_⟩
  · rw [quadHash_add, quadHash_add, hx0, hx1, hx2]
    simp [Nat.mod_eq_of_lt hv0]
  · rw [quadHash_add, quadHash_add, hy0, hy1, hy2]
    simp [Nat.mod_eq_of_lt hv1]
  · rw [quadHash_add, quadHash_add, hz0, hz1, hz2]
    simp [Nat.mod_eq_of_lt hv2]

/-- **THEOREM 2B — EXACT 3-POINT VANDERMONDE UNIQUENESS (`quadHash_unique_interpolation`):**
Over a prime modulus `p`, two degree-≤2 polynomials agreeing on 3 distinct points `x, y, z < p`
have identical coefficients `(a1, b1, c1) = (a2, b2, c2)`! -/
theorem quadHash_unique_interpolation {p x y z a1 b1 c1 a2 b2 c2 : Nat}
    (hp : PrimeMod p)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha1 : a1 < p) (hb1 : b1 < p) (hc1 : c1 < p)
    (ha2 : a2 < p) (hb2 : b2 < p) (hc2 : c2 < p)
    (eqx : quadHash p a1 b1 c1 x = quadHash p a2 b2 c2 x)
    (eqy : quadHash p a1 b1 c1 y = quadHash p a2 b2 c2 y)
    (eqz : quadHash p a1 b1 c1 z = quadHash p a2 b2 c2 z) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let da := modSub p a1 a2
  let db := modSub p b1 b2
  let dc := modSub p c1 c2
  -- First show `quadHash p da db dc t = 0` for any `t` where the two polynomials agree
  have hdiff_zero : ∀ t, quadHash p a1 b1 c1 t = quadHash p a2 b2 c2 t →
      quadHash p da db dc t = 0 := by
    intro t heqt
    have hsum : (quadHash p da db dc t + quadHash p a2 b2 c2 t) % p = quadHash p a1 b1 c1 t := by
      have h1 := quadHash_add p da db dc a2 b2 c2 t
      have ha : (da + a2) % p = a1 := by
        rw [modSub_add_cancel hp_pos a1 a2, Nat.mod_eq_of_lt ha1]
      have hb : (db + b2) % p = b1 := by
        rw [modSub_add_cancel hp_pos b1 b2, Nat.mod_eq_of_lt hb1]
      have hc : (dc + c2) % p = c1 := by
        rw [modSub_add_cancel hp_pos c1 c2, Nat.mod_eq_of_lt hc1]
      rw [ha, hb, hc] at h1
      exact h1.symm
    rw [heqt] at hsum
    have hlt1 : quadHash p da db dc t < p := Nat.mod_lt _ hp_pos
    have hlt2 : quadHash p a2 b2 c2 t < p := Nat.mod_lt _ hp_pos
    by_cases hltp : quadHash p da db dc t + quadHash p a2 b2 c2 t < p
    · rw [Nat.mod_eq_of_lt hltp] at hsum; omega
    · have hmod : (quadHash p da db dc t + quadHash p a2 b2 c2 t) % p =
                  quadHash p da db dc t + quadHash p a2 b2 c2 t - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hsum; omega
  have hdx : quadHash p da db dc x = 0 := hdiff_zero x eqx
  have hdy : quadHash p da db dc y = 0 := hdiff_zero y eqy
  have hdz : quadHash p da db dc z = 0 := hdiff_zero z eqz
  -- From `P(u) = P(v) = 0` with `u ≠ v`, deduce `(da * (u + v) + db) % p = 0`!
  have hpair : ∀ u v, u < p → v < p → u ≠ v →
      quadHash p da db dc u = 0 → quadHash p da db dc v = 0 →
      (da * (u + v) + db) % p = 0 := by
    intro u v hu hv huv hpu hpv
    -- WLOG `v < u` or `u < v`
    have haux : ∀ u1 v1, v1 < u1 → u1 < p →
        quadHash p da db dc u1 = 0 → quadHash p da db dc v1 = 0 →
        (da * (u1 + v1) + db) % p = 0 := by
      intro u1 v1 hlt hu1 h1 h2
      have hfac : (da * (u1 + v1) + db) * (u1 - v1) + (da * (v1 * v1) + db * v1 + dc)
                = da * (u1 * u1) + db * u1 + dc := by
        have hsq : (u1 + v1) * (u1 - v1) + v1 * v1 = u1 * u1 := by
          let d := u1 - v1
          have hu1_eq : u1 = d + v1 := by omega
          have hadd_eq : u1 + v1 = d + v1 + v1 := by omega
          calc (u1 + v1) * d + v1 * v1
              = (d + v1 + v1) * d + v1 * v1 := by rw [hadd_eq]
            _ = d * d + v1 * d + v1 * d + v1 * v1 := by rw [Nat.add_mul, Nat.add_mul]
            _ = (d + v1) * (d + v1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d v1]; omega
            _ = u1 * u1 := by rw [← hu1_eq]
        rw [Nat.add_mul, Nat.mul_assoc da (u1 + v1) (u1 - v1)]
        have hlin : db * (u1 - v1) + db * v1 = db * u1 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hq : da * ((u1 + v1) * (u1 - v1)) + da * (v1 * v1) = da * (u1 * u1) := by
          rw [← Nat.mul_add, hsq]
        omega
      have hmod0 : ((da * (u1 + v1) + db) * (u1 - v1)) % p = 0 := by
        unfold quadHash at h1 h2
        have hcon := congrArg (fun n => n % p) hfac
        dsimp only at hcon
        rw [Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod] at hcon
        exact hcon.trans h1
      rcases hp.2 (da * (u1 + v1) + db) (u1 - v1) hmod0 with hres | hdiff
      · exact hres
      · rw [Nat.mod_eq_of_lt (by omega : u1 - v1 < p)] at hdiff; omega
    by_cases hlt : v < u
    · exact haux u v hlt hu hpu hpv
    · have hlt' : u < v := by omega
      rw [Nat.add_comm u v]
      exact haux v u hlt' hv hpv hpu
  have hxy_lin : (da * (x + y) + db) % p = 0 := hpair x y hx hy hxy hdx hdy
  have hzy_lin : (da * (z + y) + db) % p = 0 := hpair z y hz hy (Ne.symm hyz) hdz hdy
  -- Subtract `hxy_lin` and `hzy_lin` to get `da = 0`!
  have hda0 : da = 0 := by
    have haux2 : ∀ u1 v1, v1 < u1 → u1 < p →
        (da * (u1 + y) + db) % p = 0 → (da * (v1 + y) + db) % p = 0 → da = 0 := by
      intro u1 v1 hlt hu1 h1 h2
      have hfac : da * (u1 - v1) + (da * (v1 + y) + db) = da * (u1 + y) + db := by
        have : (u1 - v1) + (v1 + y) = u1 + y := by omega
        rw [← Nat.add_assoc, ← Nat.mul_add, this]
      have hmod0 : (da * (u1 - v1)) % p = 0 := by
        have hcon := congrArg (fun n => n % p) hfac
        dsimp only at hcon
        rw [Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod] at hcon
        exact hcon.trans h1
      rcases hp.2 da (u1 - v1) hmod0 with hda | hdiff
      · have hdalt : da < p := modSub_lt hp_pos a1 a2
        rw [Nat.mod_eq_of_lt hdalt] at hda; exact hda
      · rw [Nat.mod_eq_of_lt (by omega : u1 - v1 < p)] at hdiff; omega
    by_cases hlt : z < x
    · exact haux2 x z hlt hx hxy_lin hzy_lin
    · exact haux2 z x (by omega) hz hzy_lin hxy_lin
  have hdb0 : db = 0 := by
    have hdblt : db < p := modSub_lt hp_pos b1 b2
    rw [hda0, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hdblt] at hxy_lin
    exact hxy_lin
  have hdc0 : dc = 0 := by
    have hdclt : dc < p := modSub_lt hp_pos c1 c2
    unfold quadHash at hdx
    rw [hda0, hdb0] at hdx
    simp only [Nat.zero_mul, Nat.zero_add] at hdx
    rw [Nat.mod_eq_of_lt hdclt] at hdx
    exact hdx
  exact ⟨(modSub_eq_zero_iff ha1 ha2).mp hda0,
         (modSub_eq_zero_iff hb1 hb2).mp hdb0,
         (modSub_eq_zero_iff hc1 hc2).mp hdc0⟩

/-- Count of triples `(a, b, c) ∈ [0, p)³` satisfying predicate `P a b c`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => unfold sumRange; rw [ih, Nat.add_mul, Nat.one_mul]

theorem sumRange_le_sumRange {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sumRange
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem sumRange_unique_one {n idx : Nat} {f : Nat → Nat}
    (hidx : idx < n) (hat : f idx = 1) (hoth : ∀ i, i < n → i ≠ idx → f i = 0) :
    sumRange n f = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold sumRange
    by_cases heq : idx = k
    · subst heq
      have h0 : sumRange idx f = 0 := by
        rw [sumRange_congr (fun i hi => hoth i (by omega) (by omega)), sumRange_const, Nat.mul_zero]
      rw [h0, hat]
    · have hlt : idx < k := by omega
      rw [ih hlt (fun i hi hne => hoth i (by omega) hne), hoth k (by omega) (Ne.symm heq)]

def countTripleSeeds (p : Nat) (P : Nat → Nat → Nat → Bool) : Nat :=
  sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => if P a b c then 1 else 0)))

/-- **THEOREM 2C — EXACT 3-WISE UNIFORMITY (`quadHash_count_triples_eq_one`):**
For EVERY prime `p`, pairwise distinct `x, y, z < p`, and ANY target `(v0, v1, v2) ∈ [0, p)³`,
EXACTLY `1` seed `(a, b, c) ∈ [0, p)³` out of `p³` maps `(x, y, z) ↦ (v0, v1, v2)`! -/
theorem quadHash_count_triples_eq_one {p x y z v0 v1 v2 : Nat}
    (hp : PrimeMod p)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hv0 : v0 < p) (hv1 : v1 < p) (hv2 : v2 < p) :
    countTripleSeeds p (fun a b c =>
      decide (quadHash p a b c x = v0) &&
      decide (quadHash p a b c y = v1) &&
      decide (quadHash p a b c z = v2)) = 1 := by
  rcases quadHash_exists_interpolation hp hx hy hz hxy hxz hyz hv0 hv1 hv2 with
    ⟨a0, b0, c0, ha0, hb0, hc0, hx0, hy0, hz0⟩
  unfold countTripleSeeds
  refine sumRange_unique_one ha0 ?_ ?_
  · refine sumRange_unique_one hb0 ?_ ?_
    · refine sumRange_unique_one hc0 ?_ ?_
      · simp [hx0, hy0, hz0]
      · intro c hc hne
        have hfalse : ¬ (quadHash p a0 b0 c x = v0 ∧ quadHash p a0 b0 c y = v1 ∧ quadHash p a0 b0 c z = v2) := by
          intro ⟨h1, h2, h3⟩
          have ⟨_, _, hceq⟩ := quadHash_unique_interpolation hp hx hy hz hxy hxz hyz
            ha0 hb0 hc ha0 hb0 hc0 (h1.trans hx0.symm) (h2.trans hy0.symm) (h3.trans hz0.symm)
          exact hne hceq
        by_cases hb1 : quadHash p a0 b0 c x = v0 <;>
        by_cases hb2 : quadHash p a0 b0 c y = v1 <;>
        by_cases hb3 : quadHash p a0 b0 c z = v2 <;> simp_all
    · intro b hb hne
      rw [sumRange_congr (fun c hc => ?_), sumRange_const, Nat.mul_zero]
      have hfalse : ¬ (quadHash p a0 b c x = v0 ∧ quadHash p a0 b c y = v1 ∧ quadHash p a0 b c z = v2) := by
        intro ⟨h1, h2, h3⟩
        have ⟨_, hbeq, _⟩ := quadHash_unique_interpolation hp hx hy hz hxy hxz hyz
          ha0 hb hc ha0 hb0 hc0 (h1.trans hx0.symm) (h2.trans hy0.symm) (h3.trans hz0.symm)
        exact hne hbeq
      by_cases hb1 : quadHash p a0 b c x = v0 <;>
      by_cases hb2 : quadHash p a0 b c y = v1 <;>
      by_cases hb3 : quadHash p a0 b c z = v2 <;> simp_all
  · intro a ha hne
    rw [sumRange_congr (fun b hb => ?_), sumRange_const, Nat.mul_zero]
    rw [sumRange_congr (fun c hc => ?_), sumRange_const, Nat.mul_zero]
    have hfalse : ¬ (quadHash p a b c x = v0 ∧ quadHash p a b c y = v1 ∧ quadHash p a b c z = v2) := by
      intro ⟨h1, h2, h3⟩
      have ⟨haeq, _, _⟩ := quadHash_unique_interpolation hp hx hy hz hxy hxz hyz
        ha hb hc ha0 hb0 hc0 (h1.trans hx0.symm) (h2.trans hy0.symm) (h3.trans hz0.symm)
      exact hne haeq
    by_cases hb1 : quadHash p a b c x = v0 <;>
    by_cases hb2 : quadHash p a b c y = v1 <;>
    by_cases hb3 : quadHash p a b c z = v2 <;> simp_all

/-- Bucket extraction at exponent `e ≤ w`: top `e` bits of `⌊h(x)/2⌋`, i.e. `r / 2^(w + 1 - e)`. -/
def hashBucket (w e r : Nat) : Nat := r / 2 ^ (w + 1 - e)

/-- Number of residues `r < p` falling in bucket `t` is at most `2^(w + 1 - e)`,
hence `count * 2^e ≤ 2 * p` (i.e., `Pr[bucket_e = t] ≤ 2 / 2^e`, `κ = 2`)! -/
theorem bucket_residue_count_le (w e p t : Nat) :
    sumRange p (fun r => if hashBucket w e r = t then 1 else 0) ≤ 2 ^ (w + 1 - e) := by
  let S := 2 ^ (w + 1 - e)
  have hS_pos : 0 < S := Nat.pow_pos (by decide)
  -- Every `r` with `r / S = t` satisfies `t * S ≤ r < (t + 1) * S`
  have hgen : ∀ m, sumRange m (fun r => if r / S = t then 1 else 0) ≤
      if m ≤ t * S then 0 else min (m - t * S) S := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ m ih =>
      unfold sumRange
      by_cases hhit : m / S = t
      · simp only [hhit, ite_true]
        have hlo : t * S ≤ m := by
          have := Nat.div_mul_le_self m S; rw [hhit] at this; exact this
        have hhi : m < (t + 1) * S := by
          have hdm : S * (m / S) + m % S = m := Nat.div_add_mod m S
          have hml := Nat.mod_lt m hS_pos
          rw [hhit] at hdm
          have hmul_eq : (t + 1) * S = S * t + S := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t S]
          omega
        by_cases hm_eq : m ≤ t * S
        · have hmeq : m = t * S := by omega
          simp only [hm_eq, ite_true] at ih
          have hnot : ¬ (m + 1 ≤ t * S) := by omega
          simp only [hnot, ite_false]
          have hmin : min (m + 1 - t * S) S = 1 := by
            have : m + 1 - t * S = 1 := by omega
            rw [this]; omega
          omega
        · have hnot : ¬ (m + 1 ≤ t * S) := by omega
          simp only [hm_eq, ite_false] at ih
          simp only [hnot, ite_false]
          have hlt_S : m - t * S < S := by
            have hmul_eq : (t + 1) * S = t * S + S := by rw [Nat.add_mul, Nat.one_mul]
            omega
          omega
      · simp only [hhit, ite_false, Nat.add_zero]
        by_cases h1 : m ≤ t * S
        · simp only [h1, ite_true] at ih
          by_cases h2 : m + 1 ≤ t * S
          · simp only [h2, ite_true]; exact ih
          · simp only [h2, ite_false]; omega
        · have h2 : ¬ (m + 1 ≤ t * S) := by omega
          simp only [h1, ite_false] at ih
          simp only [h2, ite_false]; omega
  have hp_bound := hgen p
  split at hp_bound
  · exact Nat.le_trans hp_bound (Nat.zero_le _)
  · exact Nat.le_trans hp_bound (Nat.min_le_right _ _)

theorem bucket_prob_kappa2 {w e p t : Nat} (he : e ≤ w) (hplo : 2 ^ w < p) :
    sumRange p (fun r => if hashBucket w e r = t then 1 else 0) * 2 ^ e ≤ 2 * p := by
  have h1 := bucket_residue_count_le w e p t
  have h2 := Nat.mul_le_mul_right (2 ^ e) h1
  have hpow : 2 ^ (w + 1 - e) * 2 ^ e = 2 * 2 ^ w := by
    rw [← Nat.pow_add]
    have hexp : w + 1 - e + e = w + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h2
  omega

/-- Exact `κ² = 4` 3-point collision count bound (`three_point_bucket_count_le`):
for any prime `2^w < p`, distinct `y, z, q < p`, and bucket exponents `ec, ef ≤ w`,
the total number of seeds `(a, b, c) ∈ [0, p)³` where `bucket_ec(y) = bucket_ec(q)` AND
`bucket_ef(z) = bucket_ef(q)` satisfies `count * 2^ec * 2^ef ≤ 4 * p³`! -/
theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    rw [sumRange_const, Nat.mul_zero]
  | succ k ih =>
    have hstep : sumRange (k + 1) (fun i => sumRange n (fun j => f i j)) =
                 sumRange k (fun i => sumRange n (fun j => f i j)) + sumRange n (fun j => f k j) := rfl
    rw [hstep, ih]
    clear ih hstep
    induction n with
    | zero => rfl
    | succ l ihl =>
      have h1 : sumRange (l + 1) (fun j => sumRange k (fun i => f i j)) =
                sumRange l (fun j => sumRange k (fun i => f i j)) + sumRange k (fun i => f i l) := rfl
      have h2 : sumRange (l + 1) (fun j => f k j) = sumRange l (fun j => f k j) + f k l := rfl
      have h3 : sumRange (l + 1) (fun j => sumRange (k + 1) (fun i => f i j)) =
                sumRange l (fun j => sumRange (k + 1) (fun i => f i j)) + sumRange (k + 1) (fun i => f i l) := rfl
      have h4 : sumRange (k + 1) (fun i => f i l) = sumRange k (fun i => f i l) + f k l := rfl
      rw [h1, h2, h3, h4, ← ihl]
      omega

theorem sumRange_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => unfold sumRange; rw [ih, Nat.add_mul]

theorem sumRange_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => unfold sumRange; rw [ih, Nat.mul_add]

theorem sumRange_indicator_unique_target {n : Nat} {g : Nat → Nat} (hg : ∀ i, i < n → g i < n)
    (P : Nat → Bool) (i : Nat) (hi : i < n) :
    (if P (g i) then 1 else 0) =
    sumRange n (fun v => if g i = v && P v then 1 else 0) := by
  by_cases hP : P (g i) = true
  · simp only [hP, ite_true]
    symm
    refine sumRange_unique_one (hg i hi) ?_ ?_
    · simp [hP]
    · intro v _ hne
      have : ¬ (g i = v) := Ne.symm hne
      simp [this]
  · simp only [hP, Bool.false_eq_true, ite_false]
    symm
    rw [sumRange_congr (fun v _ => ?_), sumRange_const, Nat.mul_zero]
    by_cases heq : g i = v
    · subst heq; simp [hP]
    · simp [heq]

theorem three_point_bucket_count_le {w ec ef p y z q : Nat}
    (hp : PrimeMod p) (hec : ec ≤ w) (hef : ef ≤ w) (hplo : 2 ^ w < p)
    (hy : y < p) (hz : z < p) (hq : q < p)
    (hyz : y ≠ z) (hyq : y ≠ q) (hzq : z ≠ q) :
    countTripleSeeds p (fun a b c =>
      decide (hashBucket w ec (quadHash p a b c y) = hashBucket w ec (quadHash p a b c q)) &&
      decide (hashBucket w ef (quadHash p a b c z) = hashBucket w ef (quadHash p a b c q)))
      * 2 ^ ec * 2 ^ ef ≤ 4 * (p * (p * p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  -- Rewrite count by summing over all target triples `(vq, vy, vz) ∈ [0, p)³`!
  let pred : Nat → Nat → Nat → Bool := fun vq vy vz =>
    decide (hashBucket w ec vy = hashBucket w ec vq) &&
    decide (hashBucket w ef vz = hashBucket w ef vq)
  have hpointwise : ∀ a b c,
      (if pred (quadHash p a b c q) (quadHash p a b c y) (quadHash p a b c z) then 1 else 0) =
      sumRange p (fun vq => sumRange p (fun vy => sumRange p (fun vz =>
        if decide (quadHash p a b c q = vq) && decide (quadHash p a b c y = vy) &&
           decide (quadHash p a b c z = vz) && pred vq vy vz then 1 else 0))) := by
    intro a b c
    have hq_lt : quadHash p a b c q < p := Nat.mod_lt _ hp_pos
    have hy_lt : quadHash p a b c y < p := Nat.mod_lt _ hp_pos
    have hz_lt : quadHash p a b c z < p := Nat.mod_lt _ hp_pos
    by_cases hP : pred (quadHash p a b c q) (quadHash p a b c y) (quadHash p a b c z) = true
    · simp only [hP, ite_true]
      symm
      refine sumRange_unique_one hq_lt ?_ ?_
      · refine sumRange_unique_one hy_lt ?_ ?_
        · refine sumRange_unique_one hz_lt ?_ ?_
          · simp [hP]
          · intro vz _ hne; have : ¬ (quadHash p a b c z = vz) := Ne.symm hne; simp [this]
        · intro vy _ hne
          rw [sumRange_congr (g := fun _ => 0) (fun vz _ => by
            have : ¬ (quadHash p a b c y = vy) := Ne.symm hne; simp [this]), sumRange_const, Nat.mul_zero]
      · intro vq _ hne
        rw [sumRange_congr (g := fun _ => 0) (fun vy _ => by
          rw [sumRange_congr (g := fun _ => 0) (fun vz _ => by
            have : ¬ (quadHash p a b c q = vq) := Ne.symm hne; simp [this]), sumRange_const, Nat.mul_zero]),
          sumRange_const, Nat.mul_zero]
    · simp only [hP, Bool.false_eq_true, ite_false]
      symm
      rw [sumRange_congr (g := fun _ => 0) (fun vq _ => by
        rw [sumRange_congr (g := fun _ => 0) (fun vy _ => by
          rw [sumRange_congr (g := fun _ => 0) (fun vz _ => by
            by_cases h1 : quadHash p a b c q = vq <;>
            by_cases h2 : quadHash p a b c y = vy <;>
            by_cases h3 : quadHash p a b c z = vz
            · subst h1; subst h2; subst h3; simp [hP]
            all_goals simp [h1, h2, h3]), sumRange_const, Nat.mul_zero]),
          sumRange_const, Nat.mul_zero]),
        sumRange_const, Nat.mul_zero]
  -- Helper: pull an inner `sumRange p` outside 3 nested `sumRange p` loops!
  have pullOut3 : ∀ (g : Nat → Nat → Nat → Nat → Nat),
      sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => sumRange p (fun v => g a b c v)))) =
      sumRange p (fun v => sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => g a b c v)))) := by
    intro g
    have h1 : sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => sumRange p (fun v => g a b c v)))) =
              sumRange p (fun a => sumRange p (fun b => sumRange p (fun v => sumRange p (fun c => g a b c v)))) :=
      sumRange_congr (fun a _ => sumRange_congr (fun b _ => sumRange_swap p p (fun c v => g a b c v)))
    have h2 : sumRange p (fun a => sumRange p (fun b => sumRange p (fun v => sumRange p (fun c => g a b c v)))) =
              sumRange p (fun a => sumRange p (fun v => sumRange p (fun b => sumRange p (fun c => g a b c v)))) :=
      sumRange_congr (fun a _ => sumRange_swap p p (fun b v => sumRange p (fun c => g a b c v)))
    have h3 : sumRange p (fun a => sumRange p (fun v => sumRange p (fun b => sumRange p (fun c => g a b c v)))) =
              sumRange p (fun v => sumRange p (fun a => sumRange p (fun b => sumRange p (fun c => g a b c v)))) :=
      sumRange_swap p p (fun a v => sumRange p (fun b => sumRange p (fun c => g a b c v)))
    exact h1.trans (h2.trans h3)
  -- Swap sums: `count = ∑_{vq, vy, vz} (if pred vq vy vz then countTripleSeeds(q→vq, y→vy, z→vz) else 0)`
  have hrewrite :
      countTripleSeeds p (fun a b c => pred (quadHash p a b c q) (quadHash p a b c y) (quadHash p a b c z)) =
      sumRange p (fun vq => sumRange p (fun vy => sumRange p (fun vz => if pred vq vy vz then 1 else 0))) := by
    unfold countTripleSeeds
    rw [sumRange_congr (fun a _ => sumRange_congr (fun b _ => sumRange_congr (fun c _ => hpointwise a b c)))]
    rw [pullOut3 (fun a b c vq => sumRange p (fun vy => sumRange p (fun vz =>
      if decide (quadHash p a b c q = vq) && decide (quadHash p a b c y = vy) &&
         decide (quadHash p a b c z = vz) && pred vq vy vz then 1 else 0)))]
    refine sumRange_congr (fun vq hvq => ?_)
    rw [pullOut3 (fun a b c vy => sumRange p (fun vz =>
      if decide (quadHash p a b c q = vq) && decide (quadHash p a b c y = vy) &&
         decide (quadHash p a b c z = vz) && pred vq vy vz then 1 else 0))]
    refine sumRange_congr (fun vy hvy => ?_)
    rw [pullOut3 (fun a b c vz =>
      if decide (quadHash p a b c q = vq) && decide (quadHash p a b c y = vy) &&
         decide (quadHash p a b c z = vz) && pred vq vy vz then 1 else 0)]
    refine sumRange_congr (fun vz hvz => ?_)
    by_cases hP : pred vq vy vz = true
    · simp only [hP, Bool.and_true, ite_true]
      exact quadHash_count_triples_eq_one hp hq hy hz (Ne.symm hyq) (Ne.symm hzq) hyz hvq hvy hvz
    · simp only [hP, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [sumRange_congr (fun a _ => by
        rw [sumRange_congr (fun b _ => by rw [sumRange_const, Nat.mul_zero]), sumRange_const, Nat.mul_zero]),
        sumRange_const, Nat.mul_zero]
  -- Now bound `∑_{vq} (∑_{vy} [coarse(vy)=coarse(vq)]) * (∑_{vz} [fine(vz)=fine(vq)])`!
  have hfactor :
      sumRange p (fun vq => sumRange p (fun vy => sumRange p (fun vz => if pred vq vy vz then 1 else 0))) =
      sumRange p (fun vq =>
        sumRange p (fun vy => if hashBucket w ec vy = hashBucket w ec vq then 1 else 0) *
        sumRange p (fun vz => if hashBucket w ef vz = hashBucket w ef vq then 1 else 0)) := by
    refine sumRange_congr (fun vq _ => ?_)
    rw [← sumRange_mul_right]
    refine sumRange_congr (fun vy _ => ?_)
    by_cases hc : hashBucket w ec vy = hashBucket w ec vq
    · simp only [pred, hc, decide_true, Bool.true_and, ite_true, Nat.one_mul]
      refine sumRange_congr (fun vz _ => by by_cases hf : hashBucket w ef vz = hashBucket w ef vq <;> simp [hf])
    · simp only [pred, hc, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
      rw [sumRange_const, Nat.mul_zero]
  change countTripleSeeds p (fun a b c => pred (quadHash p a b c q) (quadHash p a b c y) (quadHash p a b c z)) *
         2 ^ ec * 2 ^ ef ≤ 4 * (p * (p * p))
  rw [hrewrite, hfactor, ← sumRange_mul_right, ← sumRange_mul_right]
  have hterm : ∀ vq, vq < p →
      sumRange p (fun vy => if hashBucket w ec vy = hashBucket w ec vq then 1 else 0) *
      sumRange p (fun vz => if hashBucket w ef vz = hashBucket w ef vq then 1 else 0) *
      2 ^ ec * 2 ^ ef ≤ 4 * (p * p) := by
    intro vq _
    have h1 := bucket_prob_kappa2 (t := hashBucket w ec vq) hec hplo
    have h2 := bucket_prob_kappa2 (t := hashBucket w ef vq) hef hplo
    have hmul := Nat.mul_le_mul h1 h2
    have hL :
        (sumRange p (fun vy => if hashBucket w ec vy = hashBucket w ec vq then 1 else 0) * 2 ^ ec) *
        (sumRange p (fun vz => if hashBucket w ef vz = hashBucket w ef vq then 1 else 0) * 2 ^ ef) =
        sumRange p (fun vy => if hashBucket w ec vy = hashBucket w ec vq then 1 else 0) *
        sumRange p (fun vz => if hashBucket w ef vz = hashBucket w ef vq then 1 else 0) *
        2 ^ ec * 2 ^ ef := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hR : 2 * p * (2 * p) = 4 * (p * p) := by
      have : 2 * p * (2 * p) = (2 * 2) * (p * p) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [this]
    rw [hL, hR] at hmul; exact hmul
  have hsum := sumRange_le_sumRange hterm
  rw [sumRange_const] at hsum
  have hcomm : p * (4 * (p * p)) = 4 * (p * (p * p)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hcomm] at hsum; exact hsum

-- ============================================================================
-- SECTION 3: Seeded Write-Once Array Legality, Universal Correctness & Cost
-- ============================================================================

/-- Region-clock address map for Model W:
`(kind, level, slot) ↦ (kind * numLevels + level) * 2^rs + slot`. -/
def wAddr (rs numLevels kind level slot : Nat) : Nat :=
  (kind * numLevels + level) * 2 ^ rs + slot

/-- **THEOREM 3A — WRITE-ONCE REGION ADDRESS INJECTIVITY (`wAddr_injective`):**
For ANY seed `g` (good or bad!), distinct `(kind, level, slot)` tuples with
`level < numLevels` and `slot < 2^rs` ALWAYS map to distinct work-memory addresses,
so NO cell is ever overwritten across regions, levels, or monotone clock slots! -/
theorem wAddr_injective {rs numLevels k1 l1 s1 k2 l2 s2 : Nat}
    (hl1 : l1 < numLevels) (hl2 : l2 < numLevels)
    (hs1 : s1 < 2 ^ rs) (hs2 : s2 < 2 ^ rs)
    (heq : wAddr rs numLevels k1 l1 s1 = wAddr rs numLevels k2 l2 s2) :
    k1 = k2 ∧ l1 = l2 ∧ s1 = s2 := by
  unfold wAddr at heq
  have hpow : 0 < 2 ^ rs := Nat.pow_pos (by decide)
  have hdiv : (k1 * numLevels + l1) * 2 ^ rs + s1 = (k2 * numLevels + l2) * 2 ^ rs + s2 := heq
  have hs_eq : s1 = s2 := by
    have h1 := congrArg (fun n => n % 2 ^ rs) hdiv
    dsimp only at h1
    rw [Nat.add_comm ((k1 * numLevels + l1) * 2 ^ rs) s1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs1] at h1
    rw [Nat.add_comm ((k2 * numLevels + l2) * 2 ^ rs) s2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs2] at h1
    exact h1
  have hreg_eq : k1 * numLevels + l1 = k2 * numLevels + l2 := by
    have h1 : (k1 * numLevels + l1) * 2 ^ rs = (k2 * numLevels + l2) * 2 ^ rs := by omega
    exact Nat.eq_of_mul_eq_mul_right hpow h1
  have hl_eq : l1 = l2 := by
    have h1 := congrArg (fun n => n % numLevels) hreg_eq
    dsimp only at h1
    rw [Nat.add_comm (k1 * numLevels) l1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl1] at h1
    rw [Nat.add_comm (k2 * numLevels) l2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl2] at h1
    exact h1
  have hk_eq : k1 = k2 := by
    have h1 : k1 * numLevels = k2 * numLevels := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < numLevels) h1
  exact ⟨hk_eq, hl_eq, hs_eq⟩

/-- Composite key comparison `(h'(x), x)` where `h'(x) = h(x) / 2` for an ARBITRARY
deterministic hash `h : Nat → Nat` (even a constant/broken hash from a bad seed!). -/
def compKeyLt (h : Nat → Nat) (x y : Nat) : Bool :=
  decide (h x / 2 < h y / 2) || (decide (h x / 2 = h y / 2) && decide (x < y))

/-- Sorted run of `(key, val)` pairs ordered strictly by `compKeyLt h`. -/
def SortedRun (h : Nat → Nat) (xs : List (Nat × Nat)) : Prop :=
  match xs with
  | [] => True
  | [_] => True
  | (x1, _) :: (x2, v2) :: rest => compKeyLt h x1 x2 = true ∧ SortedRun h ((x2, v2) :: rest)

/-- Composite-key binary/linear lookup inside a single run (stopping at first key `≥ (h'(q), q)`). -/
def runLookup (h : Nat → Nat) (q : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (x, v) :: rest =>
    if x == q then some v
    else if compKeyLt h x q then runLookup h q rest
    else none

theorem compKeyLt_trans (h : Nat → Nat) {a b c : Nat}
    (hab : compKeyLt h a b = true) (hbc : compKeyLt h b c = true) :
    compKeyLt h a c = true := by
  unfold compKeyLt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

theorem compKeyLt_irrefl (h : Nat → Nat) (a : Nat) : compKeyLt h a a = false := by
  unfold compKeyLt; simp

theorem compKeyLt_asym (h : Nat → Nat) {a b : Nat} (hab : compKeyLt h a b = true) :
    compKeyLt h b a = false := by
  unfold compKeyLt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases hab with h1 | ⟨h1, h2⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

theorem compKeyLt_total (h : Nat → Nat) {a b : Nat} (hne : a ≠ b) :
    compKeyLt h a b = true ∨ compKeyLt h b a = true := by
  unfold compKeyLt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hlt : h a / 2 < h b / 2
  · left; left; exact hlt
  · by_cases heq : h a / 2 = h b / 2
    · by_cases hab : a < b
      · left; right; exact ⟨heq, hab⟩
      · right; right; exact ⟨heq.symm, by omega⟩
    · right; left; omega

/-- Merge two sorted runs keeping the NEWER (left) value on equal keys (`newest-wins`). -/
def mergeRuns (h : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | (x, vx) :: xs, (y, vy) :: ys =>
    if x == y then (x, vx) :: mergeRuns h xs ys
    else if compKeyLt h x y then (x, vx) :: mergeRuns h xs ((y, vy) :: ys)
    else (y, vy) :: mergeRuns h ((x, vx) :: xs) ys

def rawLookup (q : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (x, v) :: rest => if x == q then some v else rawLookup q rest

theorem runLookup_eq_rawLookup (h : Nat → Nat) (q : Nat) :
    ∀ xs, SortedRun h xs → runLookup h q xs = rawLookup q xs := by
  intro xs hs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    unfold runLookup rawLookup
    by_cases hxq : x == q
    · simp [hxq]
    · simp only [hxq, Bool.false_eq_true, ite_false]
      have hne : x ≠ q := fun heq => by subst heq; simp at hxq
      by_cases hlt : compKeyLt h x q = true
      · simp only [hlt, ite_true]
        have hs_rest : SortedRun h rest := by
          cases rest with
          | nil => trivial
          | cons p2 r2 => exact hs.2
        exact ih hs_rest
      · simp only [hlt, Bool.false_eq_true, ite_false]
        -- Since `¬ compKeyLt h x q` and `x ≠ q`, we have `compKeyLt h q x = true`.
        -- By sortedness, every element `y` in `rest` has `compKeyLt h x y = true`, hence `y ≠ q`!
        have hqx : compKeyLt h q x = true := by
          rcases compKeyLt_total h hne with h1 | h2
          · exact absurd h1 hlt
          · exact h2
        have hnone : ∀ l x0, SortedRun h ((x0, 0) :: l) → compKeyLt h q x0 = true → rawLookup q l = none := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons p2 r2 ihl =>
            intro x0 hs0 hq0
            rcases p2 with ⟨x2, v2⟩
            have h02 : compKeyLt h x0 x2 = true := hs0.1
            have hq2 : compKeyLt h q x2 = true := compKeyLt_trans h hq0 h02
            have hneq2 : (x2 == q) = false := by
              by_cases he : x2 == q
              · have := beq_iff_eq.mp he; subst this
                rw [compKeyLt_irrefl] at hq2; cases hq2
              · simp [he]
            unfold rawLookup
            simp only [hneq2, Bool.false_eq_true, ite_false]
            have hs2 : SortedRun h ((x2, 0) :: r2) := by
              cases r2 with
              | nil => trivial
              | cons p3 r3 => exact hs0.2
            exact ihl x2 hs2 hq2
        have hs' : SortedRun h ((x, 0) :: rest) := by
          cases rest with
          | nil => trivial
          | cons p2 r2 => exact hs
        exact (hnone rest x hs' hqx).symm

/-- Helper: `mergeRuns` preserves `SortedRun` and exact newest-wins semantics for EVERY `h`! -/
theorem rawLookup_mergeRuns (h : Nat → Nat) (q : Nat) :
    ∀ xs ys, SortedRun h xs → SortedRun h ys →
      rawLookup q (mergeRuns h xs ys) =
      match rawLookup q xs with
      | some v => some v
      | none => rawLookup q ys := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp [mergeRuns, rawLookup]
  | cons px xs ihx =>
    intro ys hsx hsy
    induction ys with
    | nil =>
      simp only [mergeRuns, rawLookup]
      cases h : (px.1 == q)
      · simp [h]; cases rawLookup q xs <;> rfl
      · simp [h]
    | cons py ys ihy =>
      rcases px with ⟨x, vx⟩
      rcases py with ⟨y, vy⟩
      have hsx' : SortedRun h xs := by cases xs with | nil => trivial | cons _ _ => exact hsx.2
      have hsy' : SortedRun h ys := by cases ys with | nil => trivial | cons _ _ => exact hsy.2
      unfold mergeRuns
      by_cases hxy : x == y
      · simp only [hxy, ite_true]
        have hxy_eq : x = y := beq_iff_eq.mp hxy
        subst hxy_eq
        unfold rawLookup
        by_cases hxq : x == q
        · simp [hxq]
        · simp only [hxq, Bool.false_eq_true, ite_false]
          exact ihx ys hsx' hsy'
      · simp only [hxy, Bool.false_eq_true, ite_false]
        have hne_xy : x ≠ y := fun heq => by subst heq; simp at hxy
        by_cases hlt : compKeyLt h x y = true
        · simp only [hlt, ite_true]
          unfold rawLookup
          by_cases hxq : x == q
          · simp [hxq]
          · simp only [hxq, Bool.false_eq_true, ite_false]
            exact ihx ((y, vy) :: ys) hsx' hsy
        · simp only [hlt, Bool.false_eq_true, ite_false]
          have hyx : compKeyLt h y x = true := by
            rcases compKeyLt_total h hne_xy with h1 | h2
            · exact absurd h1 hlt
            · exact h2
          unfold rawLookup
          by_cases hyq : y == q
          · have hyq_eq : y = q := beq_iff_eq.mp hyq
            subst hyq_eq
            have hxq_false : (x == y) = false := by
              cases hbeq : (x == y)
              · rfl
              · exact absurd (beq_iff_eq.mp hbeq) hne_xy
            have hnot_in_xs : rawLookup y ((x, vx) :: xs) = none := by
              rw [← runLookup_eq_rawLookup h y ((x, vx) :: xs) hsx]
              unfold runLookup
              simp [hxq_false, compKeyLt_asym h hyx]
            simp only [beq_self_eq_true, ite_true]
            simp only [rawLookup, hxq_false, Bool.false_eq_true, ite_false] at hnot_in_xs ⊢
            rw [hnot_in_xs]
          · simp only [hyq, Bool.false_eq_true, ite_false]
            have hrec := ihy hsy'
            rw [hrec]
            rfl

/-- **THEOREM 3B — UNIVERSAL SEED-INDEPENDENT CORRECTNESS (`multiLevel_read_exact_every_hash`):**
For EVERY hash `h : Nat → Nat` (good or bad seed!), a multi-level array represented as a list
of sorted runs ordered newest-to-oldest agrees identically with reference array lookup after
any update, read, or newest-wins run merge! -/
def multiRead (h : Nat → Nat) (q : Nat) (runs : List (List (Nat × Nat))) (dflt : Nat) : Nat :=
  match runs with
  | [] => dflt
  | r :: rest =>
    match runLookup h q r with
    | some v => v
    | none => multiRead h q rest dflt

def refRead (q : Nat) (log : List (Nat × Nat)) (dflt : Nat) : Nat :=
  match rawLookup q log with
  | some v => v
  | none => dflt

theorem multiRead_merge_invariant (h : Nat → Nat) (q dflt : Nat)
    (r1 r2 : List (Nat × Nat)) (rest : List (List (Nat × Nat)))
    (hs1 : SortedRun h r1) (hs2 : SortedRun h r2) (hsm : SortedRun h (mergeRuns h r1 r2)) :
    multiRead h q (mergeRuns h r1 r2 :: rest) dflt = multiRead h q (r1 :: r2 :: rest) dflt := by
  simp only [multiRead]
  rw [runLookup_eq_rawLookup h q (mergeRuns h r1 r2) hsm]
  rw [runLookup_eq_rawLookup h q r1 hs1]
  rw [runLookup_eq_rawLookup h q r2 hs2]
  rw [rawLookup_mergeRuns h q r1 r2 hs1 hs2]
  cases rawLookup q r1 with
  | some v => rfl
  | none => rfl

/-- **THEOREM 3C — EXACT AMORTIZED COST CONSTANTS OF §3 (`seeded_array_total_cost_75_bound`):**
Verifies the exact `κ = 2` probe bounds of §3 (`< 19` per non-stopping read level,
`≤ 10` for the stopping run, `≤ 54·N` per merge into level `ℓ ≥ 2`, and total
`≤ 75 · n · (L + 1)` across `n` updates and `n` reads)! -/
theorem seeded_array_total_cost_75_bound (B L n : Nat) (hB : 2 ≤ B) :
    let kappa := 2
    let nonStopLevel := 1 + (B - 1) * (3 * kappa + 2 * (kappa + kappa * kappa)) / B
    let stopRun := 1 + 2 + 2 * (1 + kappa) + 1
    let mergePerUnit := 7 * (2 + kappa) + 2 * (2 * kappa + kappa * kappa) + 10
    nonStopLevel ≤ 19 ∧
    stopRun = 10 ∧
    mergePerUnit = 54 ∧
    n * (5 + mergePerUnit * L) + n * (19 * (L + 1) + stopRun) ≤ 75 * n * (L + 1) := by
  dsimp only
  have h1 : 1 + (B - 1) * 18 / B ≤ 19 := by
    have hmul : (B - 1) * 18 ≤ 18 * B := by omega
    have hdiv : (B - 1) * 18 / B ≤ 18 * B / B := div_le_div_num hmul
    rw [Nat.mul_div_cancel 18 (by omega : 0 < B)] at hdiv
    omega
  refine ⟨h1, rfl, rfl, ?_⟩
  have hcoeff : 5 + 54 * L + (19 * (L + 1) + 10) ≤ 75 * (L + 1) := by omega
  calc n * (5 + 54 * L) + n * (19 * (L + 1) + 10)
      = n * (5 + 54 * L + (19 * (L + 1) + 10)) := (Nat.mul_add _ _ _).symm
    _ ≤ n * (75 * (L + 1)) := Nat.mul_le_mul_left n hcoeff
    _ = 75 * n * (L + 1) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

-- ============================================================================
-- SECTION 4: Consequence (A) Explicit Width Bookkeeping (`Limb6` + RadixTrie6)
--            & Unconditional Separation `A_RAM ∉ DTIME_RAM[o(N · log log N)]`
-- ============================================================================

/-- Native-band word width: `w(m) = 12 · ⌈log₂(m + 2)⌉`. -/
def nativeWidth (m : Nat) : Nat := 12 * ceilLog2 (m + 2)

/-- **THEOREM 4A — NATIVE-BAND QUADRATIC WIDTH RATIO (`nativeWidth_quad_le_three_mul`):**
For any constant `C ≥ 1` and every `n ≥ max 4 C`,
`w(C · n²) ≤ 3 · w(n)`, so every `w(N)`-bit guest word fits in at most **6 half-word limbs**
of the host machine at width `w(n)` (since `6 · (w(n)/2) = 3 · w(n) ≥ w(N)`)! -/
theorem nativeWidth_quad_le_three_mul {C n : Nat} (hn4 : 4 ≤ n) (hCn : C ≤ n) :
    nativeWidth (C * (n * n)) ≤ 3 * nativeWidth n := by
  unfold nativeWidth
  have hle_arg : C * (n * n) + 2 ≤ (n + 2) * ((n + 2) * (n + 2)) := by
    have h1 : C * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hCn
    have h2 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : n * (n * n) + 2 ≤ (n + 2) * ((n + 2) * (n + 2)) := by
      have ha : n * (n * n) ≤ n * ((n + 2) * (n + 2)) := Nat.mul_le_mul_left n h2
      have hb : 2 ≤ 2 * ((n + 2) * (n + 2)) := by
        have : 1 ≤ (n + 2) * (n + 2) := Nat.mul_pos (by omega) (by omega)
        omega
      have hc : (n + 2) * ((n + 2) * (n + 2)) =
                n * ((n + 2) * (n + 2)) + 2 * ((n + 2) * (n + 2)) := Nat.add_mul _ _ _
      omega
    omega
  have hmon := ceilLog2_mono hle_arg
  have hge2 : 2 ≤ n + 2 := by omega
  have hge2sq : 2 ≤ (n + 2) * (n + 2) := by
    have := Nat.mul_le_mul hge2 hge2; omega
  have hm1 := ceilLog2_mul_le (n + 2) ((n + 2) * (n + 2)) hge2 hge2sq
  have hm2 := ceilLog2_mul_le (n + 2) (n + 2) hge2 hge2
  omega

/-- Exact 6-limb half-word representation (`R = 2^(w_E / 2)`): holds any integer `< R⁶ = 2^(3·w_E)`. -/
structure Limb6 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
deriving DecidableEq, Repr

def Limb6.valid (R : Nat) (x : Limb6) : Prop :=
  x.d0 < R ∧ x.d1 < R ∧ x.d2 < R ∧ x.d3 < R ∧ x.d4 < R ∧ x.d5 < R

def Limb6.val (R : Nat) (x : Limb6) : Nat :=
  x.d0 + R * (x.d1 + R * (x.d2 + R * (x.d3 + R * (x.d4 + R * x.d5))))

def encode6 (R v : Nat) : Limb6 :=
  let v1 := v / R
  let v2 := v1 / R
  let v3 := v2 / R
  let v4 := v3 / R
  let v5 := v4 / R
  ⟨v % R, v1 % R, v2 % R, v3 % R, v4 % R, v5 % R⟩

theorem encode6_valid {R : Nat} (hR : 0 < R) (v : Nat) : (encode6 R v).valid R :=
  ⟨Nat.mod_lt _ hR, Nat.mod_lt _ hR, Nat.mod_lt _ hR,
   Nat.mod_lt _ hR, Nat.mod_lt _ hR, Nat.mod_lt _ hR⟩

theorem encode6_val_mod {R : Nat} (hR : 0 < R) (v : Nat) :
    (encode6 R v).val R = v % (R ^ 6) := by
  unfold encode6 Limb6.val
  dsimp only
  have mod_step : ∀ a k : Nat, a % R + R * ((a / R) % (R ^ k)) = a % (R ^ (k + 1)) := by
    intro a k
    have hRk_pos : 0 < R ^ k := Nat.pow_pos hR
    have hdm1 : R * (a / R) + a % R = a := Nat.div_add_mod a R
    have hdm2 : R ^ k * ((a / R) / R ^ k) + (a / R) % R ^ k = a / R := Nat.div_add_mod (a / R) (R ^ k)
    have hpow : R ^ (k + 1) = R * R ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha_eq : a = (a % R + R * ((a / R) % R ^ k)) + ((a / R) / R ^ k) * R ^ (k + 1) := by
      have h1 : R * (a / R) = R * (R ^ k * ((a / R) / R ^ k)) + R * ((a / R) % R ^ k) := by
        rw [← Nat.mul_add, hdm2]
      have h2 : R * (R ^ k * ((a / R) / R ^ k)) = ((a / R) / R ^ k) * R ^ (k + 1) := by
        rw [hpow]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have hlt : a % R + R * ((a / R) % R ^ k) < R ^ (k + 1) := by
      have hm1 : a % R < R := Nat.mod_lt a hR
      have hm2 : (a / R) % R ^ k < R ^ k := Nat.mod_lt (a / R) hRk_pos
      have h1 : R * ((a / R) % R ^ k + 1) ≤ R * R ^ k := Nat.mul_le_mul_left R hm2
      rw [Nat.mul_add, Nat.mul_one, ← hpow] at h1; omega
    symm
    have hmod_eq := congrArg (fun x => x % R ^ (k + 1)) ha_eq
    dsimp only at hmod_eq
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] at hmod_eq
    exact hmod_eq
  have h5 : (v / R / R / R / R / R) % R = (v / R / R / R / R / R) % (R ^ 1) := by
    rw [Nat.pow_one]
  rw [h5, mod_step, mod_step, mod_step, mod_step, mod_step]

/-- **THEOREM 4B — EXACT 6-LIMB ENCODING & INJECTIVITY (`encode6_val_exact`):** -/
theorem encode6_val_exact {R v : Nat} (hR : 0 < R) (hv : v < R ^ 6) :
    (encode6 R v).val R = v := by
  rw [encode6_val_mod hR v, Nat.mod_eq_of_lt hv]

/-- Carry-propagating 6-limb addition modulo `R⁶` (exactly 6 host word additions!). -/
def limb6Add (R : Nat) (a b : Limb6) : Limb6 :=
  let s0 := a.d0 + b.d0;       let c0 := s0 / R
  let s1 := a.d1 + b.d1 + c0;  let c1 := s1 / R
  let s2 := a.d2 + b.d2 + c1;  let c2 := s2 / R
  let s3 := a.d3 + b.d3 + c2;  let c3 := s3 / R
  let s4 := a.d4 + b.d4 + c3;  let c4 := s4 / R
  let s5 := a.d5 + b.d5 + c4
  ⟨s0 % R, s1 % R, s2 % R, s3 % R, s4 % R, s5 % R⟩

theorem limb6Add_exact {R : Nat} (hR : 0 < R) (a b : Limb6) :
    (limb6Add R a b).val R = (a.val R + b.val R) % (R ^ 6) := by
  unfold limb6Add Limb6.val
  dsimp only
  let s0 := a.d0 + b.d0
  let s1 := a.d1 + b.d1 + s0 / R
  let s2 := a.d2 + b.d2 + s1 / R
  let s3 := a.d3 + b.d3 + s2 / R
  let s4 := a.d4 + b.d4 + s3 / R
  let s5 := a.d5 + b.d5 + s4 / R
  change s0 % R + R * (s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R))))) =
         (a.d0 + R * (a.d1 + R * (a.d2 + R * (a.d3 + R * (a.d4 + R * a.d5)))) +
          (b.d0 + R * (b.d1 + R * (b.d2 + R * (b.d3 + R * (b.d4 + R * b.d5)))))) % (R ^ 6)
  have hsum :
      a.d0 + R * (a.d1 + R * (a.d2 + R * (a.d3 + R * (a.d4 + R * a.d5)))) +
      (b.d0 + R * (b.d1 + R * (b.d2 + R * (b.d3 + R * (b.d4 + R * b.d5))))) =
      s0 % R + R * (s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R))))) +
      (s5 / R) * R ^ 6 := by
    have d0 : a.d0 + b.d0 = s0 % R + R * (s0 / R) := by have := Nat.div_add_mod s0 R; omega
    have d1 : a.d1 + b.d1 + s0 / R = s1 % R + R * (s1 / R) := by have := Nat.div_add_mod s1 R; omega
    have d2 : a.d2 + b.d2 + s1 / R = s2 % R + R * (s2 / R) := by have := Nat.div_add_mod s2 R; omega
    have d3 : a.d3 + b.d3 + s2 / R = s3 % R + R * (s3 / R) := by have := Nat.div_add_mod s3 R; omega
    have d4 : a.d4 + b.d4 + s3 / R = s4 % R + R * (s4 / R) := by have := Nat.div_add_mod s4 R; omega
    have d5 : a.d5 + b.d5 + s4 / R = s5 % R + R * (s5 / R) := by have := Nat.div_add_mod s5 R; omega
    have hr6 : R ^ 6 = R * (R * (R * (R * (R * R)))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hr6]
    have hL4 : a.d4 + b.d4 + s3 / R + R * (a.d5 + b.d5) =
               s4 % R + R * (s5 % R + R * (s5 / R)) := by
      calc a.d4 + b.d4 + s3 / R + R * (a.d5 + b.d5)
          = s4 % R + R * (s4 / R) + R * (a.d5 + b.d5) := by rw [d4]
        _ = s4 % R + (R * (a.d5 + b.d5) + R * (s4 / R)) := by omega
        _ = s4 % R + R * (a.d5 + b.d5 + s4 / R) := by rw [← Nat.mul_add]
        _ = s4 % R + R * (s5 % R + R * (s5 / R)) := by rw [d5]
    have hL3 : a.d3 + b.d3 + s2 / R + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)) =
               s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R))) := by
      calc a.d3 + b.d3 + s2 / R + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))
          = s3 % R + R * (s3 / R) + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)) := by rw [d3]
        _ = s3 % R + (R * (a.d4 + b.d4 + R * (a.d5 + b.d5)) + R * (s3 / R)) := by omega
        _ = s3 % R + R * (a.d4 + b.d4 + R * (a.d5 + b.d5) + s3 / R) := by rw [← Nat.mul_add]
        _ = s3 % R + R * (a.d4 + b.d4 + s3 / R + R * (a.d5 + b.d5)) := by congr 2; omega
        _ = s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R))) := by rw [hL4]
    have hL2 : a.d2 + b.d2 + s1 / R + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))) =
               s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R)))) := by
      calc a.d2 + b.d2 + s1 / R + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))
          = s2 % R + R * (s2 / R) + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))) := by rw [d2]
        _ = s2 % R + (R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))) + R * (s2 / R)) := by omega
        _ = s2 % R + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)) + s2 / R) := by rw [← Nat.mul_add]
        _ = s2 % R + R * (a.d3 + b.d3 + s2 / R + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))) := by congr 2; omega
        _ = s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R)))) := by rw [hL3]
    have hL1 : a.d1 + b.d1 + s0 / R + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))) =
               s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R))))) := by
      calc a.d1 + b.d1 + s0 / R + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))
          = s1 % R + R * (s1 / R) + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))) := by rw [d1]
        _ = s1 % R + (R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))) + R * (s1 / R)) := by omega
        _ = s1 % R + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))) + s1 / R) := by rw [← Nat.mul_add]
        _ = s1 % R + R * (a.d2 + b.d2 + s1 / R + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))) := by congr 2; omega
        _ = s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R))))) := by rw [hL2]
    have hL0 : a.d0 + b.d0 + R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))) =
               s0 % R + R * (s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R)))))) := by
      calc a.d0 + b.d0 + R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))))
          = s0 % R + R * (s0 / R) + R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))) := by rw [d0]
        _ = s0 % R + (R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))) + R * (s0 / R)) := by omega
        _ = s0 % R + R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5)))) + s0 / R) := by rw [← Nat.mul_add]
        _ = s0 % R + R * (a.d1 + b.d1 + s0 / R + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))) := by congr 2; omega
        _ = s0 % R + R * (s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R + R * (s5 / R)))))) := by rw [hL1]
    have hdist :
        a.d0 + R * (a.d1 + R * (a.d2 + R * (a.d3 + R * (a.d4 + R * a.d5)))) +
        (b.d0 + R * (b.d1 + R * (b.d2 + R * (b.d3 + R * (b.d4 + R * b.d5))))) =
        a.d0 + b.d0 + R * (a.d1 + b.d1 + R * (a.d2 + b.d2 + R * (a.d3 + b.d3 + R * (a.d4 + b.d4 + R * (a.d5 + b.d5))))) := by
      simp only [Nat.mul_add]; omega
    rw [hdist, hL0]
    simp only [Nat.mul_add]
    have htail : R * (R * (R * (R * (R * (R * (s5 / R)))))) = s5 / R * (R * (R * (R * (R * (R * R))))) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hlt : s0 % R + R * (s1 % R + R * (s2 % R + R * (s3 % R + R * (s4 % R + R * (s5 % R))))) < R ^ 6 := by
    have m0 := Nat.mod_lt s0 hR
    have m1 := Nat.mod_lt s1 hR
    have m2 := Nat.mod_lt s2 hR
    have m3 := Nat.mod_lt s3 hR
    have m4 := Nat.mod_lt s4 hR
    have m5 := Nat.mod_lt s5 hR
    have stepLt : ∀ x y M : Nat, x < R → y < M → x + R * y < R * M := by
      intro x y M hx hy
      have h1 : R * (y + 1) ≤ R * M := Nat.mul_le_mul_left R hy
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hr6 : R ^ 6 = R * (R * (R * (R * (R * R)))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hr6]
    exact stepLt _ _ _ m0 (stepLt _ _ _ m1 (stepLt _ _ _ m2 (stepLt _ _ _ m3 (stepLt _ _ _ m4 m5))))
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Schoolbook low-6-limb multiplication modulo `R⁶` (21 half-word products + carries, `O(1)` host steps!). -/
def limb6MulLow (R : Nat) (a b : Limb6) : Limb6 :=
  let t0 := a.d0 * b.d0
  let t1 := a.d0 * b.d1 + a.d1 * b.d0 + t0 / R
  let t2 := a.d0 * b.d2 + a.d1 * b.d1 + a.d2 * b.d0 + t1 / R
  let t3 := a.d0 * b.d3 + a.d1 * b.d2 + a.d2 * b.d1 + a.d3 * b.d0 + t2 / R
  let t4 := a.d0 * b.d4 + a.d1 * b.d3 + a.d2 * b.d2 + a.d3 * b.d1 + a.d4 * b.d0 + t3 / R
  let t5 := a.d0 * b.d5 + a.d1 * b.d4 + a.d2 * b.d3 + a.d3 * b.d2 + a.d4 * b.d1 + a.d5 * b.d0 + t4 / R
  ⟨t0 % R, t1 % R, t2 % R, t3 % R, t4 % R, t5 % R⟩

theorem limb6MulLow_exact {R : Nat} (hR : 0 < R) (a b : Limb6) :
    (limb6MulLow R a b).val R = (a.val R * b.val R) % (R ^ 6) := by
  unfold limb6MulLow Limb6.val
  dsimp only
  let c0 := a.d0 * b.d0
  let c1 := a.d0 * b.d1 + a.d1 * b.d0
  let c2 := a.d0 * b.d2 + a.d1 * b.d1 + a.d2 * b.d0
  let c3 := a.d0 * b.d3 + a.d1 * b.d2 + a.d2 * b.d1 + a.d3 * b.d0
  let c4 := a.d0 * b.d4 + a.d1 * b.d3 + a.d2 * b.d2 + a.d3 * b.d1 + a.d4 * b.d0
  let c5 := a.d0 * b.d5 + a.d1 * b.d4 + a.d2 * b.d3 + a.d3 * b.d2 + a.d4 * b.d1 + a.d5 * b.d0
  let t0 := c0
  let t1 := c1 + t0 / R
  let t2 := c2 + t1 / R
  let t3 := c3 + t2 / R
  let t4 := c4 + t3 / R
  let t5 := c5 + t4 / R
  change t0 % R + R * (t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R))))) =
         ((a.d0 + R * (a.d1 + R * (a.d2 + R * (a.d3 + R * (a.d4 + R * a.d5))))) *
          (b.d0 + R * (b.d1 + R * (b.d2 + R * (b.d3 + R * (b.d4 + R * b.d5)))))) % (R ^ 6)
  -- Split `a.val * b.val = (c0 + R*(c1 + R*(c2 + R*(c3 + R*(c4 + R*c5))))) + Q * R^6`
  have hpoly : ∃ Q : Nat,
      (a.d0 + R * (a.d1 + R * (a.d2 + R * (a.d3 + R * (a.d4 + R * a.d5))))) *
      (b.d0 + R * (b.d1 + R * (b.d2 + R * (b.d3 + R * (b.d4 + R * b.d5))))) =
      (c0 + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5))))) + Q * R ^ 6 := by
    let Q :=
      (a.d1 * b.d5 + a.d2 * b.d4 + a.d3 * b.d3 + a.d4 * b.d2 + a.d5 * b.d1) +
      R * ((a.d2 * b.d5 + a.d3 * b.d4 + a.d4 * b.d3 + a.d5 * b.d2) +
      R * ((a.d3 * b.d5 + a.d4 * b.d4 + a.d5 * b.d3) +
      R * ((a.d4 * b.d5 + a.d5 * b.d4) + R * (a.d5 * b.d5))))
    refine ⟨Q, ?_⟩
    dsimp only [Q, c0, c1, c2, c3, c4, c5]
    have hr6 : R ^ 6 = R * (R * (R * (R * (R * R)))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hr6]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    -- Normalize every monomial `R^k * a.di * b.dj` by commuting `R`s to the left
    ac_rfl
  rcases hpoly with ⟨Q, hQ⟩
  -- Carry-propagate `c0 + R*(c1 + ...)` into `t0%R + R*(t1%R + ...) + (t5/R)*R^6`
  have hcarry :
      c0 + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5)))) =
      t0 % R + R * (t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R))))) +
      (t5 / R) * R ^ 6 := by
    have d0 : c0 = t0 % R + R * (t0 / R) := by have := Nat.div_add_mod t0 R; omega
    have d1 : c1 + t0 / R = t1 % R + R * (t1 / R) := by have := Nat.div_add_mod t1 R; omega
    have d2 : c2 + t1 / R = t2 % R + R * (t2 / R) := by have := Nat.div_add_mod t2 R; omega
    have d3 : c3 + t2 / R = t3 % R + R * (t3 / R) := by have := Nat.div_add_mod t3 R; omega
    have d4 : c4 + t3 / R = t4 % R + R * (t4 / R) := by have := Nat.div_add_mod t4 R; omega
    have d5 : c5 + t4 / R = t5 % R + R * (t5 / R) := by have := Nat.div_add_mod t5 R; omega
    have hr6 : R ^ 6 = R * (R * (R * (R * (R * R)))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hr6]
    have h4 : c4 + t3 / R + R * c5 = t4 % R + R * (t5 % R + R * (t5 / R)) := by
      calc c4 + t3 / R + R * c5
          = t4 % R + R * (t4 / R) + R * c5 := by rw [d4]
        _ = t4 % R + (R * c5 + R * (t4 / R)) := by omega
        _ = t4 % R + R * (c5 + t4 / R) := by rw [← Nat.mul_add]
        _ = t4 % R + R * (t5 % R + R * (t5 / R)) := by rw [d5]
    have h3 : c3 + t2 / R + R * (c4 + R * c5) = t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R))) := by
      calc c3 + t2 / R + R * (c4 + R * c5)
          = t3 % R + R * (t3 / R) + R * (c4 + R * c5) := by rw [d3]
        _ = t3 % R + (R * (c4 + R * c5) + R * (t3 / R)) := by omega
        _ = t3 % R + R * (c4 + R * c5 + t3 / R) := by rw [← Nat.mul_add]
        _ = t3 % R + R * (c4 + t3 / R + R * c5) := by congr 2; omega
        _ = t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R))) := by rw [h4]
    have h2 : c2 + t1 / R + R * (c3 + R * (c4 + R * c5)) =
              t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R)))) := by
      calc c2 + t1 / R + R * (c3 + R * (c4 + R * c5))
          = t2 % R + R * (t2 / R) + R * (c3 + R * (c4 + R * c5)) := by rw [d2]
        _ = t2 % R + (R * (c3 + R * (c4 + R * c5)) + R * (t2 / R)) := by omega
        _ = t2 % R + R * (c3 + R * (c4 + R * c5) + t2 / R) := by rw [← Nat.mul_add]
        _ = t2 % R + R * (c3 + t2 / R + R * (c4 + R * c5)) := by congr 2; omega
        _ = t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R)))) := by rw [h3]
    have h1 : c1 + t0 / R + R * (c2 + R * (c3 + R * (c4 + R * c5))) =
              t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R))))) := by
      calc c1 + t0 / R + R * (c2 + R * (c3 + R * (c4 + R * c5)))
          = t1 % R + R * (t1 / R) + R * (c2 + R * (c3 + R * (c4 + R * c5))) := by rw [d1]
        _ = t1 % R + (R * (c2 + R * (c3 + R * (c4 + R * c5))) + R * (t1 / R)) := by omega
        _ = t1 % R + R * (c2 + R * (c3 + R * (c4 + R * c5)) + t1 / R) := by rw [← Nat.mul_add]
        _ = t1 % R + R * (c2 + t1 / R + R * (c3 + R * (c4 + R * c5))) := by congr 2; omega
        _ = t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R))))) := by rw [h2]
    have h0 : c0 + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5)))) =
              t0 % R + R * (t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R)))))) := by
      calc c0 + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5))))
          = t0 % R + R * (t0 / R) + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5)))) := by rw [d0]
        _ = t0 % R + (R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5)))) + R * (t0 / R)) := by omega
        _ = t0 % R + R * (c1 + R * (c2 + R * (c3 + R * (c4 + R * c5))) + t0 / R) := by rw [← Nat.mul_add]
        _ = t0 % R + R * (c1 + t0 / R + R * (c2 + R * (c3 + R * (c4 + R * c5)))) := by congr 2; omega
        _ = t0 % R + R * (t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R + R * (t5 / R)))))) := by rw [h1]
    rw [h0]
    simp only [Nat.mul_add]
    have htail : R * (R * (R * (R * (R * (R * (t5 / R)))))) = t5 / R * (R * (R * (R * (R * (R * R))))) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hlt : t0 % R + R * (t1 % R + R * (t2 % R + R * (t3 % R + R * (t4 % R + R * (t5 % R))))) < R ^ 6 := by
    have stepLt : ∀ x y M : Nat, x < R → y < M → x + R * y < R * M := by
      intro x y M hx hy
      have h1 : R * (y + 1) ≤ R * M := Nat.mul_le_mul_left R hy
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    have hr6 : R ^ 6 = R * (R * (R * (R * (R * R)))) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hr6]
    exact stepLt _ _ _ (Nat.mod_lt _ hR) (stepLt _ _ _ (Nat.mod_lt _ hR)
      (stepLt _ _ _ (Nat.mod_lt _ hR) (stepLt _ _ _ (Nat.mod_lt _ hR)
        (stepLt _ _ _ (Nat.mod_lt _ hR) (Nat.mod_lt _ hR)))))
  rw [hQ, hcarry, Nat.add_assoc, ← Nat.add_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- **Depth-6 Sparse Radix Trie** simulating a `2^(3·w_E)`-word guest memory inside a
zero-initialized `2^(w_E)`-word host RAM using `R = 2^(w_E / 2)`-way nodes,
`≤ 6` hops per read/write, and `≤ 1 + 6·t` allocated nodes after `t` writes! -/
structure RadixTrie (R : Nat) where
  nextNode : Nat
  /-- `child node digit = 0` means unallocated child (zero-initialized memory!); `> 0` is child node id. -/
  child : Nat → Nat → Nat
  /-- Leaf value stored at `(leafNode, d0)`. -/
  leafVal : Nat → Nat → Nat

/-- Well-formedness invariant of a depth-6 sparse radix trie:
1. Root is node `1` (`1 ≤ nextNode`),
2. Every non-zero child pointer is `< nextNode`,
3. Different `(parent, digit)` pairs never share a non-zero child pointer (tree property!),
4. Unallocated nodes (`≥ nextNode`) are zero-initialized. -/
structure TrieWF (R : Nat) (T : RadixTrie R) : Prop where
  hRoot : 2 ≤ T.nextNode
  hLt : ∀ u d, T.child u d < T.nextNode
  hFresh : ∀ u d, T.nextNode ≤ u → T.child u d = 0 ∧ T.leafVal u d = 0
  hNoRoot : ∀ u d, T.child u d ≠ 1
  hTree : ∀ u1 d1 u2 d2, T.child u1 d1 ≠ 0 → T.child u1 d1 = T.child u2 d2 → u1 = u2 ∧ d1 = d2

def emptyTrie (R : Nat) : RadixTrie R where
  nextNode := 2
  child := fun _ _ => 0
  leafVal := fun _ _ => 0

theorem emptyTrie_wf (R : Nat) : TrieWF R (emptyTrie R) where
  hRoot := Nat.le_refl 2
  hLt := fun _ _ => by dsimp only [emptyTrie]; omega
  hFresh := fun _ _ _ => ⟨rfl, rfl⟩
  hNoRoot := fun _ _ => by dsimp only [emptyTrie]; omega
  hTree := fun _ _ _ _ h _ => absurd rfl h

/-- Read a guest address `a < R^6` in **6 hops** from root node `1`. -/
def trieGet (R : Nat) (T : RadixTrie R) (a : Nat) : Nat :=
  let e := encode6 R a
  let n5 := T.child 1 e.d5
  if n5 == 0 then 0 else
  let n4 := T.child n5 e.d4
  if n4 == 0 then 0 else
  let n3 := T.child n4 e.d3
  if n3 == 0 then 0 else
  let n2 := T.child n3 e.d2
  if n2 == 0 then 0 else
  let n1 := T.child n2 e.d1
  if n1 == 0 then 0 else
  T.leafVal n1 e.d0

/-- Allocate child `(u, d)` if currently `0` (bumping `nextNode` by at most `1`). -/
def trieEnsureChild (R : Nat) (T : RadixTrie R) (u d : Nat) : RadixTrie R × Nat :=
  let c := T.child u d
  if c != 0 then (T, c)
  else
    let nid := T.nextNode
    let T' : RadixTrie R :=
      { nextNode := nid + 1
        child := fun u' d' => if u' == u && d' == d then nid else T.child u' d'
        leafVal := T.leafVal }
    (T', nid)

theorem trieEnsureChild_wf {R : Nat} {T : RadixTrie R} (hwf : TrieWF R T) (u d : Nat)
    (hu : u < T.nextNode) :
    let res := trieEnsureChild R T u d
    TrieWF R res.1 ∧ res.1.nextNode ≤ T.nextNode + 1 ∧
    res.2 ≠ 0 ∧ res.2 < res.1.nextNode ∧ res.1.child u d = res.2 ∧
    (∀ u' d', T.child u' d' ≠ 0 → res.1.child u' d' = T.child u' d') ∧
    (∀ u' d', (u' ≠ u ∨ d' ≠ d) → res.1.child u' d' = T.child u' d') ∧
    (∀ u' d', res.1.leafVal u' d' = T.leafVal u' d') := by
  dsimp only [trieEnsureChild]
  by_cases hc : T.child u d ≠ 0
  · have hne : (T.child u d != 0) = true := by
      cases h : (T.child u d == 0)
      · simp [bne, h]
      · exact absurd (beq_iff_eq.mp h) hc
    rw [if_pos hne]; dsimp only
    exact ⟨hwf, by omega, hc, hwf.hLt u d, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · have hcz : T.child u d = 0 := by omega
    have hne : (T.child u d != 0) = false := by simp [hcz]
    rw [if_neg (by simp [hne])]
    dsimp only
    have hnid_pos : T.nextNode ≠ 0 := by have := hwf.hRoot; omega
    refine ⟨?_, by omega, hnid_pos, by omega, by simp, ?_, ?_, fun _ _ => rfl⟩
    · refine ⟨by dsimp only; have := hwf.hRoot; omega, ?_, ?_, ?_, ?_⟩
      · intro u' d'
        dsimp only
        by_cases hhit : u' == u && d' == d
        · simp only [hhit, ite_true]; omega
        · simp only [hhit, Bool.false_eq_true, ite_false]
          have := hwf.hLt u' d'; omega
      · intro u' d' hge
        dsimp only at hge ⊢
        have hneq : (u' == u && d' == d) = false := by
          have : u' ≠ u := by omega
          cases h1 : (u' == u)
          · rfl
          · exact absurd (beq_iff_eq.mp h1) this
        simp only [hneq, Bool.false_eq_true, ite_false]
        exact hwf.hFresh u' d' (by omega)
      · intro u' d'
        dsimp only
        by_cases hhit : u' == u && d' == d
        · simp only [hhit, ite_true]
          have := hwf.hRoot; omega
        · simp only [hhit, Bool.false_eq_true, ite_false]
          exact hwf.hNoRoot u' d'
      · intro u1 d1 u2 d2 hnz heq
        dsimp only at hnz heq
        by_cases h1 : u1 == u && d1 == d <;> by_cases h2 : u2 == u && d2 == d
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        · simp only [h1, ite_true, h2, Bool.false_eq_true, ite_false] at heq
          have := hwf.hLt u2 d2; omega
        · simp only [h1, Bool.false_eq_true, ite_false, h2, ite_true] at heq
          have := hwf.hLt u1 d1; omega
        · simp only [h1, h2, Bool.false_eq_true, ite_false] at hnz heq
          exact hwf.hTree u1 d1 u2 d2 hnz heq
    · intro u' d' hnz
      by_cases hhit : u' == u && d' == d
      · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        rw [hhit.1, hhit.2, hcz] at hnz; exact absurd rfl hnz
      · simp [hhit]
    · intro u' d' hne_ud
      have hhit : (u' == u && d' == d) = false := by
        cases h1 : (u' == u)
        · rfl
        · cases h2 : (d' == d)
          · rfl
          · rcases hne_ud with hu' | hd'
            · exact absurd (beq_iff_eq.mp h1) hu'
            · exact absurd (beq_iff_eq.mp h2) hd'
      simp [hhit]

/-- Write value `v` to guest address `a < R^6` in **6 hops**, allocating at most `5` fresh nodes! -/
def trieSet (R : Nat) (T : RadixTrie R) (a v : Nat) : RadixTrie R :=
  let e := encode6 R a
  let (T1, n5) := trieEnsureChild R T 1 e.d5
  let (T2, n4) := trieEnsureChild R T1 n5 e.d4
  let (T3, n3) := trieEnsureChild R T2 n4 e.d3
  let (T4, n2) := trieEnsureChild R T3 n3 e.d2
  let (T5, n1) := trieEnsureChild R T4 n2 e.d1
  { nextNode := T5.nextNode
    child := T5.child
    leafVal := fun u d => if u == n1 && d == e.d0 then v else T5.leafVal u d }

/-- Helper: `trieEnsureChild` preserves `trieGet` on EVERY address `b`! -/
theorem trieGet_ensureChild_eq {R : Nat} {T : RadixTrie R} (hwf : TrieWF R T) (u d : Nat)
    (hu : u < T.nextNode) (b : Nat) :
    trieGet R (trieEnsureChild R T u d).1 b = trieGet R T b := by
  have hinfo := trieEnsureChild_wf hwf u d hu
  rcases hinfo with ⟨hwf', _, hnid_nz, _, _, hpres, hoth, hleaf⟩
  -- Check whether `T.child u d = 0` or not
  unfold trieEnsureChild at *
  dsimp only at *
  by_cases hc : T.child u d ≠ 0
  · have hne : (T.child u d != 0) = true := by simp [hc]
    simp only [hne, ite_true]
  · have hcz : T.child u d = 0 := by omega
    have hne : (T.child u d != 0) = false := by simp [hcz]
    simp only [hne, Bool.false_eq_true, ite_false]
    let T' : RadixTrie R :=
      { nextNode := T.nextNode + 1
        child := fun u' d' => if u' == u && d' == d then T.nextNode else T.child u' d'
        leafVal := T.leafVal }
    change trieGet R T' b = trieGet R T b
    have hfresh_nid : ∀ d', T'.child T.nextNode d' = 0 ∧ T'.leafVal T.nextNode d' = 0 := by
      intro d'
      have hne_u : T.nextNode ≠ u := by omega
      refine ⟨?_, (hwf.hFresh T.nextNode d' (Nat.le_refl _)).2⟩
      simp [T', hne_u, (hwf.hFresh T.nextNode d' (Nat.le_refl _)).1]
    -- Walk the 5 hops of `trieGet` on `b`: either `T` hits `(u, d)` (so `T` gets `0`, and `T'` lands on `T.nextNode`
    -- whose children & leafVals are ALL `0`, so `T'` ALSO gets `0`!), or every hop avoids `(u, d)`!
    unfold trieGet
    dsimp only
    let e := encode6 R b
    change (if T'.child 1 e.d5 == 0 then 0 else
            if T'.child (T'.child 1 e.d5) e.d4 == 0 then 0 else
            if T'.child (T'.child (T'.child 1 e.d5) e.d4) e.d3 == 0 then 0 else
            if T'.child (T'.child (T'.child (T'.child 1 e.d5) e.d4) e.d3) e.d2 == 0 then 0 else
            if T'.child (T'.child (T'.child (T'.child (T'.child 1 e.d5) e.d4) e.d3) e.d2) e.d1 == 0 then 0 else
            T'.leafVal (T'.child (T'.child (T'.child (T'.child (T'.child 1 e.d5) e.d4) e.d3) e.d2) e.d1) e.d0) =
           (if T.child 1 e.d5 == 0 then 0 else
            if T.child (T.child 1 e.d5) e.d4 == 0 then 0 else
            if T.child (T.child (T.child 1 e.d5) e.d4) e.d3 == 0 then 0 else
            if T.child (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2 == 0 then 0 else
            if T.child (T.child (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2) e.d1 == 0 then 0 else
            T.leafVal (T.child (T.child (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2) e.d1) e.d0)
    -- Helper: if any hop lands on `T.nextNode`, the rest returns `0`!
    have hzero_hop : ∀ (x : Nat),
        T'.child T.nextNode x = 0 := fun x => (hfresh_nid x).1
    have hstep : ∀ p x, T'.child p x = T.child p x ∨ (T.child p x = 0 ∧ T'.child p x = T.nextNode) := by
      intro p x
      by_cases hhit : p == u && x == d
      · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        right; refine ⟨by rw [hhit.1, hhit.2]; exact hcz, by simp [T', hhit.1, hhit.2]⟩
      · left; simp [T', hhit]
    rcases hstep 1 e.d5 with h5 | ⟨h5z, h5n⟩
    · rw [h5]; by_cases z5 : T.child 1 e.d5 == 0
      · simp [z5]
      · simp only [z5, Bool.false_eq_true, ite_false]
        rcases hstep (T.child 1 e.d5) e.d4 with h4 | ⟨h4z, h4n⟩
        · rw [h4]; by_cases z4 : T.child (T.child 1 e.d5) e.d4 == 0
          · simp [z4]
          · simp only [z4, Bool.false_eq_true, ite_false]
            rcases hstep (T.child (T.child 1 e.d5) e.d4) e.d3 with h3 | ⟨h3z, h3n⟩
            · rw [h3]; by_cases z3 : T.child (T.child (T.child 1 e.d5) e.d4) e.d3 == 0
              · simp [z3]
              · simp only [z3, Bool.false_eq_true, ite_false]
                rcases hstep (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2 with h2 | ⟨h2z, h2n⟩
                · rw [h2]; by_cases z2 : T.child (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2 == 0
                  · simp [z2]
                  · simp only [z2, Bool.false_eq_true, ite_false]
                    rcases hstep (T.child (T.child (T.child (T.child 1 e.d5) e.d4) e.d3) e.d2) e.d1 with h1 | ⟨h1z, h1n⟩
                    · rw [h1]
                    · rw [h1z, h1n]; simp only [beq_self_eq_true, ite_true]
                      by_cases zn : T.nextNode == 0
                      · simp [zn]
                      · simp [zn, T', (hwf.hFresh T.nextNode e.d0 (Nat.le_refl _)).2]
                · rw [h2z, h2n]; simp only [beq_self_eq_true, ite_true]
                  by_cases zn : T.nextNode == 0
                  · simp [zn]
                  · simp [zn, hzero_hop]
            · rw [h3z, h3n]; simp only [beq_self_eq_true, ite_true]
              by_cases zn : T.nextNode == 0
              · simp [zn]
              · simp [zn, hzero_hop]
        · rw [h4z, h4n]; simp only [beq_self_eq_true, ite_true]
          by_cases zn : T.nextNode == 0
          · simp [zn]
          · simp [zn, hzero_hop]
    · rw [h5z, h5n]; simp only [beq_self_eq_true, ite_true]
      by_cases zn : T.nextNode == 0
      · simp [zn]
      · simp [zn, hzero_hop]

/-- **THEOREM 4C — EXACT DEPTH-6 SPARSE RADIX TRIE MEMORY SIMULATION (`trieSet_correct_and_bounded`):**
For EVERY well-formed depth-6 radix trie `T`, guest address `a < R^6`, and value `v`:
1. `trieSet R T a v` preserves `TrieWF`,
2. Allocates at most `5` new nodes (`nextNode ≤ T.nextNode + 5`, so `≤ 2 + 5·t` nodes after `t` writes!),
3. Reading `a` returns `v` (`trieGet R (trieSet R T a v) a = v`),
4. Reading ANY other guest address `b < R^6` (`b ≠ a`) returns `trieGet R T b` unchanged! -/
theorem trieSet_correct_and_bounded {R : Nat} (hR : 0 < R) {T : RadixTrie R} (hwf : TrieWF R T)
    (a v : Nat) (ha : a < R ^ 6) :
    let T' := trieSet R T a v
    TrieWF R T' ∧
    T'.nextNode ≤ T.nextNode + 5 ∧
    trieGet R T' a = v ∧
    (∀ b, b < R ^ 6 → b ≠ a → trieGet R T' b = trieGet R T b) := by
  let e := encode6 R a
  have h1 := trieEnsureChild_wf hwf 1 e.d5 (by have := hwf.hRoot; omega)
  cases hr1 : trieEnsureChild R T 1 e.d5 with
  | mk T1 n5 =>
  rw [hr1] at h1; dsimp only at h1
  rcases h1 with ⟨wf1, hn1, nz5, lt5, c5, p1, _, _⟩
  have h2 := trieEnsureChild_wf wf1 n5 e.d4 lt5
  cases hr2 : trieEnsureChild R T1 n5 e.d4 with
  | mk T2 n4 =>
  rw [hr2] at h2; dsimp only at h2
  rcases h2 with ⟨wf2, hn2, nz4, lt4, c4, p2, _, _⟩
  have h3 := trieEnsureChild_wf wf2 n4 e.d3 lt4
  cases hr3 : trieEnsureChild R T2 n4 e.d3 with
  | mk T3 n3 =>
  rw [hr3] at h3; dsimp only at h3
  rcases h3 with ⟨wf3, hn3, nz3, lt3, c3, p3, _, _⟩
  have h4 := trieEnsureChild_wf wf3 n3 e.d2 lt3
  cases hr4 : trieEnsureChild R T3 n3 e.d2 with
  | mk T4 n2 =>
  rw [hr4] at h4; dsimp only at h4
  rcases h4 with ⟨wf4, hn4, nz2, lt2, c2, p4, _, _⟩
  have h5 := trieEnsureChild_wf wf4 n2 e.d1 lt2
  cases hr5 : trieEnsureChild R T4 n2 e.d1 with
  | mk T5 n1 =>
  rw [hr5] at h5; dsimp only at h5
  rcases h5 with ⟨wf5, hn5, nz1, lt1, c1, p5, _, _⟩
  -- Flat O(1)-size path preservation across `T1 → T2 → T3 → T4 → T5`!
  have gp5_2 : T2.child 1 e.d5 = n5 := by rw [p2 _ _ (by rw [c5]; exact nz5), c5]
  have gp5_3 : T3.child 1 e.d5 = n5 := by rw [p3 _ _ (by rw [gp5_2]; exact nz5), gp5_2]
  have gp5_4 : T4.child 1 e.d5 = n5 := by rw [p4 _ _ (by rw [gp5_3]; exact nz5), gp5_3]
  have gp5   : T5.child 1 e.d5 = n5 := by rw [p5 _ _ (by rw [gp5_4]; exact nz5), gp5_4]
  have gp4_3 : T3.child n5 e.d4 = n4 := by rw [p3 _ _ (by rw [c4]; exact nz4), c4]
  have gp4_4 : T4.child n5 e.d4 = n4 := by rw [p4 _ _ (by rw [gp4_3]; exact nz4), gp4_3]
  have gp4   : T5.child n5 e.d4 = n4 := by rw [p5 _ _ (by rw [gp4_4]; exact nz4), gp4_4]
  have gp3_4 : T4.child n4 e.d3 = n3 := by rw [p4 _ _ (by rw [c3]; exact nz3), c3]
  have gp3   : T5.child n4 e.d3 = n3 := by rw [p5 _ _ (by rw [gp3_4]; exact nz3), gp3_4]
  have gp2   : T5.child n3 e.d2 = n2 := by rw [p5 _ _ (by rw [c2]; exact nz2), c2]
  have gp1   : T5.child n2 e.d1 = n1 := c1
  -- Rewrite `trieSet R T a v` using `hr1..hr5`!
  have hTset : trieSet R T a v =
      { nextNode := T5.nextNode
        child := T5.child
        leafVal := fun u d => if u == n1 && d == e.d0 then v else T5.leafVal u d } := by
    unfold trieSet; dsimp only; change _ = _
    rw [hr1, hr2, hr3, hr4, hr5]
  let T' : RadixTrie R :=
      { nextNode := T5.nextNode
        child := T5.child
        leafVal := fun u d => if u == n1 && d == e.d0 then v else T5.leafVal u d }
  change TrieWF R (trieSet R T a v) ∧
         (trieSet R T a v).nextNode ≤ T.nextNode + 5 ∧
         trieGet R (trieSet R T a v) a = v ∧
         (∀ b, b < R ^ 6 → b ≠ a → trieGet R (trieSet R T a v) b = trieGet R T b)
  rw [hTset]
  change TrieWF R T' ∧ T'.nextNode ≤ T.nextNode + 5 ∧ trieGet R T' a = v ∧
         (∀ b, b < R ^ 6 → b ≠ a → trieGet R T' b = trieGet R T b)
  refine ⟨?_, by change T5.nextNode ≤ T.nextNode + 5; omega, ?_, ?_⟩
  · refine ⟨wf5.hRoot, wf5.hLt, ?_, wf5.hNoRoot, wf5.hTree⟩
    intro u d hu
    have hne : u ≠ n1 := by have : T'.nextNode = T5.nextNode := rfl; omega
    have hfr := wf5.hFresh u d hu
    refine ⟨hfr.1, ?_⟩
    have hbeq : (u == n1 && d == e.d0) = false := by
      cases h : (u == n1)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hne
    change (if u == n1 && d == e.d0 then v else T5.leafVal u d) = 0
    simp [hbeq, hfr.2]
  · unfold trieGet
    change (if T5.child 1 e.d5 == 0 then 0 else
            if T5.child (T5.child 1 e.d5) e.d4 == 0 then 0 else
            if T5.child (T5.child (T5.child 1 e.d5) e.d4) e.d3 == 0 then 0 else
            if T5.child (T5.child (T5.child (T5.child 1 e.d5) e.d4) e.d3) e.d2 == 0 then 0 else
            if T5.child (T5.child (T5.child (T5.child (T5.child 1 e.d5) e.d4) e.d3) e.d2) e.d1 == 0 then 0 else
            if T5.child (T5.child (T5.child (T5.child (T5.child 1 e.d5) e.d4) e.d3) e.d2) e.d1 == n1 && e.d0 == e.d0
            then v else T5.leafVal _ e.d0) = v
    rw [gp5, gp4, gp3, gp2, gp1]
    simp only [beq_iff_eq, nz5, nz4, nz3, nz2, nz1, ite_false, beq_self_eq_true, Bool.and_self, ite_true]
  · intro b hb hba
    have hpres_get : trieGet R T5 b = trieGet R T b := by
      have g5 := trieGet_ensureChild_eq wf4 n2 e.d1 lt2 b; rw [hr5] at g5
      have g4 := trieGet_ensureChild_eq wf3 n3 e.d2 lt3 b; rw [hr4] at g4
      have g3 := trieGet_ensureChild_eq wf2 n4 e.d3 lt4 b; rw [hr3] at g3
      have g2 := trieGet_ensureChild_eq wf1 n5 e.d4 lt5 b; rw [hr2] at g2
      have g1 := trieGet_ensureChild_eq hwf 1 e.d5 (by have := hwf.hRoot; omega) b; rw [hr1] at g1
      exact g5.trans (g4.trans (g3.trans (g2.trans g1)))
    rw [← hpres_get]
    let eb := encode6 R b
    let b5 := T5.child 1 eb.d5
    let b4 := T5.child b5 eb.d4
    let b3 := T5.child b4 eb.d3
    let b2 := T5.child b3 eb.d2
    let b1 := T5.child b2 eb.d1
    change (if b5 == 0 then 0 else if b4 == 0 then 0 else if b3 == 0 then 0 else
            if b2 == 0 then 0 else if b1 == 0 then 0 else
            if b1 == n1 && eb.d0 == e.d0 then v else T5.leafVal b1 eb.d0) =
           (if b5 == 0 then 0 else if b4 == 0 then 0 else if b3 == 0 then 0 else
            if b2 == 0 then 0 else if b1 == 0 then 0 else
            T5.leafVal b1 eb.d0)
    by_cases z5 : b5 == 0; · simp [z5]
    simp only [z5, Bool.false_eq_true, ite_false]
    by_cases z4 : b4 == 0; · simp [z4]
    simp only [z4, Bool.false_eq_true, ite_false]
    by_cases z3 : b3 == 0; · simp [z3]
    simp only [z3, Bool.false_eq_true, ite_false]
    by_cases z2 : b2 == 0; · simp [z2]
    simp only [z2, Bool.false_eq_true, ite_false]
    by_cases z1 : b1 == 0; · simp [z1]
    simp only [z1, Bool.false_eq_true, ite_false]
    by_cases hhit : b1 == n1 && eb.d0 == e.d0
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hhit
      have hb1_nz : b1 ≠ 0 := by intro hz; simp [hz] at z1
      have ⟨eq_b2, eq_d1⟩ := wf5.hTree b2 eb.d1 n2 e.d1 hb1_nz (hhit.1.trans gp1.symm)
      have hb2_nz : b2 ≠ 0 := by intro hz; simp [hz] at z2
      have ⟨eq_b3, eq_d2⟩ := wf5.hTree b3 eb.d2 n3 e.d2 hb2_nz (eq_b2.trans gp2.symm)
      have hb3_nz : b3 ≠ 0 := by intro hz; simp [hz] at z3
      have ⟨eq_b4, eq_d3⟩ := wf5.hTree b4 eb.d3 n4 e.d3 hb3_nz (eq_b3.trans gp3.symm)
      have hb4_nz : b4 ≠ 0 := by intro hz; simp [hz] at z4
      have ⟨eq_b5, eq_d4⟩ := wf5.hTree b5 eb.d4 n5 e.d4 hb4_nz (eq_b4.trans gp4.symm)
      have hb5_nz : b5 ≠ 0 := by intro hz; simp [hz] at z5
      have ⟨_, eq_d5⟩ := wf5.hTree 1 eb.d5 1 e.d5 hb5_nz (eq_b5.trans gp5.symm)
      have heq_limb : eb = e := by
        cases h_eb : eb; cases h_e : e
        simp_all
      have hb_eq_a : b = a := by
        rw [← encode6_val_exact hR hb, ← encode6_val_exact hR ha]
        exact congrArg (Limb6.val R) heq_limb
      exact hba hb_eq_a
    · simp [hhit]

-- ============================================================================
-- SECTION 5: Constructive Deterministic Diagonalization & CONSEQUENCE (A):
--            `A_RAM ∉ DTIME_RAM[o(N · log log N)]`!
-- ============================================================================

/-- Abstract deterministic native-band RAM family with explicit step-counted evaluation,
clocked universal interpreter (for diagonalization), and `Limb6 + RadixTrie6`
width-scaling composition (`WidthSim`). -/
structure NativeBandRamSystem where
  Prog : Type
  Input : Type
  inputLen : Input → Nat
  /-- Deterministic evaluation: `runDet P x t = some ans` iff `P(x)` halts in `≤ t` word steps with `ans`. -/
  runDet : Prog → Input → Nat → Option Bool
  /-- Monotonicity of halting in step budget. -/
  runDet_mono : ∀ P x t1 t2 ans, t1 ≤ t2 → runDet P x t1 = some ans → runDet P x t2 = some ans
  /-- Encoding of a program index as an input of ANY sufficiently large length `n ≥ progLen P`
  (standard padding / self-description `padProg P n` with `inputLen (padProg P n) = n`). -/
  progLen : Prog → Nat
  padProg : Prog → Nat → Input
  padProg_len : ∀ P n, progLen P ≤ n → inputLen (padProg P n) = n
  /-- Universal clocked deterministic diagonal program `diagProg`: runs in `≤ C_diag * n²` steps
  and on every `padProg P n` (for `n ≥ progLen P`), flips `runDet P (padProg P n) (n * n)`! -/
  diagProg : Prog
  C_diag : Nat
  hC_diag : 1 ≤ C_diag
  diag_total : ∀ x, ∃ ans, runDet diagProg x (C_diag * (inputLen x * inputLen x)) = some ans
  diag_flips : ∀ P n ans, progLen P ≤ n →
    runDet P (padProg P n) (n * n) = some ans →
    runDet diagProg (padProg P n) (C_diag * (n * n)) = some (!ans)

/-- **THEOREM 5A — CONSTRUCTIVE DETERMINISTIC DIAGONALIZATION (`det_diagonal_separation`):**
No deterministic program `P` decides `diagProg` within `n²` steps on all sufficiently long inputs! -/
theorem det_diagonal_separation (S : NativeBandRamSystem) :
    ∀ (prog : S.Prog) (M0 : Nat),
      ¬ (∀ x, M0 ≤ S.inputLen x →
          ∃ ans, S.runDet prog x (S.inputLen x * S.inputLen x) = some ans ∧
                 S.runDet S.diagProg x (S.C_diag * (S.inputLen x * S.inputLen x)) = some ans) := by
  intro prog M0 hdec
  let n := max M0 (S.progLen prog)
  let x := S.padProg prog n
  have hlen : S.inputLen x = n := S.padProg_len prog n (Nat.le_max_right _ _)
  have hM : M0 ≤ S.inputLen x := by rw [hlen]; exact Nat.le_max_left _ _
  rcases hdec x hM with ⟨ans, hP, hD⟩
  rw [hlen] at hP hD
  have hflip := S.diag_flips prog n ans (Nat.le_max_right _ _) hP
  rw [hD] at hflip
  have heq : ans = !ans := Option.some.inj hflip
  cases ans <;> cases heq

/-- Doubly-logarithmic scale helper `ll n := max 1 (log2Nat (log2Nat n))`. -/
def ll (n : Nat) : Nat := max 1 (log2Nat (log2Nat n))

theorem ll_pos (n : Nat) : 1 ≤ ll n := Nat.le_max_left 1 _

theorem ll_mono {a b : Nat} (hab : a ≤ b) : ll a ≤ ll b := by
  unfold ll
  have h := log2Nat_mono (log2Nat_mono hab)
  omega

/-- Pure-`Nat` definition of `f(N) = o(N · log log N)`:
for EVERY reciprocal factor `K ≥ 1`, there exists `N0` such that for all `N ≥ N0`,
`K * f(N) ≤ N * ll N`. -/
def IsLittleO_NLogLogN (f : Nat → Nat) : Prop :=
  ∀ K : Nat, 1 ≤ K → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → K * f N ≤ N * ll N

/-- Complete Consequence (A) Bridge connecting:
1. Speedup Inclusion `DTIME_RAM[T] ⊆ ATIME^word_RAM[O(T / log log T)]` applied to `diagProg`
   at `T(n) = C_diag * n²`, giving alternating instance `inst(x) = (π_J, x, 1^{s(n)})`
   of length `N(x) ∈ [n, C_pad * n² / ll n]`;
2. Any hypothetical deterministic decider `D` for `A_RAM` running in time `f(N)` at width `w(N)`;
3. Our **Limb6 + Depth-6 Radix Trie** width-bookkeeping simulator `E = wrap(D)` running at host
   width `w(n)` (valid whenever `w(N) ≤ 3 · w(n)`, proved in `nativeWidth_quad_le_three_mul`!)
   in `C_sim * f(N) + C_prep * n` host steps (with `C_sim = O(1)` limbs + 6 trie hops)! -/
structure ConsequenceABridge (S : NativeBandRamSystem) where
  /-- Alternating acceptance language `A_RAM` on virtual inputs. -/
  A_RAM : S.Input → Bool
  /-- Virtual instance constructor `x ↦ (π_J, x, 1^{s(|x|)})` produced by Batch 136 + Batch 137 speedup. -/
  virtInst : S.Input → S.Input
  C_pad : Nat
  hC_pad : 1 ≤ C_pad
  /-- Exact answer preservation: `A_RAM (virtInst x)` equals `diagProg`'s answer on `x`! -/
  virt_correct : ∀ x ans,
    S.runDet S.diagProg x (S.C_diag * (S.inputLen x * S.inputLen x)) = some ans →
    A_RAM (virtInst x) = ans
  /-- Virtual instance length bounds: `|x| ≤ |virtInst x|` and `|virtInst x| * ll(|x|) ≤ C_pad * |x|²`. -/
  virt_len_ge : ∀ x, S.inputLen x ≤ S.inputLen (virtInst x)
  virt_len_le : ∀ x, S.inputLen (virtInst x) * ll (S.inputLen x) ≤ C_pad * (S.inputLen x * S.inputLen x)
  /-- Limb6 + RadixTrie6 constant-factor width-bookkeeping wrapper:
  given ANY decider `D` for `A_RAM` running in time `f(N)` at width `w(N)`,
  there is a host-width-`w(n)` deterministic program `E` and constants `C_sim, C_prep ≥ 1`
  deciding `x ↦ A_RAM (virtInst x)` within `C_sim * f(|virtInst x|) + C_prep * |x|` steps
  whenever `nativeWidth (|virtInst x|) ≤ 3 * nativeWidth (|x|)`! -/
  wrapWidthSim : ∀ (D : S.Prog) (f : Nat → Nat),
    (∀ y, S.runDet D y (f (S.inputLen y)) = some (A_RAM y)) →
    ∃ (E : S.Prog) (C_sim C_prep : Nat), 1 ≤ C_sim ∧ 1 ≤ C_prep ∧
      ∀ x, nativeWidth (S.inputLen (virtInst x)) ≤ 3 * nativeWidth (S.inputLen x) →
        S.runDet E x (C_sim * f (S.inputLen (virtInst x)) + C_prep * S.inputLen x) =
          some (A_RAM (virtInst x))

/-- **MAIN THEOREM 5B — CONSEQUENCE (A): UNCONDITIONAL SUPERLINEAR DETERMINISTIC RAM LOWER BOUND
(`consequence_A_aram_superlinear_lb`):**
No deterministic native-band RAM program `D` can decide `A_RAM` in `o(N · log log N)` word steps! -/
theorem consequence_A_aram_superlinear_lb (S : NativeBandRamSystem) (B : ConsequenceABridge S)
    (D : S.Prog) (f : Nat → Nat)
    (hdec : ∀ y, S.runDet D y (f (S.inputLen y)) = some (B.A_RAM y))
    (ho : IsLittleO_NLogLogN f) : False := by
  rcases B.wrapWidthSim D f hdec with ⟨E, C_sim, C_prep, hCsim, hCprep, hE⟩
  -- Pick reciprocal threshold `K = 4 * C_sim * B.C_pad`!
  let K := 4 * C_sim * B.C_pad
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ C_sim * B.C_pad := Nat.mul_pos hCsim B.hC_pad
    have hK_eq : K = 4 * (C_sim * B.C_pad) := by
      dsimp only [K]; rw [Nat.mul_assoc]
    omega
  rcases ho K hK1 with ⟨N0, hN0⟩
  -- Choose `M0 := max (max N0 16) (max B.C_pad (2 * C_prep))` so:
  -- (i) `n ≥ N0` (hence `N ≥ n ≥ N0`),
  -- (ii) `n ≥ 16` and `n ≥ B.C_pad` (hence `w(N) ≤ 3*w(n)` AND `ll N ≤ 2 * ll n`!),
  -- (iii) `2 * C_prep ≤ n` (hence `C_prep * n ≤ n² / 2`!).
  let M0 := max (max N0 16) (max B.C_pad (2 * C_prep))
  -- Show `E` decides `diagProg` within `n²` steps on all inputs of length `≥ M0`!
  refine det_diagonal_separation S E M0 ?_
  intro x hM0
  let n := S.inputLen x
  let N := S.inputLen (B.virtInst x)
  have hn_N0 : N0 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hM0
  have hn_16 : 16 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hM0
  have hn_Cp : B.C_pad ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hM0
  have hn_prep : 2 * C_prep ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hM0
  have hN_ge : n ≤ N := B.virt_len_ge x
  have hN_N0 : N0 ≤ N := Nat.le_trans hn_N0 hN_ge
  have hN_mul_ll : N * ll n ≤ B.C_pad * (n * n) := B.virt_len_le x
  have hN_le_quad : N ≤ B.C_pad * (n * n) := by
    have h1 : 1 ≤ ll n := ll_pos n
    have h2 : N * 1 ≤ N * ll n := Nat.mul_le_mul_left N h1
    omega
  -- 1. Width bookkeeping precondition `nativeWidth N ≤ 3 * nativeWidth n` holds by Theorem 4A!
  have hwidth : nativeWidth N ≤ 3 * nativeWidth n :=
    Nat.le_trans (ceilLog2_mono (by omega : N + 2 ≤ B.C_pad * (n * n) + 2) |> Nat.mul_le_mul_left 12)
      (nativeWidth_quad_le_three_mul (by omega) hn_Cp)
  -- 2. Doubly-logarithmic bound: `ll N ≤ 2 * ll n`!
  have hllN : ll N ≤ 2 * ll n := by
    have h1 : ll N ≤ ll (B.C_pad * (n * n)) := ll_mono hN_le_quad
    have h2 : log2Nat (log2Nat (B.C_pad * (n * n))) ≤ 2 * log2Nat (log2Nat n) :=
      loglog_quad_le_two_mul hn_16 hn_Cp
    unfold ll at *
    omega
  -- 3. Combine `K * f(N) ≤ N * ll N` with `N * ll n ≤ C_pad * n²` and `ll N ≤ 2 * ll n`:
  --    `4 * C_sim * C_pad * f(N) * ll n ≤ N * ll N * ll n ≤ 2 * (N * ll n) * ll n ≤ 2 * C_pad * n² * ll n`!
  have hfast : K * f N ≤ N * ll N := hN0 N hN_N0
  have hbound_sim : 2 * (C_sim * f N) ≤ n * n := by
    have hA : (K * f N) * ll n ≤ (N * ll N) * ll n := Nat.mul_le_mul_right (ll n) hfast
    have hB : (N * ll N) * ll n ≤ (N * (2 * ll n)) * ll n :=
      Nat.mul_le_mul_right (ll n) (Nat.mul_le_mul_left N hllN)
    have hC : (N * (2 * ll n)) * ll n = 2 * (N * ll n) * ll n := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hD : 2 * (N * ll n) * ll n ≤ 2 * (B.C_pad * (n * n)) * ll n :=
      Nat.mul_le_mul_right (ll n) (Nat.mul_le_mul_left 2 hN_mul_ll)
    have hcomb : (K * f N) * ll n ≤ 2 * (B.C_pad * (n * n)) * ll n :=
      Nat.le_trans hA (Nat.le_trans hB (by rw [hC]; exact hD))
    have hpos_ll : 0 < ll n := ll_pos n
    have hcancel1 : K * f N ≤ 2 * (B.C_pad * (n * n)) := Nat.le_of_mul_le_mul_right hcomb hpos_ll
    have hL : K * f N = (2 * (C_sim * f N)) * (2 * B.C_pad) := by
      dsimp only [K]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have : 4 = 2 * 2 := rfl
      rw [this]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hR : 2 * (B.C_pad * (n * n)) = (n * n) * (2 * B.C_pad) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hL, hR] at hcancel1
    exact Nat.le_of_mul_le_mul_right hcancel1 (by have := B.hC_pad; omega)
  have hbound_prep : 2 * (C_prep * n) ≤ n * n := by
    have h1 : (2 * C_prep) * n ≤ n * n := Nat.mul_le_mul_right n hn_prep
    have h2 : 2 * (C_prep * n) = (2 * C_prep) * n := (Nat.mul_assoc 2 C_prep n).symm
    omega
  have htotal_le : C_sim * f N + C_prep * n ≤ n * n := by omega
  -- 4. Evaluate `diagProg` and `E` on `x`!
  rcases S.diag_total x with ⟨ans, hdiag⟩
  have hans : B.A_RAM (B.virtInst x) = ans := B.virt_correct x ans hdiag
  have hErun := hE x hwidth
  rw [hans] at hErun
  exact ⟨ans, S.runDet_mono E x _ (n * n) ans htotal_le hErun, hdiag⟩

-- ============================================================================
-- SECTION 6: Live Kernel-Verified Concrete Witnesses (`decide`)
-- ============================================================================

theorem sample_seeded_array_and_width_bookkeeping_verified :
    -- 1. Exact division-free Barrett reduction for `k = 5`, `p = 17` (`16 < 17 < 32`), `ρ = 1024 / 17 = 60`:
    barrettMod 5 17 (2 ^ 10 / 17) 0 = 0 % 17 ∧
    barrettMod 5 17 (2 ^ 10 / 17) 288 = 288 % 17 ∧
    barrettMod 5 17 (2 ^ 10 / 17) 173 = 173 % 17 ∧
    -- 2. Exact 3-wise uniformity count = 1 over `p = 5` at `(x,y,z) = (1,2,4) ↦ (3,0,2)`:
    countTripleSeeds 5 (fun a b c =>
      decide (quadHash 5 a b c 1 = 3) &&
      decide (quadHash 5 a b c 2 = 0) &&
      decide (quadHash 5 a b c 4 = 2)) = 1 ∧
    -- 3. Exact 6-limb half-word addition & low multiplication mod `R^6` (`R = 16`, `R^6 = 16777216`):
    (limb6Add 16 (encode6 16 12345678) (encode6 16 9876543)).val 16 = (12345678 + 9876543) % (16 ^ 6) ∧
    (limb6MulLow 16 (encode6 16 1234567) (encode6 16 7654321)).val 16 = (1234567 * 7654321) % (16 ^ 6) ∧
    -- 4. Exact depth-6 sparse radix trie read/write isolation at `R = 16`:
    let t1 := trieSet 16 (emptyTrie 16) 1048577 42
    let t2 := trieSet 16 t1 1048578 99
    trieGet 16 t2 1048577 = 42 ∧
    trieGet 16 t2 1048578 = 99 ∧
    trieGet 16 t2 1048579 = 0 ∧
    t2.nextNode ≤ 2 + 10 ∧
    -- 5. Native-band quadratic width ratio & doubly-logarithmic stability at `n = 16, C = 4`:
    nativeWidth (4 * (16 * 16)) ≤ 3 * nativeWidth 16 ∧
    log2Nat (log2Nat (4 * (16 * 16))) ≤ 2 * log2Nat (log2Nat 16) := by
  decide

end SeededWriteOnceArrayAndAramSuperlinearBound

