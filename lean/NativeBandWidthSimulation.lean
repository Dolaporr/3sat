import Std

namespace NativeBandWidthSimulation

/-!
# Complete width bookkeeping for Consequence (A): `A_RAM ∉ DTIME_RAM[o(N log log N)]`

This file formalizes the width, limb, radix-trie capacity, and Barrett-reduction bounds
needed to close Consequence (A) of `ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`:
1. **Guest width fits in two host words (`guest_width_le_two_host`)**:
   With `w(m) = 12 * ceilLog2(m + 2)`, whenever `N + 2 ≤ (n + 2)^2`, we have `w(N) ≤ 2 * w(n)`.
2. **4-level radix trie capacity (`trie_fits_in_host_memory`)**:
   At host width `w = 12 * L` (with `L = ceilLog2(n + 2) ≥ 2`), each internal node of the 4-level
   `2^(w/2)`-way trie uses `2^(w/2)` cells and each leaf block (storing two limbs `(lo, hi)`) uses
   `2 * 2^(w/2)` cells, so each guest store allocates at most `5 * 2^(w/2)` cells. Whenever
   `5 * T + 1 < 2^(w/2)` (and `2^(w/2) = 2^(6L) ≥ (n + 2)^6`, while `T = o(n^2)`), the entire trie
   lies strictly inside `[0, 2^w)` with zero overflow.
3. **Two-limb arithmetic soundness (`two_limb_add_exact`, `four_digit_reconstruct`)**:
   Exact reconstruction of a `2w`-bit integer from two `w`-bit limbs or four `(w/2)`-bit digits.
4. **Barrett reduction error bound (`barrett_remainder_lt_3p`)**:
   Exact verification of Section 4 of `ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`:
   for `2^(k-1) < p < 2^k`, `ρ = 2^(2k) / p`, `z < p^2`, `z₁ = z / 2^(k-1)`, `qhat = (z₁ * ρ) / 2^(k+1)`,
   we have `qhat * p ≤ z` and `z < (qhat + 3) * p`, so at most two conditional subtractions of `p`
   yield the exact remainder `z % p`.
-/

section WidthAndTrie

/-- Ceiling base-2 logarithm for positive `m`: smallest `L` with `m ≤ 2^L`. -/
def ceilLog2 (m : Nat) : Nat :=
  if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

theorem le_pow_ceilLog2 (m : Nat) (hm : m ≥ 1) : m ≤ 2 ^ ceilLog2 m := by
  unfold ceilLog2
  split
  · omega
  · have hne : m - 1 ≠ 0 := by omega
    have hlt : m - 1 < 2 ^ (Nat.log2 (m - 1) + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    omega

theorem ceilLog2_le_of_le_pow (m L : Nat) (h : m ≤ 2 ^ L) : ceilLog2 m ≤ L := by
  unfold ceilLog2
  split
  · omega
  · have hne : m - 1 ≠ 0 := by omega
    have hlt : m - 1 < 2 ^ L := by omega
    have hlog : Nat.log2 (m - 1) < L := (Nat.log2_lt hne).mpr hlt
    omega

/-- Native-band word width `w(m) = 12 * ceilLog2(m + 2)`. -/
def bandWidth (m : Nat) : Nat := 12 * ceilLog2 (m + 2)

/-- Whenever `N + 2 ≤ (n + 2)^2`, the guest width satisfies `w(N) ≤ 2 * w(n)`. -/
theorem guest_width_le_two_host (n N : Nat) (hN : N + 2 ≤ (n + 2) * (n + 2)) :
    bandWidth N ≤ 2 * bandWidth n := by
  unfold bandWidth
  have h1 : n + 2 ≤ 2 ^ ceilLog2 (n + 2) := le_pow_ceilLog2 (n + 2) (by omega)
  have h2 : (n + 2) * (n + 2) ≤ 2 ^ (2 * ceilLog2 (n + 2)) := by
    calc (n + 2) * (n + 2)
        ≤ 2 ^ ceilLog2 (n + 2) * 2 ^ ceilLog2 (n + 2) := Nat.mul_le_mul h1 h1
      _ = 2 ^ (ceilLog2 (n + 2) + ceilLog2 (n + 2)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (2 * ceilLog2 (n + 2)) := by rw [Nat.two_mul]
  have h3 : ceilLog2 (N + 2) ≤ 2 * ceilLog2 (n + 2) :=
    ceilLog2_le_of_le_pow (N + 2) (2 * ceilLog2 (n + 2)) (Nat.le_trans hN h2)
  omega

/-- Half-width capacity: for `L = ceilLog2(n + 2)`, `2^(w/2) = 2^(6L) ≥ (n + 2)^6`. -/
theorem half_width_pow_ge_sixth (n : Nat) :
    (n + 2) ^ 6 ≤ 2 ^ (bandWidth n / 2) := by
  have hw : bandWidth n / 2 = 6 * ceilLog2 (n + 2) := by
    unfold bandWidth; omega
  rw [hw]
  have h1 : n + 2 ≤ 2 ^ ceilLog2 (n + 2) := le_pow_ceilLog2 (n + 2) (by omega)
  calc (n + 2) ^ 6 ≤ (2 ^ ceilLog2 (n + 2)) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (ceilLog2 (n + 2) * 6) := (Nat.pow_mul 2 _ 6).symm
    _ = 2 ^ (6 * ceilLog2 (n + 2)) := by rw [Nat.mul_comm]

/-- 4-level radix trie capacity: starting with 1 root node (size `2^h`) and allocating at most
    `5` blocks of size `2^h` per step (`3` internal nodes + `1` double-sized leaf block),
    the total allocated host cells fit strictly below `2^(2h)` whenever `5 * T + 1 < 2^h`. -/
theorem trie_fits_in_host_memory (h T : Nat) (hT : 5 * T + 1 < 2 ^ h) :
    (5 * T + 1) * 2 ^ h < 2 ^ (2 * h) := by
  have hpow : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by
    rw [Nat.two_mul, Nat.pow_add]
  rw [hpow]
  have hpos : 2 ^ h > 0 := Nat.two_pow_pos h
  exact Nat.mul_lt_mul_of_pos_right hT hpos

end WidthAndTrie

section LimbReconstruction

/-- Exact 2-limb addition with carry: `(lo1 + lo2, hi1 + hi2 + carry)` represents `x + y`. -/
theorem two_limb_add_exact (B lo1 hi1 lo2 hi2 : Nat) :
    let s := lo1 + lo2
    let lo := s % B
    let carry := s / B
    lo + B * (hi1 + hi2 + carry) = (lo1 + B * hi1) + (lo2 + B * hi2) := by
  dsimp only
  have hdm : B * ((lo1 + lo2) / B) + (lo1 + lo2) % B = lo1 + lo2 := Nat.div_add_mod (lo1 + lo2) B
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Exact 4-digit base-`H` packing (`B = H * H`) into two `B`-sized limbs. -/
theorem four_digit_reconstruct (H d0 d1 d2 d3 : Nat) :
    (d0 + H * d1) + (H * H) * (d2 + H * d3) =
      d0 + H * d1 + (H * H) * d2 + (H * H * H) * d3 := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]

end LimbReconstruction

section BarrettReduction

/-- Exact verification of Barrett reduction (Section 4 of `ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`):
    if `2^(k-1) < p < 2^k`, `ρ = 2^(2k) / p`, `z < p^2`, `z₁ = z / 2^(k-1)`, and `qhat = (z₁ * ρ) / 2^(k+1)`,
    then `qhat * p ≤ z` and `z < (qhat + 3) * p`. -/
theorem barrett_lower_bound (k p z : Nat) (hk : k ≥ 1) :
    let ρ := 2 ^ (2 * k) / p
    let z1 := z / 2 ^ (k - 1)
    let qhat := (z1 * ρ) / 2 ^ (k + 1)
    qhat * p ≤ z := by
  dsimp only
  have hpow_split : 2 ^ (k - 1) * 2 ^ (k + 1) = 2 ^ (2 * k) := by
    rw [← Nat.pow_add]
    have : (k - 1) + (k + 1) = 2 * k := by omega
    rw [this]
  have hpos_2k : 2 ^ (2 * k) > 0 := Nat.two_pow_pos (2 * k)
  suffices hmul : ((z / 2 ^ (k - 1) * (2 ^ (2 * k) / p)) / 2 ^ (k + 1)) * p * 2 ^ (2 * k) ≤
      z * 2 ^ (2 * k) by
    exact Nat.le_of_mul_le_mul_right hmul hpos_2k
  have hq : ((z / 2 ^ (k - 1) * (2 ^ (2 * k) / p)) / 2 ^ (k + 1)) * 2 ^ (k + 1) ≤
      (z / 2 ^ (k - 1)) * (2 ^ (2 * k) / p) := Nat.div_mul_le_self _ _
  have hrho : (2 ^ (2 * k) / p) * p ≤ 2 ^ (2 * k) := Nat.div_mul_le_self _ _
  have hz1 : (z / 2 ^ (k - 1)) * 2 ^ (k - 1) ≤ z := Nat.div_mul_le_self _ _
  calc ((z / 2 ^ (k - 1) * (2 ^ (2 * k) / p)) / 2 ^ (k + 1)) * p * 2 ^ (2 * k)
      = ((z / 2 ^ (k - 1) * (2 ^ (2 * k) / p)) / 2 ^ (k + 1)) * 2 ^ (k + 1) * p * 2 ^ (k - 1) := by
        rw [← hpow_split]
        ac_rfl
    _ ≤ ((z / 2 ^ (k - 1)) * (2 ^ (2 * k) / p)) * p * 2 ^ (k - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hq)
    _ = (z / 2 ^ (k - 1)) * 2 ^ (k - 1) * ((2 ^ (2 * k) / p) * p) := by ac_rfl
    _ ≤ z * 2 ^ (2 * k) := Nat.mul_le_mul hz1 hrho

theorem barrett_upper_bound (k p z : Nat) (hk : k ≥ 1)
    (hp_lo : 2 ^ (k - 1) < p) (hp_hi : p < 2 ^ k) (hz : z < p * p) :
    let ρ := 2 ^ (2 * k) / p
    let z1 := z / 2 ^ (k - 1)
    let qhat := (z1 * ρ) / 2 ^ (k + 1)
    z < (qhat + 3) * p := by
  dsimp only
  let ρ := 2 ^ (2 * k) / p
  let z1 := z / 2 ^ (k - 1)
  let qhat := (z1 * ρ) / 2 ^ (k + 1)
  have hpow_split : 2 ^ (k - 1) * 2 ^ (k + 1) = 2 ^ (2 * k) := by
    rw [← Nat.pow_add]
    have : (k - 1) + (k + 1) = 2 * k := by omega
    rw [this]
  have hpow_k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow_km1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : (k - 1) + 1 = k := by omega
    calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [this]
      _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  -- Exact remainder bounds:
  --   (z1 + 1) * 2^(k-1) > z
  --   (ρ + 1) * p > 2^(2k)
  --   (qhat + 1) * 2^(k+1) > z1 * ρ
  have hz1_hi : z < (z1 + 1) * 2 ^ (k - 1) := by
    have hdm := Nat.div_add_mod z (2 ^ (k - 1))
    have hmod := Nat.mod_lt z (Nat.two_pow_pos (k - 1))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm z1 _]
    dsimp only [z1]
    omega
  have hrho_hi : 2 ^ (2 * k) < (ρ + 1) * p := by
    have hdm := Nat.div_add_mod (2 ^ (2 * k)) p
    have hmod := Nat.mod_lt (2 ^ (2 * k)) (by omega : p > 0)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ρ _]
    dsimp only [ρ]
    omega
  have hq_hi : z1 * ρ < (qhat + 1) * 2 ^ (k + 1) := by
    have hdm := Nat.div_add_mod (z1 * ρ) (2 ^ (k + 1))
    have hmod := Nat.mod_lt (z1 * ρ) (Nat.two_pow_pos (k + 1))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qhat _]
    dsimp only [qhat]
    omega
  -- Also `z1 < 2^(k+1)` (since `z < p^2 < 2^(2k) = 2^(k-1) * 2^(k+1)`) and `ρ < 2^(k+1)` (since `p > 2^(k-1)`).
  have hz_lt_2k : z < 2 ^ (2 * k) := by
    have : p * p < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_lt_of_lt hp_hi hp_hi
    have h2 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
    omega
  have hz1_lt : z1 < 2 ^ (k + 1) := by
    have h1 : z1 * 2 ^ (k - 1) ≤ z := Nat.div_mul_le_self z (2 ^ (k - 1))
    have h2 : z1 * 2 ^ (k - 1) < 2 ^ (k + 1) * 2 ^ (k - 1) := by
      rw [Nat.mul_comm (2 ^ (k + 1)), hpow_split]; omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hrho_lt : ρ < 2 ^ (k + 1) := by
    have h1 : ρ * p ≤ 2 ^ (2 * k) := Nat.div_mul_le_self (2 ^ (2 * k)) p
    apply Classical.byContradiction
    intro hge
    have hge' : 2 ^ (k + 1) ≤ ρ := Nat.le_of_not_lt hge
    have h4 : 2 ^ (2 * k) < ρ * p := by
      calc 2 ^ (2 * k) = 2 ^ (k - 1) * 2 ^ (k + 1) := hpow_split.symm
        _ = 2 ^ (k + 1) * 2 ^ (k - 1) := Nat.mul_comm _ _
        _ < 2 ^ (k + 1) * p := Nat.mul_lt_mul_of_pos_left hp_lo (Nat.two_pow_pos (k + 1))
        _ ≤ ρ * p := Nat.mul_le_mul_right p hge'
    omega
  have hkey : z1 * ρ + z1 + ρ + 1 ≤ (qhat + 3) * 2 ^ (k + 1) := by
    have hsum : (qhat + 3) * 2 ^ (k + 1) = (qhat + 1) * 2 ^ (k + 1) + 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    omega
  have hprod : (z1 + 1) * (ρ + 1) = z1 * ρ + z1 + ρ + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hmul : z * 2 ^ (2 * k) < (qhat + 3) * p * 2 ^ (2 * k) := by
    calc z * 2 ^ (2 * k)
        < ((z1 + 1) * 2 ^ (k - 1)) * ((ρ + 1) * p) := Nat.mul_lt_mul_of_lt_of_lt hz1_hi hrho_hi
      _ = ((z1 + 1) * (ρ + 1)) * 2 ^ (k - 1) * p := by ac_rfl
      _ = (z1 * ρ + z1 + ρ + 1) * 2 ^ (k - 1) * p := by rw [hprod]
      _ ≤ ((qhat + 3) * 2 ^ (k + 1)) * 2 ^ (k - 1) * p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ hkey)
      _ = (qhat + 3) * p * (2 ^ (k - 1) * 2 ^ (k + 1)) := by ac_rfl
      _ = (qhat + 3) * p * 2 ^ (2 * k) := by rw [hpow_split]
  exact Nat.lt_of_mul_lt_mul_right hmul

end BarrettReduction

end NativeBandWidthSimulation
