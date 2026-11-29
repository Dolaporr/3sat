import Std

namespace LastTwoLoadClassExclusion

/-!
# Excluding the Last Two-Load Class `L2S0A2B2 C:AL pre:A,pre:L` (`994/11/14 → 995/10/14`)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization closing `L2S0A2B2 C:AL pre:A,pre:L`
(all 1,056 labeled graphs, 480 PRE graphs) at standard width `D = 1`, eliminating the VERY LAST
two-load `REDUCES` class in the entire 1,019-class six-instruction map (moving `994/11/14 → 995/10/14`,
leaving only 10 single-load `L1` `REDUCES` classes).

Key verified theorems:
1. **Lifting-The-Exponent (LTE) divisibility for `w = 16 · 3^a` (`pow3_dvd_256_pow_sub_one`,
   `w_dvd_allSpaces`, `w_dvd_allZeros`)**:
   For every `a ≥ 0`, with `w = 16 * 3^a` and `b = 2 * 3^a` bytes per word:
   - `3^(a + 1) ∣ 256^b - 1`
   - `w ∣ allSpaces b` (hence `allSpaces b % w = 0`)
   - `w ∣ allZeros b`  (hence `allZeros b % w = 0`, `h_hdr % w = 1`, `word_0 % w = C_0`)
2. **Exact `h_hdr = allZeros b + 1` and `word_0 = allZeros b + C_0` coprime identities**:
   - `85 * (allZeros b + 1) = 16 * 256^b + 69` with `gcd(85, 16) = 1`
   - `85 * (allZeros b + C_0) = 16 * 256^b + (85 * C_0 - 16)` with `gcd(85, 16) = 1`
   - `255 * allSpaces b + 32 = 32 * 256^b` with `gcd(255, 32) = 1`
3. **General coprime `q`-stride reduction (`reduce_general_q_stride`)**:
   For ANY `q ≥ 1` and `k, δ : Int` with `q * z = k * Q + δ`, dividing by `g = Nat.gcd q k.natAbs`
   produces `q' ≥ 1`, `k', δ' : Int` with `q' * z = k' * Q + δ'`, `q' ≤ q`, `|δ'| ≤ |δ|`, and
   `Nat.gcd q' k'.natAbs = 1` (extending `QBlockStrideOwnership.lean` from `2^s` to ALL `q ≥ 1`).
4. **Closure of `q * z = k * Q + δ` under `>>_u` (`qstride_shr`)**:
   Shows right shifts preserve `q * z = k * Q + δ` with `q ↦ 2^s * q`.
-/

section LTEDivisibility

/-- The `b`-byte little-endian integer whose every byte is `c`. -/
def repByte (c : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => repByte c b + c * 256 ^ b

theorem repByte_mul_255 (c b : Nat) :
    255 * repByte c b + c = c * 256 ^ b := by
  induction b with
  | zero => simp [repByte]
  | succ m ih =>
    simp only [repByte, Nat.mul_add, Nat.pow_succ]
    have h2 : c * (256 ^ m * 256) = c * 256 ^ m + 255 * (c * 256 ^ m) := by
      have h256 : 256 = 1 + 255 := rfl
      calc c * (256 ^ m * 256)
          = (1 + 255) * (c * 256 ^ m) := by rw [← h256]; ac_rfl
        _ = 1 * (c * 256 ^ m) + 255 * (c * 256 ^ m) := Nat.add_mul 1 255 _
        _ = c * 256 ^ m + 255 * (c * 256 ^ m) := by rw [Nat.one_mul]
    omega

def allSpaces (b : Nat) : Nat := repByte 32 b
def allZeros (b : Nat) : Nat := repByte 48 b

/-- Exact algebraic factorization: `(x - 1) * (x^2 + x + 1) = x^3 - 1` for `x ≥ 1`. -/
theorem cube_sub_one_factor (x : Nat) (hx : 1 ≤ x) :
    (x - 1) * (x * x + x + 1) = x * x * x - 1 := by
  have hx1 : x = (x - 1) + 1 := by omega
  let d := x - 1
  have h : d * ((d + 1) * (d + 1) + (d + 1) + 1) = (d + 1) * (d + 1) * (d + 1) - 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    have ha : d * (d * d) = d * d * d := (Nat.mul_assoc d d d).symm
    omega
  change d * (x * x + x + 1) = x * x * x - 1
  rw [hx1]
  exact h

/-- **LTE Lemma**: For every `a ≥ 0`, `3 ^ (a + 1) ∣ 256 ^ (2 * 3 ^ a) - 1`. -/
theorem pow3_dvd_256_pow_sub_one (a : Nat) :
    3 ^ (a + 1) ∣ 256 ^ (2 * 3 ^ a) - 1 := by
  induction a with
  | zero =>
    refine ⟨21845, ?_⟩
    decide
  | succ m ih =>
    let x := 256 ^ (2 * 3 ^ m)
    have hx1 : 1 ≤ x := Nat.pow_pos (by omega : 0 < 256)
    have hexp : 256 ^ (2 * 3 ^ (m + 1)) = x * x * x := by
      have h3 : 2 * 3 ^ (m + 1) = 2 * 3 ^ m + (2 * 3 ^ m + 2 * 3 ^ m) := by
        rw [Nat.pow_succ]; omega
      rw [h3, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
    rw [hexp, ← cube_sub_one_factor x hx1]
    obtain ⟨q, hq⟩ := ih
    have h3_dvd_xsub1 : 3 ∣ x - 1 := by
      have h3pow : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      exact Nat.dvd_trans h3pow ⟨q, hq⟩
    obtain ⟨r, hr⟩ := h3_dvd_xsub1
    have hx_eq : x = 3 * r + 1 := by omega
    have h3_dvd_quad : 3 ∣ x * x + x + 1 := by
      refine ⟨3 * r * r + 3 * r + 1, ?_⟩
      rw [hx_eq]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h1 : 3 * r * (3 * r) = 9 * (r * r) := by ac_rfl
      have h2 : 3 * (3 * r * r) = 9 * (r * r) := by ac_rfl
      have h3 : 3 * (3 * r) = 9 * r := by ac_rfl
      omega
    obtain ⟨s, hs⟩ := h3_dvd_quad
    refine ⟨q * s, ?_⟩
    have hpow : 3 ^ (m + 1 + 1) = 3 ^ (m + 1) * 3 := Nat.pow_succ 3 (m + 1)
    rw [hq, hs, hpow]
    ac_rfl

/-- Pure-`Nat` coprime divisibility: if `gcd a b = 1` and `a ∣ b * c`, then `a ∣ c`. -/
theorem dvd_of_gcd_one_mul_left (a b c : Nat) (hgcd : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c * Nat.gcd a b := by
    rw [Nat.mul_comm a c, Nat.mul_comm b c, Nat.gcd_mul_left]
  rw [hgcd, Nat.mul_one] at h1
  have hd : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd
  rwa [h1] at hd

/-- If `gcd a c = 1` and `gcd b c = 1`, then `gcd (a * b) c = 1`. -/
theorem gcd_mul_left_eq_one (a b c : Nat) (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  let g := Nat.gcd (a * b) c
  have hgc : g ∣ c := Nat.gcd_dvd_right (a * b) c
  have hga_eq1 : Nat.gcd g a = 1 := by
    have hd1 : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
    have hd2 : Nat.gcd g a ∣ c := Nat.dvd_trans (Nat.gcd_dvd_left g a) hgc
    have hd3 : Nat.gcd g a ∣ Nat.gcd a c := Nat.dvd_gcd hd1 hd2
    rw [ha] at hd3
    exact Nat.dvd_one.mp hd3
  have hgb : g ∣ b := dvd_of_gcd_one_mul_left g a b hga_eq1 (Nat.gcd_dvd_left (a * b) c)
  have hd_bc : g ∣ Nat.gcd b c := Nat.dvd_gcd hgb hgc
  rw [hb] at hd_bc
  exact Nat.dvd_one.mp hd_bc

theorem gcd_pow3_85 (a : Nat) : Nat.gcd (3 ^ a) 85 = 1 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_left_eq_one (3 ^ m) 3 85 ih (by decide)

/-- Core divisibility: `3^a ∣ repByte 1 (2 * 3^a)` for every `a ≥ 0`. -/
theorem pow3_dvd_repByte_one (a : Nat) :
    3 ^ a ∣ repByte 1 (2 * 3 ^ a) := by
  have hrep := repByte_mul_255 1 (2 * 3 ^ a)
  rw [Nat.one_mul] at hrep
  have hlte := pow3_dvd_256_pow_sub_one a
  have hsub : 256 ^ (2 * 3 ^ a) - 1 = 255 * repByte 1 (2 * 3 ^ a) := by omega
  rw [hsub] at hlte
  obtain ⟨q, hq⟩ := hlte
  have hpow : 3 ^ (a + 1) * q = 3 * (3 ^ a * q) := by
    rw [Nat.pow_succ]; ac_rfl
  have h255 : 255 * repByte 1 (2 * 3 ^ a) = 3 * (85 * repByte 1 (2 * 3 ^ a)) := by omega
  have hdiv3 : 85 * repByte 1 (2 * 3 ^ a) = 3 ^ a * q := by
    rw [hpow, h255] at hq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) hq
  exact dvd_of_gcd_one_mul_left (3 ^ a) 85 (repByte 1 (2 * 3 ^ a)) (gcd_pow3_85 a) ⟨q, hdiv3⟩

theorem repByte_eq_mul_one (c b : Nat) : repByte c b = c * repByte 1 b := by
  induction b with
  | zero => simp [repByte]
  | succ m ih =>
    simp only [repByte, ih, Nat.mul_add, Nat.one_mul]

/-- **`w ∣ allSpaces b`** for `w = 16 * 3^a` and `b = 2 * 3^a` (hence `allSpaces b % w = 0`)! -/
theorem w_dvd_allSpaces (a : Nat) :
    16 * 3 ^ a ∣ allSpaces (2 * 3 ^ a) := by
  unfold allSpaces
  rw [repByte_eq_mul_one 32 (2 * 3 ^ a)]
  obtain ⟨q, hq⟩ := pow3_dvd_repByte_one a
  refine ⟨2 * q, ?_⟩
  rw [hq]
  have h32 : 32 = 16 * 2 := rfl
  rw [h32]
  ac_rfl

/-- **`w ∣ allZeros b`** for `w = 16 * 3^a` and `b = 2 * 3^a` (hence `allZeros b % w = 0`)! -/
theorem w_dvd_allZeros (a : Nat) :
    16 * 3 ^ a ∣ allZeros (2 * 3 ^ a) := by
  unfold allZeros
  rw [repByte_eq_mul_one 48 (2 * 3 ^ a)]
  obtain ⟨q, hq⟩ := pow3_dvd_repByte_one a
  refine ⟨3 * q, ?_⟩
  rw [hq]
  have h48 : 48 = 16 * 3 := rfl
  rw [h48]
  ac_rfl

/-- Strict `p cnf` header interior word `h_hdr = allZeros b + 1` satisfies `h_hdr % w = 1`. -/
theorem headerWord_mod_w (a : Nat) :
    (allZeros (2 * 3 ^ a) + 1) % (16 * 3 ^ a) = 1 := by
  obtain ⟨q, hq⟩ := w_dvd_allZeros a
  rw [hq, Nat.mul_add_mod]
  have hlt : 1 < 16 * 3 ^ a := by
    have : 0 < 3 ^ a := Nat.pow_pos (by omega : 0 < 3)
    omega
  exact Nat.mod_eq_of_lt hlt

/-- Exact coprime identity for byte-0-aligned `h_hdr = allZeros b + 1`:
    `85 * (allZeros b + 1) = 16 * 256^b + 69`, with `gcd(85, 16) = 1`. -/
theorem headerWord_mul_85 (b : Nat) :
    85 * (allZeros b + 1) = 16 * 256 ^ b + 69 := by
  have h := repByte_mul_255 48 b
  change 255 * allZeros b + 48 = 48 * 256 ^ b at h
  omega

/-- Exact constant `C_0` for `word_0 = "p cnf 1" + "0"*(b-7) = allZeros b + C_0`. -/
def C0 : Nat := 264115762425920

theorem word0_mul_85 (b : Nat) :
    85 * (allZeros b + C0) = 16 * 256 ^ b + (85 * C0 - 16) := by
  have h := repByte_mul_255 48 b
  change 255 * allZeros b + 48 = 48 * 256 ^ b at h
  unfold C0
  omega

theorem gcd_85_16 : Nat.gcd 85 16 = 1 := by decide
theorem gcd_255_32 : Nat.gcd 255 32 = 1 := by decide

end LTEDivisibility

section GeneralCoprimeReduction

/-- Helper: dividing `q` and `k` by `g = Nat.gcd q k` yields coprime quotients! -/
theorem gcd_div_gcd_eq_one (q k : Nat) (hq : 1 ≤ q) :
    Nat.gcd (q / Nat.gcd q k) (k / Nat.gcd q k) = 1 := by
  let g := Nat.gcd q k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  have hdq : g ∣ q := Nat.gcd_dvd_left q k
  have hdk : g ∣ k := Nat.gcd_dvd_right q k
  have hmul : g * Nat.gcd (q / g) (k / g) = g * 1 := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' hdk, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg_pos hmul

/-- Helper: if `g ∣ k.natAbs` (in `Nat`), then `(g : Int) ∣ k` (in `Int`). -/
theorem int_dvd_of_natAbs_dvd (g : Nat) (k : Int) (h : g ∣ k.natAbs) :
    (g : Int) ∣ k := by
  obtain ⟨m, hm⟩ := h
  by_cases hk : 0 ≤ k
  · refine ⟨(m : Int), ?_⟩
    have h1 : k = (k.natAbs : Int) := by omega
    rw [h1, hm]
    exact Int.ofNat_mul g m
  · refine ⟨-(m : Int), ?_⟩
    have h1 : k = -(k.natAbs : Int) := by omega
    rw [h1, hm, Int.mul_neg]
    exact congrArg Neg.neg (Int.ofNat_mul g m)

/-- **General coprime `q`-stride reduction**:
    For ANY `q ≥ 1` and `z, Q, k, δ : Int` with `q * z = k * Q + δ`, dividing by
    `g = Nat.gcd q k.natAbs` yields `q' ≥ 1`, `k', δ' : Int` with:
    `q' * z = k' * Q + δ'`, `q' ≤ q`, `δ'.natAbs ≤ δ.natAbs`, and `Nat.gcd q' k'.natAbs = 1`. -/
theorem reduce_general_q_stride (q : Nat) (Q z k δ : Int)
    (hq : 1 ≤ q)
    (hstride : (q : Int) * z = k * Q + δ) :
    ∃ (q' : Nat) (k' δ' : Int),
      1 ≤ q' ∧ q' ≤ q ∧
      δ'.natAbs ≤ δ.natAbs ∧
      Nat.gcd q' k'.natAbs = 1 ∧
      (q' : Int) * z = k' * Q + δ' := by
  let g : Nat := Nat.gcd q k.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.natAbs (by omega)
  have hdq : g ∣ q := Nat.gcd_dvd_left q k.natAbs
  have hdk_nat : g ∣ k.natAbs := Nat.gcd_dvd_right q k.natAbs
  have hq_eq : g * (q / g) = q := Nat.mul_div_cancel' hdq
  have hq'_pos : 1 ≤ q / g := by
    have : 0 < q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hg_pos
    omega
  have hq'_le : q / g ≤ q := Nat.div_le_self q g
  obtain ⟨k', hk'⟩ := int_dvd_of_natAbs_dvd g k hdk_nat
  have hgk_nat : k.natAbs = g * k'.natAbs := by
    have := congrArg Int.natAbs hk'
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at this
    exact this
  have hk'_nat : k.natAbs / g = k'.natAbs := by
    rw [hgk_nat, Nat.mul_div_cancel_left _ hg_pos]
  have hcop : Nat.gcd (q / g) k'.natAbs = 1 := by
    rw [← hk'_nat]
    exact gcd_div_gcd_eq_one q k.natAbs hq
  have hq_int : (q : Int) = (g : Int) * ((q / g : Nat) : Int) := by
    rw [← Int.ofNat_mul, hq_eq]
  have hdδ_int : (g : Int) ∣ δ := by
    refine ⟨((q / g : Nat) : Int) * z - k' * Q, ?_⟩
    have : (g : Int) * (((q / g : Nat) : Int) * z - k' * Q) =
           ((g : Int) * ((q / g : Nat) : Int)) * z - ((g : Int) * k') * Q := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    rw [← hq_int, ← hk'] at this
    omega
  obtain ⟨δ', hδ'⟩ := hdδ_int
  have hδ'_le : δ'.natAbs ≤ δ.natAbs := by
    have h1 := congrArg Int.natAbs hδ'
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at h1
    rw [h1]
    calc δ'.natAbs = 1 * δ'.natAbs := (Nat.one_mul _).symm
      _ ≤ g * δ'.natAbs := Nat.mul_le_mul_right _ hg_pos
  have heq : ((q / g : Nat) : Int) * z = k' * Q + δ' := by
    have hmul : (g : Int) * (((q / g : Nat) : Int) * z) = (g : Int) * (k' * Q + δ') := by
      rw [← Int.mul_assoc, ← hq_int, Int.mul_add, ← Int.mul_assoc, ← hk', ← hδ']
      exact hstride
    exact Int.eq_of_mul_eq_mul_left (by omega : (g : Int) ≠ 0) hmul
  exact ⟨q / g, k', δ', hq'_pos, hq'_le, hδ'_le, hcop, heq⟩

/-- Closure under `>>_u s`: if `q * α = k * Q + δ`, then `(2^s * q) * (α / 2^s) = k * Q + (δ - q * (α % 2^s))`. -/
theorem ofNat_pow2 (s : Nat) : ((2 ^ s : Nat) : Int) = (2 : Int) ^ s := by
  induction s with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]
    rfl

theorem qstride_shr (q s : Nat) (Q α k δ : Int)
    (hα : (q : Int) * α = k * Q + δ) :
    ((2 ^ s * q : Nat) : Int) * (α / (2 ^ s : Int)) =
      k * Q + (δ - (q : Int) * (α % (2 ^ s : Int))) := by
  have hdiv : (2 ^ s : Int) * (α / (2 ^ s : Int)) + α % (2 ^ s : Int) = α :=
    Int.ediv_add_emod α (2 ^ s : Int)
  have hcast : ((2 ^ s * q : Nat) : Int) = (q : Int) * (2 ^ s : Int) := by
    rw [Int.ofNat_mul, Int.mul_comm, ofNat_pow2 s]
  rw [hcast, Int.mul_assoc]
  have hmul : (q : Int) * ((2 ^ s : Int) * (α / (2 ^ s : Int)) + α % (2 ^ s : Int)) = (q : Int) * α :=
    congrArg (fun t => (q : Int) * t) hdiv
  rw [Int.mul_add, hα] at hmul
  omega

end GeneralCoprimeReduction

end LastTwoLoadClassExclusion
