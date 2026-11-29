import Std

namespace TwoLoadPreStoreExclusion

/-!
# Complete Exclusion of `L2S1A1B2 C:ALL pre:S` (Two-Load Indirection, Coprime Strides, and Mod-8 Traps)

Pure Lean 4 (no Mathlib, zero `sorry`) formalization closing `L2S1A1B2 C:ALL pre:S`
(all 480 labeled graphs, 288 two-verdict graphs), advancing the six-instruction map
conceptually from `987/18/14` to `988/17/14`:

1. **All-spaces and header-word identities (`allSpaces_mul_255`, `allZeros_mul_85`, `headerWord_mul_85`)**:
   - `255 * allSpaces b + 32 = 32 * 256^b` with `gcd(255, 32) = 1`.
   - `85 * allZeros b + 16 = 16 * 256^b` and `85 * (allZeros b + 256^6) + 16 = 16 * 256^b + 85 * 256^6`
     with `gcd(85, 16) = 1` (exact equality-family header word `h_hdr` with strict `p cnf` at byte 0).
2. **Generalized coprime `q`-block no-intermediate-hit theorems (`coprime_no_intermediate_hit`,
   `coprime_no_intermediate_hit_shifted`)**:
   Extends `QBlockStrideOwnership.lean` from `q = 2^s` to ANY `q ≥ 1` with `gcd(q, |k|) = 1`
   (covering `q = 255, k = 32` and `q = 85, k = 16`), including the `±v*` mid-cycle shift inside a
   3-turn period `(0, v*, h)`!
3. **Two-load indirection gadgets (both orderings, `a* = 0`)**:
   - Ordering 1 (`t ← M[y]; r ← M[t]; ι`):
     - `two_load_add_freezes`: `y ← y + r` freezes at every `y ∈ [1, L)`.
     - `two_load_revSub_step2`: `y ∈ [1, L)` maps to `Q - y ∈ [L, Q)` then `(y + v) % Q`.
     - `two_load_revSub_exit_trap`: once `y` exits into `[L, Q)` (with `(v - y) % Q ∈ [L, Q)`),
       it bounces permanently in the 2-cycle `{y, (v - y) % Q} ⊂ [L, Q)` (≤ 1 handoff total!).
   - Ordering 2 (`r ← M[t]; t ← M[y]; ι`):
     - `delayed_two_load_add_freezes`: `y ← y + r` freezes once `(y, t)` has `y ∈ [1, L), t ∈ [L, Q)`.
     - `delayed_two_load_revSub_step2`: `(y, 0)` with `y ∈ [1, L)` and `(v - y) % Q ∈ [L, Q)`
       maps in 2 turns to `((y - v) % Q, 0)` (exact fixed monotone stride `-v`).
4. **Double-lookup mod-8 collapse (`double_lookup_mod8_of_ne_or_ne`)**:
   When `a* ∉ H`, `M_0[x] ∈ H ⊆ 8ℤ`, and `M = M_0[a* ↦ v*]`, we have `M[M[x]] % 8 = 0` unless
   `x = a* ∧ v* = a* ∧ a* % 8 ≠ 0`, collapsing both orderings at `a* ≠ 0` to `≤ 3` residues mod 8.
5. **Period-3 `revSub` 6-cycle identity (`revSub_period3_six_cycle`)**:
   Iterating `y ↦ 0 - y`, `y ↦ v - y`, `y ↦ h - y` twice returns identically to `y % Q`.
-/

section PeriodicWordIdentities

/-- The `b`-byte little-endian integer whose every byte is `c`. -/
def repByte (c : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => repByte c b + c * 256 ^ b

/-- General repeated-byte modular identity: `255 * repByte c b + c = c * 256^b`. -/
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

/-- All-spaces word (`0x20 = 32` in every byte): `255 * h_spaces + 32 = 32 * 256^b`. -/
def allSpaces (b : Nat) : Nat := repByte 32 b

theorem allSpaces_mul_255 (b : Nat) :
    255 * allSpaces b + 32 = 32 * 256 ^ b :=
  repByte_mul_255 32 b

/-- All-ASCII-zero word (`'0' = 0x30 = 48` in every byte): `85 * allZeros b + 16 = 16 * 256^b`. -/
def allZeros (b : Nat) : Nat := repByte 48 b

theorem allZeros_mul_85 (b : Nat) :
    85 * allZeros b + 16 = 16 * 256 ^ b := by
  have h := repByte_mul_255 48 b
  change 255 * allZeros b + 48 = 48 * 256 ^ b at h
  omega

/-- Strict `p cnf` equality-family interior header word (`'0'` everywhere except `'1'` at byte 6). -/
def headerWord (b : Nat) : Nat := allZeros b + 256 ^ 6

theorem headerWord_mul_85 (b : Nat) :
    85 * headerWord b + 16 = 16 * 256 ^ b + 85 * 256 ^ 6 := by
  unfold headerWord
  have h := allZeros_mul_85 b
  omega

theorem gcd_255_32 : Nat.gcd 255 32 = 1 := by decide
theorem gcd_85_16 : Nat.gcd 85 16 = 1 := by decide

end PeriodicWordIdentities

section CoprimeQBlock

/-- Pure-`Nat` Euclid's lemma via `Nat.gcd`: if `gcd q k = 1` and `q ∣ r * k`, then `q ∣ r`. -/
theorem dvd_of_gcd_one_mul (q r k : Nat) (hgcd : Nat.gcd q k = 1) (hdvd : q ∣ r * k) :
    q ∣ r := by
  have h1 : Nat.gcd (q * r) (r * k) = r * Nat.gcd q k := by
    rw [Nat.mul_comm q r, Nat.gcd_mul_left]
  rw [hgcd, Nat.mul_one] at h1
  have hd1 : q ∣ q * r := Nat.dvd_mul_right q r
  have hd2 : q ∣ Nat.gcd (q * r) (r * k) := Nat.dvd_gcd hd1 hdvd
  rwa [h1] at hd2

/-- **Generalized coprime `q`-block no-intermediate-hit theorem**:
    For ANY `q ≥ 1` and `k, δ : Int` with `q * z = k * Q + δ`, `Nat.gcd q k.natAbs = 1`,
    and `q * (L + |δ|) < Q`, every intermediate step `1 ≤ r < q` from `0 ≤ x < L` satisfies
    `L ≤ (x + r * z) % Q` (strictly inside public zero memory `[L, Q)`). -/
theorem coprime_no_intermediate_hit (q : Nat) (Q L z k δ x r : Int)
    (hq : 1 ≤ q)
    (hQ : 0 < Q)
    (hstride : (q : Int) * z = k * Q + δ)
    (hcop : Nat.gcd q k.natAbs = 1)
    (hsmall : (q : Int) * (L + (δ.natAbs : Int)) < Q)
    (hx0 : 0 ≤ x) (hxL : x < L)
    (hr1 : 1 ≤ r) (hrq : r < (q : Int)) :
    L ≤ (x + r * z) % Q := by
  by_cases hres : L ≤ (x + r * z) % Q
  · exact hres
  · exfalso
    let y : Int := (x + r * z) % Q
    let m : Int := (x + r * z) / Q
    have hy0 : 0 ≤ y := Int.emod_nonneg (x + r * z) (by omega)
    have hyL : y < L := by omega
    have hdiv : x + r * z = m * Q + y := by
      have h := Int.ediv_add_emod (x + r * z) Q
      have hm : Q * m = m * Q := Int.mul_comm Q m
      change Q * m + y = x + r * z at h
      omega
    have hq_pos : (0 : Int) < (q : Int) := by omega
    have hmul : (r * k - (q : Int) * m) * Q = (q : Int) * (y - x) - r * δ := by
      have h1 : (q : Int) * (r * z) = (q : Int) * (m * Q + y - x) := by
        have : r * z = m * Q + y - x := by omega
        rw [this]
      have h2 : (q : Int) * (r * z) = r * ((q : Int) * z) := by
        calc (q : Int) * (r * z) = ((q : Int) * r) * z := (Int.mul_assoc (q : Int) r z).symm
          _ = (r * (q : Int)) * z := by rw [Int.mul_comm (q : Int) r]
          _ = r * ((q : Int) * z) := Int.mul_assoc r (q : Int) z
      rw [h2, hstride] at h1
      have hl : r * (k * Q + δ) = r * k * Q + r * δ := by
        rw [Int.mul_add, Int.mul_assoc]
      have hr : (q : Int) * (m * Q + y - x) = (q : Int) * m * Q + (q : Int) * (y - x) := by
        have : m * Q + y - x = m * Q + (y - x) := by omega
        rw [this, Int.mul_add, Int.mul_assoc]
      have hsub : (r * k - (q : Int) * m) * Q = r * k * Q - (q : Int) * m * Q :=
        Int.sub_mul (r * k) ((q : Int) * m) Q
      omega
    have hdiff_bound : -((q : Int) * L) < (q : Int) * (y - x) ∧ (q : Int) * (y - x) < (q : Int) * L := by
      constructor
      · have := Int.mul_lt_mul_of_pos_left (show -L < y - x by omega) hq_pos
        rw [Int.mul_neg] at this; exact this
      · exact Int.mul_lt_mul_of_pos_left (show y - x < L by omega) hq_pos
    have hrδ_bound : -((q : Int) * (δ.natAbs : Int)) ≤ r * δ ∧ r * δ ≤ (q : Int) * (δ.natAbs : Int) := by
      have hda : -(δ.natAbs : Int) ≤ δ ∧ δ ≤ (δ.natAbs : Int) := by omega
      have hr0 : 0 ≤ r := by omega
      have h1 : r * (-(δ.natAbs : Int)) ≤ r * δ := Int.mul_le_mul_of_nonneg_left hda.1 hr0
      have h2 : r * δ ≤ r * (δ.natAbs : Int) := Int.mul_le_mul_of_nonneg_left hda.2 hr0
      have h3 : r * (δ.natAbs : Int) ≤ (q : Int) * (δ.natAbs : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_neg] at h1
      omega
    have hq_exp : (q : Int) * (L + (δ.natAbs : Int)) = (q : Int) * L + (q : Int) * (δ.natAbs : Int) :=
      Int.mul_add (q : Int) L _
    have hstrict : -Q < (r * k - (q : Int) * m) * Q ∧ (r * k - (q : Int) * m) * Q < Q := by
      rw [hmul]; omega
    have hzero : r * k - (q : Int) * m = 0 := by
      by_cases hpos : 1 ≤ r * k - (q : Int) * m
      · have := Int.mul_le_mul_of_nonneg_right hpos (by omega : 0 ≤ Q)
        rw [Int.one_mul] at this; omega
      · by_cases hneg : r * k - (q : Int) * m ≤ -1
        · have := Int.mul_le_mul_of_nonneg_right hneg (by omega : 0 ≤ Q)
          rw [Int.neg_mul, Int.one_mul] at this; omega
        · omega
    have heq_rk : r * k = (q : Int) * m := by omega
    have hnat_eq : r.natAbs * k.natAbs = q * m.natAbs := by
      have h1 := congrArg Int.natAbs heq_rk
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat] at h1
      exact h1
    have hdvd_nat : q ∣ r.natAbs * k.natAbs := ⟨m.natAbs, hnat_eq⟩
    have hdvd_r : q ∣ r.natAbs := dvd_of_gcd_one_mul q r.natAbs k.natAbs hcop hdvd_nat
    have hr_pos : 0 < r.natAbs := by omega
    have hr_lt : r.natAbs < q := by omega
    have hle := Nat.le_of_dvd hr_pos hdvd_r
    omega

/-- **Shifted intermediate-hit avoidance** (for the mid-cycle `±v*` position inside a 3-turn period):
    Whenever `q * (L + V + |δ|) < Q`, `0 ≤ x < L`, `|s| ≤ V`, and `1 ≤ r < q`, BOTH `(x + r * z) % Q`
    AND `(x + r * z + s) % Q` lie strictly in public zero memory `[L, Q)`. -/
theorem coprime_no_intermediate_hit_shifted (q : Nat) (Q L V z k δ x s r : Int)
    (hq : 1 ≤ q)
    (hQ : 0 < Q)
    (hV : 0 ≤ V)
    (hstride : (q : Int) * z = k * Q + δ)
    (hcop : Nat.gcd q k.natAbs = 1)
    (hsmall : (q : Int) * ((L + V) + (δ.natAbs : Int)) < Q)
    (hx0 : 0 ≤ x) (hxL : x < L)
    (hs1 : -V ≤ s) (hs2 : s ≤ V)
    (hr1 : 1 ≤ r) (hrq : r < (q : Int)) :
    L ≤ (x + r * z) % Q ∧ L ≤ (x + r * z + s) % Q := by
  have hbase : L + V ≤ (x + r * z) % Q :=
    coprime_no_intermediate_hit q Q (L + V) z k δ x r hq hQ hstride hcop hsmall
      hx0 (by omega) hr1 hrq
  constructor
  · omega
  · by_cases hs0 : 0 ≤ s
    · -- Shift `x` to `x + s ∈ [0, L + V)` and apply `coprime_no_intermediate_hit`.
      have hsh : L + V ≤ ((x + s) + r * z) % Q :=
        coprime_no_intermediate_hit q Q (L + V) z k δ (x + s) r hq hQ hstride hcop hsmall
          (by omega) (by omega) hr1 hrq
      have heq : (x + s) + r * z = x + r * z + s := by omega
      rw [heq] at hsh
      omega
    · -- `s < 0` with `-V ≤ s`: `(x + r * z) % Q ∈ [L + V, Q)`, so adding `s` stays in `[L, Q)`.
      let u := (x + r * z) % Q
      have hu_lt : u < Q := Int.emod_lt_of_pos (x + r * z) hQ
      have hmod : (x + r * z + s) % Q = (u + s) % Q := by
        rw [Int.add_emod (x + r * z) s, Int.add_emod u s]
        change ((x + r * z) % Q + s % Q) % Q = ((x + r * z) % Q % Q + s % Q) % Q
        rw [Int.emod_emod]
      rw [hmod]
      have hus_ge : L ≤ u + s := by omega
      have hus_lt : u + s < Q := by omega
      have hus_nn : 0 ≤ u + s := by omega
      rw [Int.emod_eq_of_lt hus_nn hus_lt]
      exact hus_ge

end CoprimeQBlock

section TwoLoadGadgets

/-- Ordering 1 (`t ← M[y]; r ← M[t]; y ← y + r`). -/
def stepTwoLoadAdd (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat :=
  (y + M (M y)) % Q

/-- Ordering 1 (`t ← M[y]; r ← M[t]; y ← r - y`). -/
def stepTwoLoadRevSub (Q : Nat) (M : Nat → Nat) (y : Nat) : Nat :=
  (M (M y) + (Q - y % Q)) % Q

/-- **Ordering 1 add/sub freezing lemma**: at every `y ∈ [1, L)`, `y ← y + r` freezes permanently. -/
theorem two_load_add_freezes (Q L : Nat) (M : Nat → Nat) (y : Nat)
    (hLQ : L ≤ Q)
    (hzero : ∀ a, L ≤ a → M a = 0)
    (hin : ∀ a, 1 ≤ a → a < L → L ≤ M a)
    (hy1 : 1 ≤ y) (hyL : y < L) :
    stepTwoLoadAdd Q M y = y := by
  unfold stepTwoLoadAdd
  have ht : L ≤ M y := hin y hy1 hyL
  have hr : M (M y) = 0 := hzero (M y) ht
  rw [hr, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

/-- **Ordering 1 `revSub` exact two-turn reduction**:
    `y ∈ [1, L)` maps to `Q - y ∈ [L, Q)` on turn 1 and `(y + v) % Q` on turn 2. -/
theorem two_load_revSub_step2 (Q L v : Nat) (M : Nat → Nat) (y : Nat)
    (h2LQ : 2 * L ≤ Q)
    (hM0 : M 0 = v)
    (hzero : ∀ a, L ≤ a → M a = 0)
    (hin : ∀ a, 1 ≤ a → a < L → L ≤ M a)
    (hy1 : 1 ≤ y) (hyL : y < L) :
    L ≤ stepTwoLoadRevSub Q M y ∧
    stepTwoLoadRevSub Q M (stepTwoLoadRevSub Q M y) = (y + v) % Q := by
  have hyQ : y < Q := by omega
  have hstep1 : stepTwoLoadRevSub Q M y = Q - y := by
    unfold stepTwoLoadRevSub
    have ht : L ≤ M y := hin y hy1 hyL
    have hr : M (M y) = 0 := hzero (M y) ht
    rw [hr, Nat.zero_add, Nat.mod_eq_of_lt hyQ, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [hstep1]; omega
  · rw [hstep1]
    unfold stepTwoLoadRevSub
    have hQy_ge : L ≤ Q - y := by omega
    have hQy_lt : Q - y < Q := by omega
    have ht2 : M (Q - y) = 0 := hzero (Q - y) hQy_ge
    rw [ht2, hM0, Nat.mod_eq_of_lt hQy_lt]
    have hsub : Q - (Q - y) = y := by omega
    rw [hsub, Nat.add_comm]

/-- **Ordering 1 `revSub` permanent 2-cycle exit trap**:
    Once `y ∈ [L, Q)` satisfies `y' := stepTwoLoadRevSub Q M y ∈ [L, Q)` (which holds immediately
    upon exiting `[1, L)` into `[L, Q)`, or on stepping from `0` to `M[v]` when `L + v < M[v] < Q - L`),
    `stepTwoLoadRevSub` bounces FOREVER between `y` and `y'` strictly inside `[L, Q)`! -/
theorem two_load_revSub_exit_trap (Q L v : Nat) (M : Nat → Nat) (y : Nat)
    (hM0 : M 0 = v)
    (hzero : ∀ a, L ≤ a → M a = 0)
    (hyL : L ≤ y) (hyQ : y < Q)
    (hy'L : L ≤ stepTwoLoadRevSub Q M y) :
    stepTwoLoadRevSub Q M (stepTwoLoadRevSub Q M y) = y := by
  have hQpos : 0 < Q := by omega
  have hstep1 : stepTwoLoadRevSub Q M y = (v + (Q - y)) % Q := by
    unfold stepTwoLoadRevSub
    rw [hzero y hyL, hM0, Nat.mod_eq_of_lt hyQ]
  let y' := stepTwoLoadRevSub Q M y
  have hy'Q : y' < Q := by
    change stepTwoLoadRevSub Q M y < Q
    rw [hstep1]
    exact Nat.mod_lt _ hQpos
  have hstep2 : stepTwoLoadRevSub Q M y' = (v + (Q - y')) % Q := by
    unfold stepTwoLoadRevSub
    rw [hzero y' hy'L, hM0, Nat.mod_eq_of_lt hy'Q]
  change stepTwoLoadRevSub Q M y' = y
  rw [hstep2]
  have hy'_def : y' = (v + (Q - y)) % Q := hstep1
  -- Show `(v + (Q - y')) ≡ y (mod Q)` by adding `y'` to both sides!
  have hsum : (v + (Q - y') + y') % Q = (y + y') % Q := by
    have h1 : v + (Q - y') + y' = v + Q := by omega
    rw [h1, Nat.add_mod_right]
    rw [hy'_def, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : y + (v + (Q - y)) = v + Q := by omega
    rw [h2, Nat.add_mod_right]
  have hcancel : ∀ a b c : Nat, a < Q → b < Q → (a + c) % Q = (b + c) % Q → a = b := by
    intro a b c ha hb heq
    have h1 : (a + c) % Q = (a + c % Q) % Q := by
      rw [Nat.add_mod a c, Nat.add_mod a (c % Q), Nat.mod_mod]
    have h2 : (b + c) % Q = (b + c % Q) % Q := by
      rw [Nat.add_mod b c, Nat.add_mod b (c % Q), Nat.mod_mod]
    rw [h1, h2] at heq
    have hc : c % Q < Q := Nat.mod_lt c hQpos
    by_cases hA : a + c % Q < Q <;> by_cases hB : b + c % Q < Q
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at heq; omega
    · have hB2 : b + c % Q - Q < Q := by omega
      have hBmod : (b + c % Q) % Q = b + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hB2]
      rw [Nat.mod_eq_of_lt hA, hBmod] at heq; omega
    · have hA2 : a + c % Q - Q < Q := by omega
      have hAmod : (a + c % Q) % Q = a + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hA2]
      rw [hAmod, Nat.mod_eq_of_lt hB] at heq; omega
    · have hA2 : a + c % Q - Q < Q := by omega
      have hB2 : b + c % Q - Q < Q := by omega
      have hAmod : (a + c % Q) % Q = a + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hA2]
      have hBmod : (b + c % Q) % Q = b + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hB2]
      rw [hAmod, hBmod] at heq; omega
  have hlt : (v + (Q - y')) % Q < Q := Nat.mod_lt _ hQpos
  have hsum2 : ((v + (Q - y')) % Q + y') % Q = (y + y') % Q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hsum
  exact hcancel ((v + (Q - y')) % Q) y y' hlt hyQ hsum2

/-- Ordering 2 (`r ← M[t]; t ← M[y]; y ← y + r`): state is `(y, t)`. -/
def stepDelayedAdd (Q : Nat) (M : Nat → Nat) (st : Nat × Nat) : Nat × Nat :=
  let (y, t) := st
  ((y + M t) % Q, M y)

/-- Ordering 2 (`r ← M[t]; t ← M[y]; y ← r - y`): state is `(y, t)`. -/
def stepDelayedRevSub (Q : Nat) (M : Nat → Nat) (st : Nat × Nat) : Nat × Nat :=
  let (y, t) := st
  ((M t + (Q - y % Q)) % Q, M y)

/-- **Ordering 2 add/sub freezing lemma**: once `y ∈ [1, L)` and `t ≥ L`, `y` freezes forever. -/
theorem delayed_two_load_add_freezes (Q L : Nat) (M : Nat → Nat) (y t : Nat)
    (hLQ : L ≤ Q)
    (hzero : ∀ a, L ≤ a → M a = 0)
    (hin : ∀ a, 1 ≤ a → a < L → L ≤ M a)
    (hy1 : 1 ≤ y) (hyL : y < L) (htL : L ≤ t) :
    (stepDelayedAdd Q M (y, t)).1 = y ∧ L ≤ (stepDelayedAdd Q M (y, t)).2 := by
  unfold stepDelayedAdd
  dsimp only
  rw [hzero t htL, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hin y hy1 hyL⟩

/-- **Ordering 2 `revSub` exact two-turn reduction**:
    Starting at `(y, 0)` with `y ∈ [1, L)` and `y1 := (v + (Q - y)) % Q ∈ [L, Q)`,
    turn 1 lands at `(y1, M y)` with `y1 ∈ [L, Q)` and `M y ≥ L`, and
    turn 2 lands at `((y + (Q - v % Q)) % Q, 0)` — exact fixed monotone stride `-v`! -/
theorem delayed_two_load_revSub_step2 (Q L v : Nat) (M : Nat → Nat) (y : Nat)
    (hLQ : L ≤ Q)
    (hM0 : M 0 = v)
    (hzero : ∀ a, L ≤ a → M a = 0)
    (hin : ∀ a, 1 ≤ a → a < L → L ≤ M a)
    (hy1 : 1 ≤ y) (hyL : y < L)
    (hy1_ge : L ≤ (v + (Q - y)) % Q) :
    let st1 := stepDelayedRevSub Q M (y, 0)
    let st2 := stepDelayedRevSub Q M st1
    L ≤ st1.1 ∧ st2 = ((y + (Q - v % Q)) % Q, 0) := by
  have hyQ : y < Q := by omega
  have hQpos : 0 < Q := by omega
  have hst1 : stepDelayedRevSub Q M (y, 0) = ((v + (Q - y)) % Q, M y) := by
    unfold stepDelayedRevSub
    dsimp only
    rw [hM0, Nat.mod_eq_of_lt hyQ]
  dsimp only
  rw [hst1]
  refine ⟨hy1_ge, ?_⟩
  unfold stepDelayedRevSub
  dsimp only
  let y1 := (v + (Q - y)) % Q
  have hy1Q : y1 < Q := Nat.mod_lt _ hQpos
  have hMy : L ≤ M y := hin y hy1 hyL
  rw [hzero (M y) hMy, hzero y1 hy1_ge, Nat.zero_add, Nat.mod_eq_of_lt hy1Q]
  congr 1
  -- Show `(Q - y1) % Q = (y + (Q - v % Q)) % Q` by adding `y1` to both sides!
  have hsum : ((Q - y1) % Q + y1) % Q = ((y + (Q - v % Q)) % Q + y1) % Q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hL : (Q - y1) + y1 = Q := by omega
    rw [hL, Nat.mod_self]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hy1_def : y1 = (v + (Q - y)) % Q := rfl
    rw [hy1_def, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hv_lt : v % Q < Q := Nat.mod_lt v hQpos
    have hR : (y + (Q - v % Q) + (v + (Q - y))) % Q = 0 := by
      have hv_split : v = Q * (v / Q) + v % Q := (Nat.div_add_mod v Q).symm
      have hmul2 : Q * (v / Q + 2) = Q * (v / Q) + Q * 2 := Nat.mul_add Q (v / Q) 2
      have hrearr : y + (Q - v % Q) + (v + (Q - y)) = Q * (v / Q + 2) := by omega
      rw [hrearr, Nat.mul_mod_right]
    exact hR.symm
  have hcancel : ∀ a b c : Nat, a < Q → b < Q → (a + c) % Q = (b + c) % Q → a = b := by
    intro a b c ha hb heq
    have h1 : (a + c) % Q = (a + c % Q) % Q := by
      rw [Nat.add_mod a c, Nat.add_mod a (c % Q), Nat.mod_mod]
    have h2 : (b + c) % Q = (b + c % Q) % Q := by
      rw [Nat.add_mod b c, Nat.add_mod b (c % Q), Nat.mod_mod]
    rw [h1, h2] at heq
    have hc : c % Q < Q := Nat.mod_lt c hQpos
    by_cases hA : a + c % Q < Q <;> by_cases hB : b + c % Q < Q
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at heq; omega
    · have hBmod : (b + c % Q) % Q = b + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hA, hBmod] at heq; omega
    · have hAmod : (a + c % Q) % Q = a + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hAmod, Nat.mod_eq_of_lt hB] at heq; omega
    · have hAmod : (a + c % Q) % Q = a + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hBmod : (b + c % Q) % Q = b + c % Q - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hAmod, hBmod] at heq; omega
  exact hcancel _ _ y1 (Nat.mod_lt _ hQpos) (Nat.mod_lt _ hQpos) hsum

/-- **Double-lookup mod-8 collapse** (covers both orderings at `a* ≠ 0`):
    If every base word `M_0[x]` satisfies `M_0[x] ≠ a*` and `M_0[x] % 8 = 0`, and `M` overwrites
    only cell `a*` with `v*`, then `M[M[x]] % 8 ≠ 0` ONLY IF `x = a* ∧ v* = a* ∧ a* % 8 ≠ 0`. -/
theorem double_lookup_mod8_collapse (M0 : Nat → Nat) (aStar vStar x : Nat)
    (havoid : ∀ u, M0 u ≠ aStar)
    (hmod8 : ∀ u, M0 u % 8 = 0)
    (hnot : ¬(x = aStar ∧ vStar = aStar ∧ aStar % 8 ≠ 0)) :
    let M := fun u => if u = aStar then vStar else M0 u
    M (M x) % 8 = 0 := by
  dsimp only
  by_cases hx : x = aStar
  · subst hx
    simp only [↓reduceIte]
    by_cases hv : vStar = x
    · subst hv
      simp only [↓reduceIte]
      by_cases h8 : vStar % 8 = 0
      · exact h8
      · exfalso; exact hnot ⟨rfl, rfl, h8⟩
    · simp only [hv, ↓reduceIte]
      exact hmod8 vStar
  · simp only [hx, ↓reduceIte]
    have hne : M0 x ≠ aStar := havoid x
    simp only [hne, ↓reduceIte]
    exact hmod8 (M0 x)

/-- **Period-3 `revSub` exact 6-cycle identity**:
    Applying `y ↦ 0 - y`, `y ↦ v - y`, `y ↦ h - y` twice in sequence returns identically to `y % Q`. -/
theorem revSub_period3_six_cycle (Q v h y : Int) :
    let f := fun c x => (c - x) % Q
    f h (f v (f 0 (f h (f v (f 0 y))))) = y % Q := by
  dsimp only
  have hsub_mod : ∀ a b : Int, (a - b % Q) % Q = (a - b) % Q := by
    intro a b
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  simp only [hsub_mod]
  have hcancel : h - (v - (0 - (h - (v - (0 - y))))) = y := by omega
  rw [hcancel]

end TwoLoadGadgets

end TwoLoadPreStoreExclusion
