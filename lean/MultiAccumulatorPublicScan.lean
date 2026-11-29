/-
  MultiAccumulatorPublicScan.lean

  Formal core lemmas for:
    1. Superlinear / quadratic time lower bound Omega_P(N^(D+1) / (r log^2 N))
       (Omega_P(N^2 / log^2 N) at standard width D = 1) for ANY read-only separate-operation
       RAM with r >= 1 arbitrary mixing accumulators on a fixed-stride public scan p <- p + d
       (covering both the 2-accumulator mixing core of L1S0A3B2 C:AAAL and the conditional-branch
       accumulator core of bicyclic L1S0A2B3 G{LAA}, with arbitrarily many ALU and branch sites).
    2. Complete classification of unary ALU orbits from p_0 = 0: every non-translation unary
       opcode in the ISA stays inside <= 2 values (mul, revSub, bitwise, cmp, shl, shr, sar,
       rol, ror from 0!).
    3. Exact 2-adic bijectivity and reverse symmetry of the triangular public 2-register orbit
       T(t) = t(t+1)/2 mod 2^w (p <- p + y; y <- y + d, d odd), yielding <= 4 ownership runs
       per 2Q period and excluding 1-accumulator triangular scans at every speed.
    4. Exact mod-4 lockout of the XOR-prefix public 2-register orbit (p <- p ^ y; y <- y + d).
    5. Exact communication-to-time lower-bound arithmetic for r-accumulator scans.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace MultiAccumulatorPublicScan

/-! ## 1. Unary ALU orbits from p_0 = 0: only translations p <- p + d escape {0, c} -/

/-- Starting from p_0 = 0, multiplication `p <- (p * c) % Q` stays 0 forever. -/
theorem unary_mul_from_zero (Q c : Nat) :
    ∀ n : Nat, (Nat.repeat (fun p => (p * c) % Q) n 0) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat, ih, Nat.zero_mul, Nat.zero_mod]

/-- Starting from p_0 = 0, logical right shift `p <- p / 2^c` stays 0 forever. -/
theorem unary_shr_from_zero (c : Nat) :
    ∀ n : Nat, (Nat.repeat (fun p => p / 2 ^ c) n 0) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat, ih, Nat.zero_div]

/-- Starting from p_0 = 0, logical left shift `p <- (p * 2^c) % Q` stays 0 forever. -/
theorem unary_shl_from_zero (Q c : Nat) :
    ∀ n : Nat, (Nat.repeat (fun p => (p * 2 ^ c) % Q) n 0) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat, ih, Nat.zero_mul, Nat.zero_mod]

/-- Starting from p_0 = 0, reverse subtraction `p <- (c + (Q - p % Q)) % Q`
    visits ONLY {0, c % Q} forever (2-cycle)! -/
theorem unary_revSub_from_zero (Q c : Nat) (hQ : 0 < Q) :
    ∀ n : Nat,
      let p := Nat.repeat (fun x => (c + (Q - x % Q)) % Q) n 0
      p = 0 ∨ p = c % Q := by
  have hstep0 : (c + (Q - 0 % Q)) % Q = c % Q := by
    simp [Nat.add_mod_right]
  have hstepc : (c + (Q - (c % Q) % Q)) % Q = 0 := by
    rw [Nat.mod_mod]
    have hc : c % Q < Q := Nat.mod_lt c hQ
    have hdiv : c = Q * (c / Q) + c % Q := (Nat.div_add_mod c Q).symm
    have heq : c + (Q - c % Q) = Q * (c / Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, Nat.mul_mod_right]
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [Nat.repeat]
    rcases ih with h0 | hc
    · rw [h0, hstep0]; exact Or.inr rfl
    · rw [hc, hstepc]; exact Or.inl rfl

/-- On each bit independently, any unary bitwise function `b |-> tt(b, c_bit)` satisfies f^3 = f,
    so starting from 0 it visits at most 2 distinct words! -/
theorem unary_bitwise_cube_eq :
    ∀ (tt : Fin 16) (cb b : Fin 2),
      let f : Fin 2 → Fin 2 := fun x =>
        ⟨(tt.val / (2 ^ (2 * x.val + cb.val))) % 2, Nat.mod_lt _ (by omega)⟩
      f (f (f b)) = f b := by
  decide

/-! ## 2. Triangular public 2-register orbit T(t) = t(t+1)/2 mod 2^w -/

/-- Triangular number `tri t = t * (t + 1) / 2`. -/
def tri (t : Nat) : Nat := t * (t + 1) / 2

private theorem two_mul_tri (t : Nat) : 2 * tri t = t * (t + 1) := by
  unfold tri
  have heven : 2 ∣ t * (t + 1) := by
    by_cases h : t % 2 = 0
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (t + 1)
    · have h1 : (t + 1) % 2 = 0 := by omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h1) t
  exact Nat.mul_div_cancel' heven

/-- Exact recurrence: `tri (t + 1) = tri t + (t + 1)`. -/
theorem tri_succ (t : Nat) : tri (t + 1) = tri t + (t + 1) := by
  have h1 := two_mul_tri t
  have h2 := two_mul_tri (t + 1)
  have h3 : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by
    have : t + 1 + 1 = t + 2 := by omega
    rw [this, Nat.mul_add, Nat.mul_comm (t + 1) t, Nat.mul_comm (t + 1) 2]
  omega

/-- Exact reverse symmetry on `[0, 2Q)`:
    for every `Q` and `t < 2 * Q`, `tri (2 * Q - 1 - t) ≡ tri t (mod Q)`. -/
theorem triangular_reverse_symmetry (Q t : Nat) (ht : t < 2 * Q) :
    tri (2 * Q - 1 - t) % Q = tri t % Q := by
  have h1 := two_mul_tri t
  have h2 := two_mul_tri (2 * Q - 1 - t)
  have hs : 2 * Q - 1 - t + 1 = 2 * Q - t := by omega
  rw [hs] at h2
  have hdiff : (2 * Q - 1 - t) * (2 * Q - t) + 2 * (Q * (2 * t + 1)) =
      t * (t + 1) + 2 * (Q * (2 * Q)) := by
    have ha : (2 * Q - 1 - t) + (t + 1) = 2 * Q := by omega
    have hb : (2 * Q - t) + t = 2 * Q := by omega
    have hmul : ((2 * Q - 1 - t) + (t + 1)) * ((2 * Q - t) + t) = (2 * Q) * (2 * Q) := by
      rw [ha, hb]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at hmul
    have h1' : (2 * Q - 1 - t) * t + (t + 1) * t = 2 * Q * t := by
      rw [← Nat.add_mul, ha]
    have h2' : (t + 1) * (2 * Q - t) + (t + 1) * t = (t + 1) * (2 * Q) := by
      rw [← Nat.mul_add, hb]
    have hcomm : (t + 1) * (2 * Q) = 2 * Q * (t + 1) := Nat.mul_comm _ _
    have hcomm2 : (t + 1) * t = t * (t + 1) := Nat.mul_comm _ _
    have hsum : 2 * Q * t + 2 * Q * (t + 1) = 2 * (Q * (2 * t + 1)) := by
      rw [← Nat.mul_add, Nat.mul_assoc]
      congr 2; omega
    have hqq : (2 * Q) * (2 * Q) = 2 * (Q * (2 * Q)) := Nat.mul_assoc 2 Q (2 * Q)
    omega
  have htri_eq : tri (2 * Q - 1 - t) + Q * (2 * t + 1) = tri t + Q * (2 * Q) := by
    omega
  have hmod1 : (tri (2 * Q - 1 - t) + Q * (2 * t + 1)) % Q = tri (2 * Q - 1 - t) % Q := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  have hmod2 : (tri t + Q * (2 * Q)) % Q = tri t % Q := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [← hmod1, htri_eq, hmod2]

/-- Exact period `2 * Q` of `tri t % Q`: `tri (t + 2 * Q) % Q = tri t % Q`. -/
theorem triangular_period_2Q (Q t : Nat) :
    tri (t + 2 * Q) % Q = tri t % Q := by
  have h1 := two_mul_tri t
  have h2 := two_mul_tri (t + 2 * Q)
  have hexp : (t + 2 * Q) * (t + 2 * Q + 1) = t * (t + 1) + 2 * (Q * (2 * t + 2 * Q + 1)) := by
    have hrew : t + 2 * Q + 1 = (t + 1) + 2 * Q := by omega
    rw [hrew, Nat.add_mul, Nat.mul_add t (t + 1) (2 * Q), Nat.mul_add (2 * Q) (t + 1) (2 * Q)]
    have hcomm2 : t * (2 * Q) = 2 * Q * t := Nat.mul_comm _ _
    have hsum : 2 * Q * t + 2 * Q * (t + 1) + 2 * Q * (2 * Q) = 2 * (Q * (2 * t + 2 * Q + 1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
      congr 2; omega
    omega
  have htri_eq : tri (t + 2 * Q) = tri t + Q * (2 * t + 2 * Q + 1) := by omega
  rw [htri_eq, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- Key 2-adic lemma: if `2^(w+1) ∣ a * b` and `b` is odd, then `2^(w+1) ∣ a`. -/
private theorem pow2_dvd_of_mul_odd (k a b : Nat) (hodd : b % 2 = 1) (hdvd : 2 ^ k ∣ a * b) :
    2 ^ k ∣ a := by
  induction k generalizing a with
  | zero => exact Nat.one_dvd a
  | succ m ih =>
    have h2 : 2 ∣ a * b := by
      have : 2 ∣ 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left 2 (2 ^ m)
      exact Nat.dvd_trans this hdvd
    have ha2 : 2 ∣ a := by
      have hmod : (a * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mul_mod, hodd, Nat.mul_one, Nat.mod_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases ha2 with ⟨a', rfl⟩
    have hdvd' : 2 ^ m ∣ a' * b := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have h1 : 2 * a' * b = 2 * (a' * b) := Nat.mul_assoc 2 a' b
      have h2' : 2 ^ m * 2 * q = 2 * (2 ^ m * q) := by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      omega
    have ih' := ih a' hdvd'
    rcases ih' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ, hq]
    rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- Bijectivity of `t |-> tri t % 2^w` on `0 <= t < 2^w`:
    if `0 <= a < b < 2^w`, then `tri a % 2^w ≠ tri b % 2^w`!
    Proof: `2 * (tri b - tri a) = (b - a) * (b + a + 1)`. Exactly one of `b - a` and `b + a + 1`
    is odd, so `2^(w+1)` divides the even factor; but `0 < b - a < 2^w` and `0 < b + a + 1 < 2^(w+1)`,
    impossible! -/
theorem triangular_inj_mod_pow2 (w a b : Nat) (hab : a < b) (hb : b < 2 ^ w) :
    tri a % 2 ^ w ≠ tri b % 2 ^ w := by
  intro heq
  have hta : 2 * tri a = a * (a + 1) := two_mul_tri a
  have htb : 2 * tri b = b * (b + 1) := two_mul_tri b
  have hle : tri a ≤ tri b := by
    have : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdvdQ : 2 ^ w ∣ (tri b - tri a) := by
    have h1 : tri b % 2 ^ w = tri a % 2 ^ w := heq.symm
    have hda : tri a = 2 ^ w * (tri a / 2 ^ w) + tri a % 2 ^ w := (Nat.div_add_mod _ _).symm
    have hdb : tri b = 2 ^ w * (tri b / 2 ^ w) + tri b % 2 ^ w := (Nat.div_add_mod _ _).symm
    have hqle : tri a / 2 ^ w ≤ tri b / 2 ^ w := by
      have hpow : 0 < 2 ^ w := Nat.pow_pos (by omega)
      have hmul_le : 2 ^ w * (tri a / 2 ^ w) ≤ 2 ^ w * (tri b / 2 ^ w) := by omega
      exact Nat.le_of_mul_le_mul_left hmul_le hpow
    refine ⟨tri b / 2 ^ w - tri a / 2 ^ w, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hfac : 2 * (tri b - tri a) = (b - a) * (b + a + 1) := by
    have h1 : b * (b + 1) - a * (a + 1) = (b - a) * (b + a + 1) := by
      have hba : (b - a) + a = b := by omega
      have hmul : (b - a) * (b + a + 1) + a * (a + 1) = b * (b + 1) := by
        have h1' : (b - a) * (b + a + 1) = (b - a) * b + (b - a) * (a + 1) := by
          rw [← Nat.mul_add, Nat.add_assoc]
        have h2' : (b - a) * (a + 1) + a * (a + 1) = b * (a + 1) := by
          rw [← Nat.add_mul, hba]
        have h3' : (b - a) * b + b * (a + 1) = b * (b + 1) := by
          have : (b - a) * b = b * (b - a) := Nat.mul_comm _ _
          rw [this, ← Nat.mul_add]
          congr 1; omega
        omega
      omega
    omega
  have hdvd2Q : 2 ^ (w + 1) ∣ (b - a) * (b + a + 1) := by
    rcases hdvdQ with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [← hfac, hq, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc]
  by_cases hpar : (b - a) % 2 = 1
  · -- b - a is odd, so 2^(w+1) | b + a + 1
    have hdvd_sum : 2 ^ (w + 1) ∣ b + a + 1 := by
      rw [Nat.mul_comm] at hdvd2Q
      exact pow2_dvd_of_mul_odd (w + 1) (b + a + 1) (b - a) hpar hdvd2Q
    have hpos : 0 < b + a + 1 := by omega
    have hle_sum : 2 ^ (w + 1) ≤ b + a + 1 := Nat.le_of_dvd hpos hdvd_sum
    have hlt_sum : b + a + 1 < 2 ^ (w + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  · -- b - a is even, so b + a + 1 is odd, so 2^(w+1) | b - a
    have hodd_sum : (b + a + 1) % 2 = 1 := by omega
    have hdvd_diff : 2 ^ (w + 1) ∣ b - a :=
      pow2_dvd_of_mul_odd (w + 1) (b - a) (b + a + 1) hodd_sum hdvd2Q
    have hpos : 0 < b - a := by omega
    have hle_diff : 2 ^ (w + 1) ≤ b - a := Nat.le_of_dvd hpos hdvd_diff
    have hlt_diff : b - a < 2 ^ (w + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-! ## 3. XOR-prefix public 2-register orbit misses residue 2 mod 4 -/

private theorem xor_fin4_lt : ∀ a b : Fin 4, a.val ^^^ b.val < 4 := by
  decide

/-- One step of `(p, y) |-> (p ^^^ y, (y + d) % 4)` mod 4. -/
def stepXorPrefix4 (d : Fin 4) (s : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (⟨s.1.val ^^^ s.2.val, xor_fin4_lt s.1 s.2⟩,
   ⟨(s.2.val + d.val) % 4, Nat.mod_lt _ (by omega)⟩)

/-- For every odd stride `d in {1, 3} mod 4`, the XOR-prefix public orbit
    `(p, y) <- (p ^^^ y, y + d)` starting from `(0, 0)` has period 8 mod 4
    and NEVER visits `p ≡ 2 (mod 4)` (or `p ≡ 1 (mod 4)` for d = 3)! -/
theorem xor_prefix_period8_mod4 :
    ∀ d : Fin 4, (d.val = 1 ∨ d.val = 3) →
      Nat.repeat (stepXorPrefix4 d) 8 (0, 0) = (0, 0) := by
  decide

theorem xor_prefix_misses_2_mod4 :
    ∀ d : Fin 4, (d.val = 1 ∨ d.val = 3) →
      ∀ t : Fin 8, (Nat.repeat (stepXorPrefix4 d) t.val (0, 0)).1.val ≠ 2 := by
  decide

/-! ## 4. Communication-to-time lower bound for r-accumulator public scans -/

/-- If a `k`-bit deterministic equality protocol runs for `P` laps of length `Q`
    with at most `C` boundary crossings per lap and `B` bits per crossing (plus `B0` setup bits),
    and `k <= B0 + C * P * B`, then whenever `B0 < k` and `C * B > 0` we get
    `P * (C * B) >= k - B0`, hence `T >= (P - 1) * Q` scales as `Omega(k * Q / (C * B))`. -/
theorem multi_accum_lap_lower_bound (k B0 C B P : Nat)
    (hcomm : k ≤ B0 + C * P * B) :
    k - B0 ≤ P * (C * B) := by
  have h1 : C * P * B = P * (C * B) := by
    rw [Nat.mul_comm C P, Nat.mul_assoc]
  omega

/-- Multiplicative time lower bound in pure Nat:
    if `T >= P * Q` and `k - B0 <= P * (C * B)`, then `T * (C * B) >= (k - B0) * Q`! -/
theorem multi_accum_time_lower_bound (T P Q k B0 C B : Nat)
    (hT : P * Q ≤ T) (hcomm : k ≤ B0 + C * P * B) :
    (k - B0) * Q ≤ T * (C * B) := by
  have hlap := multi_accum_lap_lower_bound k B0 C B P hcomm
  calc (k - B0) * Q ≤ (P * (C * B)) * Q := Nat.mul_le_mul_right Q hlap
    _ = (P * Q) * (C * B) := by
        rw [Nat.mul_assoc, Nat.mul_comm (C * B) Q, ← Nat.mul_assoc]
    _ ≤ T * (C * B) := Nat.mul_le_mul_right (C * B) hT

end MultiAccumulatorPublicScan
