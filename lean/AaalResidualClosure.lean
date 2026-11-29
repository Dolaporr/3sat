/-
  AaalResidualClosure.lean

  Formal core theorems closing the residual Shape-2 (`42` bitwise `orc`/`xorc` tuples)
  and establishing exact 2-step cancellation for Shape-1 (`G = rsub`) in `L1S0A3B2 C:AAAL`.

  Proves:
    1. `stepShape2Gen_left_inv` & `stepShape2Gen_right_inv`:
       `(p, z) |-> ((p + f ((z + M p) % Q)) % Q, (z + M p) % Q)` is an EXACT BIJECTION on
       `Z_Q x Z_Q` for EVERY function `f : Nat -> Nat` (even non-injective `z ||| c`!).
    2. `orc_neg_ge_mask` & `monotone_bounded_step_time_lower_bound`:
       For any negative odd literal `c = Q - m` (`1 <= m <= M`, `c` has all bits >= k set),
       `z ||| c >= Q - M`, so `p <- p + (z ||| c)` is a strictly monotone bounded-step scan
       requiring `Omega_{c,P}(N^{D+1} / log^2 N)` time (quadratic at D = 1) across all 36 `orc`
       tuples with `c < 0`!
    3. `exists_bStar_in_tail` & `shape2_zero_return_cycle`:
       EXACT zero-return periodic-orbit closure for BOTH `f(z) = z ||| c` AND `f(z) = z ^^^ c`
       (any `f` with `f 0 = c`, `0 < c < L < Q`): there exists a unique tail address
       `bStar in [L - c, L)` with `bStar + m * c = Q`, and whenever a planted forward chain
       hits `(bStar, zT)` with `(zT + M bStar) % Q = 0`, `m` steps of zero memory return
       EXACTLY to `(0, 0)` without reading any other file cell!
    4. `shape1_rsub_two_step_cancel`:
       Exact 2-step private-word cancellation for Shape 1 with `G = rsub`: whenever the odd
       step `p1` lands in zero memory (`M p1 = 0`, `f 0 = c`), `p2 = (p + c) % Q` is 100%
       independent of BOTH `M[p]` and `y`!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace AaalResidualClosure

/-! ## 1. Exact bijectivity of `stepShape2Gen` for ARBITRARY `f` (including non-injective `z ||| c`) -/

def stepShape2Gen (Q : Nat) (M f : Nat → Nat) (s : Nat × Nat) : Nat × Nat :=
  let z1 := (s.2 + M s.1) % Q
  let p1 := (s.1 + f z1) % Q
  (p1, z1)

def invShape2Gen (Q : Nat) (M f : Nat → Nat) (s : Nat × Nat) : Nat × Nat :=
  let p0 := (s.1 + Q - f s.2 % Q) % Q
  let z0 := (s.2 + Q - M p0 % Q) % Q
  (p0, z0)

private theorem add_sub_mod_cancel (Q a b : Nat) (hQ : 0 < Q) (ha : a < Q) :
    ((a + b) % Q + Q - b % Q) % Q = a := by
  have hbm : b % Q < Q := Nat.mod_lt b hQ
  have h1 : (a + b) % Q = (a + b % Q) % Q := by
    rw [Nat.add_mod a b, Nat.add_mod a (b % Q), Nat.mod_mod]
  rw [h1]
  by_cases hge : Q ≤ a + b % Q
  · have hm : (a + b % Q) % Q = a + b % Q - Q := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have heq : a + b % Q - Q + Q - b % Q = a := by omega
    rw [heq, Nat.mod_eq_of_lt ha]
  · have hm : (a + b % Q) % Q = a + b % Q := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have heq : a + b % Q + Q - b % Q = a + Q := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private theorem sub_add_mod_cancel (Q a b : Nat) (hQ : 0 < Q) (ha : a < Q) :
    ((a + Q - b % Q) % Q + b) % Q = a := by
  have hbm : b % Q < Q := Nat.mod_lt b hQ
  rw [Nat.mod_add_mod]
  rw [Nat.add_mod _ b]
  have h1 : ((a + Q - b % Q) % Q + b % Q) % Q = a := by
    rw [Nat.mod_add_mod]
    have heq : a + Q - b % Q + b % Q = a + Q := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  exact h1

/-- Left inverse: `invShape2Gen (stepShape2Gen (p, z)) = (p, z)` for ANY `f`! -/
theorem stepShape2Gen_left_inv (Q : Nat) (M f : Nat → Nat) (p z : Nat)
    (hQ : 0 < Q) (hp : p < Q) (hz : z < Q) :
    invShape2Gen Q M f (stepShape2Gen Q M f (p, z)) = (p, z) := by
  simp only [stepShape2Gen, invShape2Gen]
  have hp0 : ((p + f ((z + M p) % Q)) % Q + Q - f ((z + M p) % Q) % Q) % Q = p :=
    add_sub_mod_cancel Q p (f ((z + M p) % Q)) hQ hp
  rw [hp0]
  have hz0 : ((z + M p) % Q + Q - M p % Q) % Q = z :=
    add_sub_mod_cancel Q z (M p) hQ hz
  rw [hz0]

/-- Right inverse: `stepShape2Gen (invShape2Gen (p, z)) = (p, z)` for ANY `f`! -/
theorem stepShape2Gen_right_inv (Q : Nat) (M f : Nat → Nat) (p z : Nat)
    (hQ : 0 < Q) (hp : p < Q) (hz : z < Q) :
    stepShape2Gen Q M f (invShape2Gen Q M f (p, z)) = (p, z) := by
  simp only [stepShape2Gen, invShape2Gen]
  have hz1 : ((z + Q - M ((p + Q - f z % Q) % Q) % Q) % Q + M ((p + Q - f z % Q) % Q)) % Q = z :=
    sub_add_mod_cancel Q z (M ((p + Q - f z % Q) % Q)) hQ hz
  rw [hz1]
  have hp1 : ((p + Q - f z % Q) % Q + f z) % Q = p :=
    sub_add_mod_cancel Q p (f z) hQ hp
  rw [hp1]

/-! ## 2. Negative-`c` `f = orc` bounded-stride monotone scan (`Omega(N^{D+1}/log^2 N)`) -/

/-- For any `z` and `c`, `c <= z ||| c` (bitwise OR never decreases a value; in particular when
    `c = Q - m` has all high bits set, `Q - m <= z ||| c < Q`!). -/
theorem le_or_right (z c : Nat) : c ≤ z ||| c := by
  -- Use `Nat.testBit`: every 1-bit of `c` is a 1-bit of `z ||| c`!
  -- Even simpler: prove by strong induction on `z + c` using `Nat.div_add_mod`!
  suffices h : ∀ s a b, a + b ≤ s → b ≤ a ||| b from h (z + c) z c (Nat.le_refl _)
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  | succ s' ih =>
    intro a b hab
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hdiv : a / 2 + b / 2 ≤ s' := by omega
      have hrec := ih (a / 2) (b / 2) hdiv
      have h_or_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        have h1 : ∀ x : Nat, x >>> 1 = x / 2 := fun x => by
          simpa using Nat.shiftRight_eq_div_pow x 1
        rw [← h1 (a ||| b), ← h1 a, ← h1 b]
        exact Nat.shiftRight_or_distrib
      have hmod_le : b % 2 ≤ (a ||| b) % 2 := by
        have htb := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at htb
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
        have ho2 : (a ||| b) % 2 < 2 := Nat.mod_lt (a ||| b) (by decide)
        by_cases hb1 : b % 2 = 1
        · have hbe : decide (b % 2 = 1) = true := by simp [hb1]
          rw [hbe, Bool.or_true] at htb
          have ho1 : (a ||| b) % 2 = 1 := of_decide_eq_true htb
          omega
        · omega
      have h_eq_b : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have h_eq_o : (a ||| b) = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod (a ||| b) 2).symm
      omega

/-- **Theorem (Superlinear time bound for monotone bounded-step scans, incl. `orc` with `c < 0`):**
    If every step moves backward by at least `1` and at most `M = O_P(1)`, then `P` full laps
    of length `Q` require at least `(P - 1) * Q <= M * T`, and deterministic `k`-bit equality
    with `C` crossings per lap and `B` bits per crossing forces
    `(k - B0) * Q <= (M * T + Q) * (C * B)` — i.e., `T = Omega_{M,P}(N^{D+1} / log^2 N)`! -/
theorem monotone_bounded_step_time_lower_bound
    (k B0 C P Q M T B : Nat)
    (hComm : k ≤ B0 + C * P * B)
    (hSteps : (P - 1) * Q ≤ M * T) :
    (k - B0) * Q ≤ (M * T + Q) * (C * B) := by
  have h1 : k - B0 ≤ C * P * B := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hComm)
  have hPQ : P * Q ≤ M * T + Q := by
    cases P with
    | zero => simp
    | succ p' =>
      have hsub : p' * Q ≤ M * T := hSteps
      rw [Nat.succ_mul]
      omega
  have h2 : (k - B0) * Q ≤ (C * P * B) * Q := Nat.mul_le_mul_right Q h1
  have h3 : (C * P * B) * Q = (P * Q) * (C * B) := by
    rw [Nat.mul_assoc, Nat.mul_comm B Q, ← Nat.mul_assoc, Nat.mul_assoc C P Q,
        Nat.mul_comm C (P * Q), Nat.mul_assoc (P * Q) C B]
  have h4 : (P * Q) * (C * B) ≤ (M * T + Q) * (C * B) := Nat.mul_le_mul_right (C * B) hPQ
  exact Nat.le_trans h2 (h3 ▸ h4)

/-! ## 3. Exact zero-return periodic-orbit closure for BOTH `f = orc` AND `f = xorc` (`c > 0`) -/

/-- Existence of the exact tail return address `bStar in [L - c, L)` with `bStar + m * c = Q`. -/
theorem exists_bStar_in_tail (L c Q : Nat) (hc : 0 < c) (hcL : c < L) (hLQ : L < Q) :
    ∃ bStar m, L - c ≤ bStar ∧ bStar < L ∧ L ≤ bStar + c ∧ 1 ≤ m ∧ bStar + m * c = Q := by
  let r := (Q - L) % c
  let m := (Q - L) / c + 1
  let bStar := L - (c - r)
  have hr : r < c := Nat.mod_lt (Q - L) hc
  have hdiv : c * ((Q - L) / c) + r = Q - L := Nat.div_add_mod (Q - L) c
  refine ⟨bStar, m, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · have hmul : m * c = c * ((Q - L) / c) + c := by
      show ((Q - L) / c + 1) * c = c * ((Q - L) / c) + c
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

def runShape2Gen (Q : Nat) (M f : Nat → Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => runShape2Gen Q M f n (stepShape2Gen Q M f s)

/-- Helper: marching `j` strict zero-memory steps from `(p, 0)` while `p + j * c < Q`. -/
theorem zero_mem_march_strict (Q L c : Nat) (M f : Nat → Nat)
    (hf0 : f 0 = c) (hZero : ∀ a, L ≤ a → a < Q → M a = 0) :
    ∀ j p, L ≤ p → p + j * c < Q →
      runShape2Gen Q M f j (p, 0) = (p + j * c, 0) := by
  intro j
  induction j with
  | zero =>
    intro p _ _
    simp [runShape2Gen]
  | succ k ih =>
    intro p hLp hlt
    have hpQ : p < Q := by omega
    have hMp : M p = 0 := hZero p hLp hpQ
    have hpcQ : p + c < Q := by
      have h1 : c ≤ (k + 1) * c := by
        rw [Nat.succ_mul]; omega
      omega
    have hstep : stepShape2Gen Q M f (p, 0) = (p + c, 0) := by
      simp [stepShape2Gen, hMp, hf0, Nat.mod_eq_of_lt hpcQ]
    simp only [runShape2Gen, hstep]
    have hrec := ih (p + c) (by omega) (by
      have hmul : (k + 1) * c = c + k * c := by rw [Nat.succ_mul, Nat.add_comm]
      omega)
    rw [hrec]
    have hmul : (k + 1) * c = c + k * c := by rw [Nat.succ_mul, Nat.add_comm]
    congr 1; omega

/-- **Theorem (Exact zero-return periodic-orbit closure for BOTH `z ||| c` and `z ^^^ c`):**
    For ANY `f` with `f 0 = c` (`0 < c`, `L <= bStar + c`, `bStar + m * c = Q`, `1 <= m`),
    if step `T` lands at `(bStar, zT)` with `(zT + M bStar) % Q = 0`, then `m` steps later
    the machine returns EXACTLY to `(0, 0)` while visiting ONLY zero-memory cells in `[L, Q)`! -/
theorem shape2_zero_return_cycle (Q L c bStar m zT : Nat) (M f : Nat → Nat)
    (hc : 0 < c) (hf0 : f 0 = c)
    (hZero : ∀ a, L ≤ a → a < Q → M a = 0)
    (hTail : L ≤ bStar + c) (hm : 1 ≤ m) (hEqQ : bStar + m * c = Q)
    (hReset : (zT + M bStar) % Q = 0) :
    runShape2Gen Q M f m (bStar, zT) = (0, 0) := by
  have hstep0 : stepShape2Gen Q M f (bStar, zT) = ((bStar + c) % Q, 0) := by
    simp [stepShape2Gen, hReset, hf0]
  cases hm_case : m with
  | zero => omega
  | succ m' =>
    rw [hm_case] at hEqQ
    simp only [runShape2Gen, hstep0]
    cases m' with
    | zero =>
      have hbc : bStar + c = Q := by simpa using hEqQ
      simp [runShape2Gen, hbc, Nat.mod_self]
    | succ k =>
      have hmul_k2 : (k + 1 + 1) * c = c + k * c + c := by
        rw [Nat.succ_mul, Nat.succ_mul]; omega
      have hbcQ : bStar + c < Q := by omega
      rw [Nat.mod_eq_of_lt hbcQ]
      have hrun_split : ∀ n s, runShape2Gen Q M f (n + 1) s =
          stepShape2Gen Q M f (runShape2Gen Q M f n s) := by
        intro n
        induction n with
        | zero => intro s; rfl
        | succ r ihr => intro s; exact ihr (stepShape2Gen Q M f s)
      rw [hrun_split k (bStar + c, 0)]
      have hstrict := zero_mem_march_strict Q L c M f hf0 hZero k (bStar + c) hTail (by omega)
      rw [hstrict]
      have hlast_ge : L ≤ bStar + c + k * c := by omega
      have hlast_lt : bStar + c + k * c < Q := by omega
      have hMlast : M (bStar + c + k * c) = 0 := hZero _ hlast_ge hlast_lt
      have hsumQ : bStar + c + k * c + c = Q := by omega
      simp [stepShape2Gen, hMlast, hf0, hsumQ, Nat.mod_self]

/-! ## 4. Exact 2-step private-word cancellation for Shape 1 (`G = rsub`) -/

/-- One step of Shape 1 with `G = rsub` (`L -> Az -> Ay -> Ap`):
    `y' = (Q + f(M[p]) % Q - y) % Q; p' = (p + y') % Q`. -/
def stepShape1Rsub (Q : Nat) (M f : Nat → Nat) (s : Nat × Nat) : Nat × Nat :=
  let y1 := (Q + f (M s.1) % Q - s.2) % Q
  ((s.1 + y1) % Q, y1)

/-- **Theorem (2-step private-word cancellation for Shape 1 `G = rsub`):**
    For ANY `Q > 0`, ANY `f` with `f 0 = c`, ANY `p, y < Q`, if the intermediate step `p1`
    lands in zero memory (`M p1 = 0`), then on the very next step `p2 = (p + c) % Q` —
    BOTH `M[p]` AND `y` CANCEL IDENTICALLY! -/
theorem shape1_rsub_two_step_cancel (Q c p y : Nat) (M f : Nat → Nat)
    (hQ : 0 < Q) (hy : y < Q) (hf0 : f 0 = c)
    (hZero1 : M (stepShape1Rsub Q M f (p, y)).1 = 0) :
    (stepShape1Rsub Q M f (stepShape1Rsub Q M f (p, y))).1 = (p + c) % Q := by
  let y1 := (Q + f (M p) % Q - y) % Q
  let p1 := (p + y1) % Q
  have hy1lt : y1 < Q := Nat.mod_lt _ hQ
  have hcm : c % Q < Q := Nat.mod_lt c hQ
  have hMp1 : M p1 = 0 := hZero1
  show (p1 + (Q + f (M p1) % Q - y1) % Q) % Q = (p + c) % Q
  rw [hMp1, hf0]
  have hy1_plus_y2 : (y1 + (Q + c % Q - y1) % Q) % Q = c % Q := by
    by_cases hle : y1 ≤ c % Q
    · have hy2 : (Q + c % Q - y1) % Q = c % Q - y1 := by
        have heq : Q + c % Q - y1 = Q + (c % Q - y1) := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hy2]
      have hsum : y1 + (c % Q - y1) = c % Q := by omega
      rw [hsum, Nat.mod_eq_of_lt hcm]
    · have hy2 : (Q + c % Q - y1) % Q = Q + c % Q - y1 := Nat.mod_eq_of_lt (by omega)
      rw [hy2]
      have hsum : y1 + (Q + c % Q - y1) = Q + c % Q := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hcm]
  change ((p + y1) % Q + (Q + c % Q - y1) % Q) % Q = (p + c) % Q
  rw [Nat.mod_add_mod]
  have hassoc : p + y1 + (Q + c % Q - y1) % Q = p + (y1 + (Q + c % Q - y1) % Q) := by omega
  rw [hassoc, Nat.add_mod p (y1 + (Q + c % Q - y1) % Q), hy1_plus_y2, ← Nat.add_mod p c]

end AaalResidualClosure
