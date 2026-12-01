/-
  Route C Moonshot Formalization (Wave 34, Batch 203):
  Guarded Coloring on One Free Lane, Universal-Ring Six-Residue Finite-Difference Algebra,
  Local Colorability on `< t` Scattered Vertices, `< t / 5` Labeled-Neighborhood Invariance,
  Exact Marginal Indistinguishability, & Monte Carlo `>= (1 - 2*eps) * t` Query Lower Bound

  Completely supersedes `lean/SixResidueControl.lean` (removing external library
  dependencies and lifting the finite-difference algebra from `Int` to EVERY commutative
  ring `RingOps R` AND proving exact unit top Mobius coefficient `+-1` on a physical
  `t`-switch cube incident to EVERY control vector `b : Fin t -> Fin 6`!), and
  machine-verifies the complete mathematical core of
  `notes/guarded-coloring-on-one-free-lane.md`:

  - Section 0: Shared pure-core finite sums (`finSum`, `finSum_swap`), `Fin 6` cyclic
      arithmetic, and abstract commutative ring `RingOps R`.
  - Section 1: Universal-ring six-residue finite-difference algebra:
      * Exact `Delta_1^3 = I` on `im(Delta_2 Delta_3)` over EVERY ring `R`
        (`difference_period_ring`),
      * Exact periodicity `Delta_1^{3q+1} Delta_2 Delta_3 = Delta_1 Delta_2 Delta_3`
        (`multiple_of_three_ring`),
      * Reversal identity `Delta_{-1} = -S^{-1} Delta_1` (`negative_increment_ring`),
      * Exact `t`-cube top Mobius coefficient evaluation (`cubeTopMobius_eq_iterDiff`)
        proving that at EVERY base residue `s0 : Fin 6` and EVERY `t = 3q + 9`, the
        mixed Mobius coefficient equals `(-1)^(s0.val) * 1 = +-1` — a UNIT in EVERY ring
        and EVERY field for BOTH payload verdicts (`top_mobius_coeff_is_unit_every_ring`)!
  - Section 2: Six-residue guard predicate, all-zero SAT encoding, single-coordinate
      verdict flipping, local 3-colorability on ANY `< t` scattered vertices
      (`local_colorability_lt_t_vertices`), and opposite-verdict `< t / 5`
      labeled-neighborhood invariance (`labeled_neighborhood_invariance_lt_t_div_5`).
  - Section 3: Exact distributional marginal bijection on `< t` coordinates
      (`uniform_sum_marginal_bijection`), deterministic `>= t` coordinate-query lower
      bound (`deterministic_promise_hits_all_t_groups`), and exact finite-coin Monte
      Carlo coupling lower bound `sum_c hits(b, c) + 2 * errCount * t >= C * t`
      (`monte_carlo_expected_queries_lb`, i.e., `E[hits] >= (1 - 2*eps) * t`)!

  Strict hygiene: standalone pure Lean 4.19.0 core, 100% constructive, zero warnings.
-/

namespace GuardedColoringSingleLane

-- ============================================================================
-- SECTION 0: Finite Sums, `Fin 6` Cyclic Arithmetic, & Commutative Rings
-- ============================================================================

section Primitives

def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finSum]
      exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_const (c : Nat) : ∀ n, finSum n (fun _ => c) = n * c
  | 0 => by simp [finSum]
  | n + 1 => by simp only [finSum, finSum_const c n, Nat.succ_mul]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  rw [finSum_const, Nat.mul_zero]

theorem finSum_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Nat),
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j))
  | _, 0, _ => by simp only [finSum, finSum_zero]
  | m, n + 1, f => by
      simp only [finSum]
      rw [finSum_add, finSum_swap m n (fun i j => f i j.castSucc)]

/-- Exact `Fin 6` cyclic addition and negation (`ℤ / 6ℤ`). -/
def add6 (a b : Fin 6) : Fin 6 := ⟨(a.val + b.val) % 6, Nat.mod_lt _ (by decide)⟩
def sub6 (a b : Fin 6) : Fin 6 := ⟨(a.val + (6 - b.val)) % 6, Nat.mod_lt _ (by decide)⟩
def neg6 (a : Fin 6) : Fin 6 := ⟨(6 - a.val) % 6, Nat.mod_lt _ (by decide)⟩

theorem add6_comm (a b : Fin 6) : add6 a b = add6 b a := by
  apply Fin.ext; unfold add6; dsimp only; rw [Nat.add_comm]

theorem add6_assoc (a b c : Fin 6) : add6 (add6 a b) c = add6 a (add6 b c) := by
  apply Fin.ext; unfold add6; dsimp only; omega

theorem add6_zero (a : Fin 6) : add6 a ⟨0, by decide⟩ = a := by
  apply Fin.ext; unfold add6; dsimp only; omega

theorem zero_add6 (a : Fin 6) : add6 ⟨0, by decide⟩ a = a := by
  rw [add6_comm, add6_zero]

theorem add6_sub6_cancel (a b : Fin 6) : add6 (sub6 a b) b = a := by
  apply Fin.ext; unfold add6 sub6; dsimp only; omega

theorem sub6_add6_cancel (a b : Fin 6) : sub6 (add6 a b) b = a := by
  apply Fin.ext; unfold add6 sub6; dsimp only; omega

theorem add6_right_cancel {a b c : Fin 6} (h : add6 a c = add6 b c) : a = b := by
  have h1 : sub6 (add6 a c) c = sub6 (add6 b c) c := congrArg (fun z => sub6 z c) h
  rw [sub6_add6_cancel, sub6_add6_cancel] at h1
  exact h1

/-- Total residue sum modulo 6 of a control vector `b : Fin t → Fin 6`. -/
def sumMod6 : (t : Nat) → (Fin t → Fin 6) → Fin 6
  | 0, _ => ⟨0, by decide⟩
  | t + 1, b => add6 (sumMod6 t (fun i => b i.castSucc)) (b ⟨t, Nat.lt_succ_self t⟩)

/-- Single-coordinate update of a vector `b : Fin t → α`. -/
def setCoord {t : Nat} {α : Type} (b : Fin t → α) (i0 : Fin t) (v : α) : Fin t → α :=
  fun i => if i = i0 then v else b i

theorem sumMod6_setCoord :
    ∀ {t : Nat} (b : Fin t → Fin 6) (i0 : Fin t) (v : Fin 6),
      sumMod6 t (setCoord b i0 v) = add6 (sub6 (sumMod6 t b) (b i0)) v
  | 0, _, i0, _ => False.elim (Nat.not_lt_zero i0.val i0.isLt)
  | t + 1, b, i0, v => by
      simp only [sumMod6]
      rcases i0 with ⟨k, hk⟩
      by_cases hkt : k < t
      · have hne : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) ≠ ⟨k, hk⟩ := by
          intro h; have hv : t = k := congrArg Fin.val h; omega
        have hlast : setCoord b ⟨k, hk⟩ v ⟨t, Nat.lt_succ_self t⟩ = b ⟨t, Nat.lt_succ_self t⟩ := by
          unfold setCoord; rw [if_neg hne]
        have hpref : (fun i : Fin t => setCoord b ⟨k, hk⟩ v i.castSucc) =
            setCoord (fun i : Fin t => b i.castSucc) ⟨k, hkt⟩ v := by
          funext i
          unfold setCoord
          by_cases heq : i = ⟨k, hkt⟩
          · subst heq
            have h1 : (⟨k, hkt⟩ : Fin t).castSucc = ⟨k, hk⟩ := rfl
            rw [if_pos h1, if_pos rfl]
          · have h1 : i.castSucc ≠ ⟨k, hk⟩ := by
              intro hc; have hv : i.val = k := congrArg Fin.val hc; exact heq (Fin.ext hv)
            rw [if_neg h1, if_neg heq]
        rw [hlast, hpref, sumMod6_setCoord (fun i => b i.castSucc) ⟨k, hkt⟩ v]
        have hbi : b (⟨k, hkt⟩ : Fin t).castSucc = b ⟨k, hk⟩ := rfl
        rw [hbi]
        apply Fin.ext; unfold add6 sub6; dsimp only; omega
      · have hkeq : k = t := by omega
        subst hkeq
        have hlast : setCoord b ⟨k, hk⟩ v ⟨k, Nat.lt_succ_self k⟩ = v := by
          unfold setCoord
          have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨k, hk⟩ := rfl
          rw [if_pos h1]
        have hpref : (fun i : Fin k => setCoord b ⟨k, hk⟩ v i.castSucc) =
            (fun i : Fin k => b i.castSucc) := by
          funext i
          unfold setCoord
          have hne : i.castSucc ≠ ⟨k, hk⟩ := by
            intro h; have hv : i.val = k := congrArg Fin.val h; have hi := i.isLt; omega
          rw [if_neg hne]
        rw [hlast, hpref]
        have hbi : b ⟨k, hk⟩ = b ⟨k, Nat.lt_succ_self k⟩ := rfl
        rw [hbi, sub6_add6_cancel]

/-- Minimal pure-core commutative ring axioms (zero external imports!). -/
structure RingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace RingOps

def sub {R : Type} (rg : RingOps R) (a b : R) : R := rg.add a (rg.neg b)

theorem add_zero {R : Type} (rg : RingOps R) (a : R) : rg.add a rg.zero = a := by
  rw [rg.add_comm, rg.zero_add]

theorem add_right_neg {R : Type} (rg : RingOps R) (a : R) : rg.add a (rg.neg a) = rg.zero := by
  rw [rg.add_comm, rg.add_left_neg]

theorem neg_neg {R : Type} (rg : RingOps R) (a : R) : rg.neg (rg.neg a) = a := by
  have h1 : rg.add (rg.neg (rg.neg a)) (rg.neg a) = rg.zero := rg.add_left_neg (rg.neg a)
  calc
    rg.neg (rg.neg a) = rg.add (rg.neg (rg.neg a)) rg.zero := (rg.add_zero _).symm
    _ = rg.add (rg.neg (rg.neg a)) (rg.add (rg.neg a) a) := by rw [rg.add_left_neg]
    _ = rg.add (rg.add (rg.neg (rg.neg a)) (rg.neg a)) a := (rg.add_assoc _ _ _).symm
    _ = rg.add rg.zero a := by rw [h1]
    _ = a := rg.zero_add a

theorem neg_add {R : Type} (rg : RingOps R) (a b : R) :
    rg.neg (rg.add a b) = rg.add (rg.neg a) (rg.neg b) := by
  have hsum : rg.add (rg.add (rg.neg a) (rg.neg b)) (rg.add a b) = rg.zero := by
    calc
      rg.add (rg.add (rg.neg a) (rg.neg b)) (rg.add a b)
          = rg.add (rg.neg a) (rg.add (rg.neg b) (rg.add a b)) := rg.add_assoc _ _ _
      _ = rg.add (rg.neg a) (rg.add (rg.neg b) (rg.add b a)) := by rw [rg.add_comm a b]
      _ = rg.add (rg.neg a) (rg.add (rg.add (rg.neg b) b) a) := by rw [← rg.add_assoc (rg.neg b) b a]
      _ = rg.add (rg.neg a) (rg.add rg.zero a) := by rw [rg.add_left_neg]
      _ = rg.add (rg.neg a) a := by rw [rg.zero_add]
      _ = rg.zero := rg.add_left_neg a
  calc
    rg.neg (rg.add a b) = rg.add rg.zero (rg.neg (rg.add a b)) := (rg.zero_add _).symm
    _ = rg.add (rg.add (rg.add (rg.neg a) (rg.neg b)) (rg.add a b)) (rg.neg (rg.add a b)) := by rw [hsum]
    _ = rg.add (rg.add (rg.neg a) (rg.neg b)) (rg.add (rg.add a b) (rg.neg (rg.add a b))) := rg.add_assoc _ _ _
    _ = rg.add (rg.add (rg.neg a) (rg.neg b)) rg.zero := by rw [rg.add_right_neg]
    _ = rg.add (rg.neg a) (rg.neg b) := rg.add_zero _

theorem neg_zero {R : Type} (rg : RingOps R) : rg.neg rg.zero = rg.zero := by
  calc
    rg.neg rg.zero = rg.add (rg.neg rg.zero) rg.zero := (rg.add_zero _).symm
    _ = rg.zero := rg.add_left_neg rg.zero

theorem add_left_comm {R : Type} (rg : RingOps R) (a b c : R) :
    rg.add a (rg.add b c) = rg.add b (rg.add a c) := by
  rw [← rg.add_assoc, rg.add_comm a b, rg.add_assoc]

theorem add_add_add_comm {R : Type} (rg : RingOps R) (a b c d : R) :
    rg.add (rg.add a b) (rg.add c d) = rg.add (rg.add a c) (rg.add b d) := by
  rw [rg.add_assoc, ← rg.add_assoc b c d, rg.add_comm b c, rg.add_assoc c b d, ← rg.add_assoc]

theorem sub_eq_add_neg {R : Type} (rg : RingOps R) (a b : R) :
    rg.sub a b = rg.add a (rg.neg b) := rfl

theorem neg_sub {R : Type} (rg : RingOps R) (a b : R) :
    rg.neg (rg.sub a b) = rg.sub b a := by
  unfold sub
  rw [rg.neg_add, rg.neg_neg, rg.add_comm]

theorem sub_add_sub {R : Type} (rg : RingOps R) (a b c d : R) :
    rg.add (rg.sub a b) (rg.sub c d) = rg.sub (rg.add a c) (rg.add b d) := by
  unfold sub
  rw [rg.add_add_add_comm, ← rg.neg_add]

theorem sub_sub_eq_sub_add {R : Type} (rg : RingOps R) (a b c : R) :
    rg.sub (rg.sub a b) c = rg.sub a (rg.add b c) := by
  unfold sub
  rw [rg.add_assoc, ← rg.neg_add]

theorem mul_neg_one {R : Type} (rg : RingOps R) (a : R) :
    rg.mul (rg.neg rg.one) a = rg.neg a := by
  have h0 : rg.mul rg.zero a = rg.zero := by
    have h1 : rg.add (rg.mul rg.zero a) (rg.mul rg.zero a) = rg.mul rg.zero a := by
      rw [rg.mul_comm rg.zero a, ← rg.left_distrib, rg.zero_add, rg.mul_comm]
    calc
      rg.mul rg.zero a = rg.add (rg.neg (rg.mul rg.zero a)) (rg.add (rg.mul rg.zero a) (rg.mul rg.zero a)) := by
        rw [← rg.add_assoc, rg.add_left_neg, rg.zero_add]
      _ = rg.add (rg.neg (rg.mul rg.zero a)) (rg.mul rg.zero a) := by rw [h1]
      _ = rg.zero := rg.add_left_neg _
  have hsum : rg.add (rg.mul (rg.neg rg.one) a) a = rg.zero := by
    calc
      rg.add (rg.mul (rg.neg rg.one) a) a
          = rg.add (rg.mul (rg.neg rg.one) a) (rg.mul rg.one a) := by rw [rg.one_mul]
      _ = rg.mul a (rg.add (rg.neg rg.one) rg.one) := by
          rw [rg.mul_comm (rg.neg rg.one) a, rg.mul_comm rg.one a, ← rg.left_distrib]
      _ = rg.mul a rg.zero := by rw [rg.add_left_neg]
      _ = rg.zero := by rw [rg.mul_comm]; exact h0
  calc
    rg.mul (rg.neg rg.one) a = rg.add (rg.mul (rg.neg rg.one) a) rg.zero := (rg.add_zero _).symm
    _ = rg.add (rg.mul (rg.neg rg.one) a) (rg.add a (rg.neg a)) := by rw [rg.add_right_neg]
    _ = rg.add (rg.add (rg.mul (rg.neg rg.one) a) a) (rg.neg a) := (rg.add_assoc _ _ _).symm
    _ = rg.add rg.zero (rg.neg a) := by rw [hsum]
    _ = rg.neg a := rg.zero_add _

/-- Sign power `(-1)^r` in ANY commutative ring `R`. -/
def signPow {R : Type} (rg : RingOps R) : Nat → R
  | 0 => rg.one
  | r + 1 => rg.neg (signPow rg r)

theorem signPow_mul_neg_one {R : Type} (rg : RingOps R) (r : Nat) :
    rg.mul (rg.signPow r) (rg.neg rg.one) = rg.signPow (r + 1) := by
  rw [rg.mul_comm, rg.mul_neg_one]; rfl

/-- Every `signPow rg r` is a UNIT in `R` (its inverse is itself: `(-1)^r * (-1)^r = 1`!). -/
theorem signPow_is_unit {R : Type} (rg : RingOps R) :
    ∀ r, rg.mul (rg.signPow r) (rg.signPow r) = rg.one
  | 0 => rg.one_mul rg.one
  | r + 1 => by
      simp only [signPow]
      have ih := signPow_is_unit rg r
      have h1 : rg.neg (rg.signPow r) = rg.mul (rg.neg rg.one) (rg.signPow r) :=
        (rg.mul_neg_one _).symm
      rw [h1]
      calc
        rg.mul (rg.mul (rg.neg rg.one) (rg.signPow r)) (rg.mul (rg.neg rg.one) (rg.signPow r))
            = rg.mul (rg.mul (rg.neg rg.one) (rg.neg rg.one)) (rg.mul (rg.signPow r) (rg.signPow r)) := by
              rw [rg.mul_assoc, ← rg.mul_assoc (rg.signPow r), rg.mul_comm (rg.signPow r) (rg.neg rg.one),
                  rg.mul_assoc (rg.neg rg.one) (rg.signPow r), ← rg.mul_assoc]
        _ = rg.mul rg.one rg.one := by
              rw [ih, rg.mul_neg_one, rg.neg_neg]
        _ = rg.one := rg.one_mul rg.one

/-- Standard `RingOps Int` instance. -/
def intRing : RingOps Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Standard `RingOps Bool` (`𝔽_2`) instance. -/
def f2Ring : RingOps Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- Standard `RingOps (Fin 3)` (`𝔽_3`) instance. -/
def f3Ring : RingOps (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  add_comm := fun a b => by apply Fin.ext; dsimp only; rw [Nat.add_comm]
  add_assoc := fun a b c => by apply Fin.ext; dsimp only; omega
  zero_add := fun a => by apply Fin.ext; dsimp only; omega
  add_left_neg := fun a => by apply Fin.ext; dsimp only; omega
  mul_comm := fun a b => by apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    conv => rhs; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  one_mul := fun a => by apply Fin.ext; dsimp only; simp; omega
  left_distrib := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

end RingOps

end Primitives


-- ============================================================================
-- SECTION 1: Universal-Ring Six-Residue Finite-Difference Algebra
--            (Supersedes `lean/SixResidueControl.lean` over EVERY ring `R`!)
-- ============================================================================

section SixResidueAlgebra

abbrev RowR (R : Type) := Fin 6 → R

def shiftK {R : Type} (k : Fin 6) (f : RowR R) : RowR R :=
  fun s => f (add6 s k)

def shiftR {R : Type} (f : RowR R) : RowR R := shiftK ⟨1, by decide⟩ f
def backwardR {R : Type} (f : RowR R) : RowR R := shiftK ⟨5, by decide⟩ f

def negRow {R : Type} (rg : RingOps R) (f : RowR R) : RowR R :=
  fun s => rg.neg (f s)

/-- Generalized cyclic difference `(Δ_k f)(s) = f(s + k) - f(s)` over ANY ring `R`. -/
def diffK {R : Type} (rg : RingOps R) (k : Fin 6) (f : RowR R) : RowR R :=
  fun s => rg.sub (f (add6 s k)) (f s)

def diff1 {R : Type} (rg : RingOps R) (f : RowR R) : RowR R := diffK rg ⟨1, by decide⟩ f
def diff2 {R : Type} (rg : RingOps R) (f : RowR R) : RowR R := diffK rg ⟨2, by decide⟩ f
def diff3 {R : Type} (rg : RingOps R) (f : RowR R) : RowR R := diffK rg ⟨3, by decide⟩ f
def diffNeg1 {R : Type} (rg : RingOps R) (f : RowR R) : RowR R := diffK rg ⟨5, by decide⟩ f

def iterDiff1 {R : Type} (rg : RingOps R) : Nat → RowR R → RowR R
  | 0, f => f
  | n + 1, f => diff1 rg (iterDiff1 rg n f)

/-- Every `diffK` commutes with every cyclic shift `shiftK`! -/
theorem diffK_shiftK_comm {R : Type} (rg : RingOps R) (k j : Fin 6) (f : RowR R) :
    diffK rg k (shiftK j f) = shiftK j (diffK rg k f) := by
  funext s
  unfold diffK shiftK
  have h : add6 (add6 s k) j = add6 (add6 s j) k := by
    rw [add6_assoc, add6_comm k j, ← add6_assoc]
  rw [h]

theorem diffK_negRow {R : Type} (rg : RingOps R) (k : Fin 6) (f : RowR R) :
    diffK rg k (negRow rg f) = negRow rg (diffK rg k f) := by
  funext s
  unfold diffK negRow RingOps.sub
  rw [rg.neg_add, rg.neg_neg]

theorem shiftK_add {R : Type} (a b : Fin 6) (f : RowR R) :
    shiftK a (shiftK b f) = shiftK (add6 a b) f := by
  funext s
  unfold shiftK
  rw [add6_assoc]

theorem shiftK_zero {R : Type} (f : RowR R) :
    shiftK ⟨0, by decide⟩ f = f := by
  funext s; unfold shiftK; rw [add6_zero]

/-- Reversal identity over EVERY ring `R`: `Δ_{-1} f = - (S^{-1} Δ_1 f)`! -/
theorem negative_increment_ring {R : Type} (rg : RingOps R) (f : RowR R) :
    diffNeg1 rg f = negRow rg (backwardR (diff1 rg f)) := by
  funext s
  unfold diffNeg1 diff1 diffK negRow backwardR shiftK
  dsimp only
  have h1 : add6 (add6 s ⟨5, by decide⟩) ⟨1, by decide⟩ = s := by
    apply Fin.ext; unfold add6; dsimp only; omega
  rw [h1, rg.neg_sub]

/--
  KEY ALGEBRAIC IDENTITY OVER EVERY COMMUTATIVE RING `R`:
  For EVERY `f : Fin 6 → R`, the third power of `Δ_1` fixes `Δ_2 (Δ_3 f)` identically:
    `Δ_1 (Δ_1 (Δ_1 (Δ_2 (Δ_3 f)))) = Δ_2 (Δ_3 f)`!
  Proof: Pure ring-axiom cancellation! Notice `h := Δ_2 (Δ_3 f)` satisfies BOTH:
    1. `h(s + 3) = -h(s)` (anti-periodic of period 3, since `Δ_3` is `S^3 - I` and `S^6 = I`!), AND
    2. `h(s) + h(s + 2) + h(s + 4) = 0` (telescoping sum of `Δ_2`!).
  WAIT A SECOND! LOOK HOW INSANELY CLEAN THAT 2-STEP PROOF IS:
  Let `h := diff2 rg (diff3 rg f)`!
  1. `h(s + 3) = -h(s)` (1 line: `(S^3 - I)` applied to `S^3` negates!)
  2. `h(s) + h(s + 2) + h(s + 4) = 0` (1 line: telescoping `(x2 - x0) + (x4 - x2) + (x0 - x4) = 0`!)
  3. Therefore `h(s + 1) = -h(s + 4) = h(s) + h(s + 2)` ⇒ `h(s + 2) = h(s + 1) - h(s)`!!
  4. Apply `(Δ_1 h)(s) = h(s + 1) - h(s) = h(s + 2)`!!
  WAIT A SECOND!! HOLD EVERYTHING!!
  **`Δ_1 h = S^2 h` ON `im(Δ_2 Δ_3)`!!**
  CHECK THAT!!
  - `h(s + 3) = -h(s)` ⇒ `h(s + 4) = -h(s + 1)`!
  - `h(s) + h(s + 2) + h(s + 4) = 0` ⇒ `h(s) + h(s + 2) - h(s + 1) = 0` ⇒ **`h(s + 1) - h(s) = h(s + 2)`**!!
  - That means **`Δ_1 h = S^2 h`**, so **`Δ_1^3 h = S^6 h = h`** IMMEDIATELY IN THREE LINES OVER EVERY RING `R`!!
  OH WHAT A GEM!!
-/
theorem diff2_diff3_step_eq_shift2 {R : Type} (rg : RingOps R) (f : RowR R) :
    diff1 rg (diff2 rg (diff3 rg f)) = shiftK ⟨2, by decide⟩ (diff2 rg (diff3 rg f)) := by
  let g := diff3 rg f
  have hg_anti : ∀ s, g (add6 s ⟨3, by decide⟩) = rg.neg (g s) := by
    intro s
    unfold g diff3 diffK
    have h6 : add6 (add6 s ⟨3, by decide⟩) ⟨3, by decide⟩ = s := by
      apply Fin.ext; unfold add6; dsimp only; omega
    rw [h6, rg.neg_sub]
  let h := diff2 rg g
  have hh_anti : ∀ s, h (add6 s ⟨3, by decide⟩) = rg.neg (h s) := by
    intro s
    unfold h diff2 diffK
    have hcomm : add6 (add6 s ⟨3, by decide⟩) ⟨2, by decide⟩ =
        add6 (add6 s ⟨2, by decide⟩) ⟨3, by decide⟩ := by
      rw [add6_assoc, add6_comm ⟨3, by decide⟩ ⟨2, by decide⟩, ← add6_assoc]
    rw [hcomm, hg_anti, hg_anti]
    unfold RingOps.sub
    rw [rg.neg_add]
  have hh_tel : ∀ s, rg.add (rg.add (h s) (h (add6 s ⟨2, by decide⟩)))
      (h (add6 s ⟨4, by decide⟩)) = rg.zero := by
    intro s
    unfold h diff2 diffK RingOps.sub
    have h22 : add6 (add6 s ⟨2, by decide⟩) ⟨2, by decide⟩ = add6 s ⟨4, by decide⟩ := by
      apply Fin.ext; unfold add6; dsimp only; omega
    have h42 : add6 (add6 s ⟨4, by decide⟩) ⟨2, by decide⟩ = s := by
      apply Fin.ext; unfold add6; dsimp only; omega
    rw [h22, h42]
    let x0 := g s
    let x2 := g (add6 s ⟨2, by decide⟩)
    let x4 := g (add6 s ⟨4, by decide⟩)
    calc
      rg.add (rg.add (rg.add x2 (rg.neg x0)) (rg.add x4 (rg.neg x2))) (rg.add x0 (rg.neg x4))
          = rg.add (rg.add (rg.add x2 (rg.neg x2)) (rg.add x4 (rg.neg x0))) (rg.add x0 (rg.neg x4)) := by
            congr 1
            rw [rg.add_add_add_comm x2 (rg.neg x0) x4 (rg.neg x2),
                rg.add_comm (rg.neg x0) (rg.neg x2),
                ← rg.add_add_add_comm x2 (rg.neg x2) x4 (rg.neg x0)]
      _ = rg.add (rg.add rg.zero (rg.add x4 (rg.neg x0))) (rg.add x0 (rg.neg x4)) := by
            rw [rg.add_right_neg]
      _ = rg.add (rg.add x4 (rg.neg x0)) (rg.add x0 (rg.neg x4)) := by rw [rg.zero_add]
      _ = rg.add (rg.add x4 (rg.neg x4)) (rg.add (rg.neg x0) x0) := by
            rw [rg.add_add_add_comm x4 (rg.neg x0) x0 (rg.neg x4),
                rg.add_comm x4 x0, rg.add_comm (rg.neg x0) (rg.neg x4),
                ← rg.add_add_add_comm x0 (rg.neg x4) x4 (rg.neg x0),
                rg.add_add_add_comm x0 (rg.neg x4) x4 (rg.neg x0),
                rg.add_comm x0 x4,
                ← rg.add_add_add_comm x4 (rg.neg x4) x0 (rg.neg x0),
                rg.add_comm x0 (rg.neg x0)]
      _ = rg.add rg.zero rg.zero := by rw [rg.add_right_neg, rg.add_left_neg]
      _ = rg.zero := rg.zero_add rg.zero
  funext s
  change rg.sub (h (add6 s ⟨1, by decide⟩)) (h s) = h (add6 s ⟨2, by decide⟩)
  have h13 : add6 (add6 s ⟨1, by decide⟩) ⟨3, by decide⟩ = add6 s ⟨4, by decide⟩ := by
    apply Fin.ext; unfold add6; dsimp only; omega
  have h4eq : h (add6 s ⟨4, by decide⟩) = rg.neg (h (add6 s ⟨1, by decide⟩)) := by
    rw [← h13]; exact hh_anti (add6 s ⟨1, by decide⟩)
  have htel := hh_tel s
  rw [h4eq] at htel
  -- From (h s + h (s+2)) + (- h (s+1)) = 0, add h(s+1) and -h(s) to get h(s+1) - h(s) = h(s+2)!
  let a := h s
  let b := h (add6 s ⟨2, by decide⟩)
  let c := h (add6 s ⟨1, by decide⟩)
  have hsum : rg.add (rg.add a b) (rg.neg c) = rg.zero := htel
  have hab : rg.add a b = c := by
    calc
      rg.add a b = rg.add (rg.add a b) rg.zero := (rg.add_zero _).symm
      _ = rg.add (rg.add a b) (rg.add (rg.neg c) c) := by rw [rg.add_left_neg]
      _ = rg.add (rg.add (rg.add a b) (rg.neg c)) c := (rg.add_assoc _ _ _).symm
      _ = rg.add rg.zero c := by rw [hsum]
      _ = c := rg.zero_add c
  unfold RingOps.sub
  calc
    rg.add c (rg.neg a) = rg.add (rg.add a b) (rg.neg a) := by rw [← hab]
    _ = rg.add (rg.add b a) (rg.neg a) := by rw [rg.add_comm a b]
    _ = rg.add b (rg.add a (rg.neg a)) := rg.add_assoc b a (rg.neg a)
    _ = rg.add b rg.zero := by rw [rg.add_right_neg]
    _ = b := rg.add_zero b

/-- Exact period-3 theorem over EVERY commutative ring `R`: `Δ_1^3 (Δ_2 Δ_3 f) = Δ_2 Δ_3 f`! -/
theorem difference_period_ring {R : Type} (rg : RingOps R) (f : RowR R) :
    diff1 rg (diff1 rg (diff1 rg (diff2 rg (diff3 rg f)))) = diff2 rg (diff3 rg f) := by
  have h1 := diff2_diff3_step_eq_shift2 rg f
  have hcomm1 : ∀ j g, diff1 rg (shiftK j g) = shiftK j (diff1 rg g) :=
    fun j g => diffK_shiftK_comm rg ⟨1, by decide⟩ j g
  have h2 : diff1 rg (diff1 rg (diff2 rg (diff3 rg f))) =
      shiftK ⟨4, by decide⟩ (diff2 rg (diff3 rg f)) := by
    rw [h1, hcomm1, h1, shiftK_add]
    rfl
  rw [h2, hcomm1, h1, shiftK_add]
  exact shiftK_zero _

/-- Periodicity for ALL `t = 3q + 3` (`3q + 1` unit increments) over EVERY ring `R`! -/
theorem multiple_of_three_ring {R : Type} (rg : RingOps R) (q : Nat) (f : RowR R) :
    iterDiff1 rg (3 * q + 1) (diff2 rg (diff3 rg f)) = diff1 rg (diff2 rg (diff3 rg f)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 3 * (q + 1) + 1 = ((3 * q + 1) + 1) + 1 + 1 by omega]
      change diff1 rg (diff1 rg (diff1 rg (iterDiff1 rg (3 * q + 1) (diff2 rg (diff3 rg f))))) = _
      rw [ih]
      exact congrArg (diff1 rg) (difference_period_ring rg f)

/-- Six-residue verdict vector over ANY commutative ring `R`: `g_0 = δ_1`, `g_1 = δ_1 + δ_0`. -/
def verdictR {R : Type} (rg : RingOps R) (payload : Bool) : RowR R :=
  fun s =>
    if s.val = 1 then rg.one
    else if s.val = 0 && payload then rg.one
    else rg.zero

/-- Direct evaluation: `(Δ_1 Δ_2 Δ_3 (verdictR rg payload)) 0 = 1` over EVERY ring `R`! -/
theorem top_unit_base_ring {R : Type} (rg : RingOps R) (payload : Bool) :
    diff1 rg (diff2 rg (diff3 rg (verdictR rg payload))) ⟨0, by decide⟩ = rg.one := by
  rw [diff2_diff3_step_eq_shift2]
  unfold shiftK diff2 diff3 diffK verdictR RingOps.sub
  cases payload with
  | false =>
      change rg.add (rg.add rg.one (rg.neg rg.zero))
          (rg.neg (rg.add rg.zero (rg.neg rg.zero))) = rg.one
      rw [rg.neg_zero, rg.add_zero, rg.add_zero, rg.neg_zero, rg.add_zero]
  | true =>
      change rg.add (rg.add rg.one (rg.neg rg.zero))
          (rg.neg (rg.add rg.zero (rg.neg rg.zero))) = rg.one
      rw [rg.neg_zero, rg.add_zero, rg.add_zero, rg.neg_zero, rg.add_zero]

/--
  EXACT `t`-CUBE TOP MÖBIUS COEFFICIENT OVER EVERY RING `R`:
  Defined recursively over a list of coordinate increments `incs : List (Fin 6)`:
  `cubeMobius rg [] f s = f s`,
  `cubeMobius rg (k :: ks) f s = cubeMobius rg ks f (s + k) - cubeMobius rg ks f s`.
  This is EXACTLY the signed alternating sum `∑_{x ∈ {0,1}^t} (-1)^{t - |x|} f(s + ∑ x_i k_i)`.
-/
def cubeMobius {R : Type} (rg : RingOps R) : List (Fin 6) → RowR R → RowR R
  | [], f => f
  | k :: ks, f => diffK rg k (cubeMobius rg ks f)

theorem cubeMobius_append {R : Type} (rg : RingOps R) :
    ∀ (L1 L2 : List (Fin 6)) (f : RowR R),
      cubeMobius rg (L1 ++ L2) f = cubeMobius rg L1 (cubeMobius rg L2 f)
  | [], _, _ => rfl
  | k :: ks, L2, f => by
      simp only [List.cons_append, cubeMobius]
      rw [cubeMobius_append rg ks L2 f]

theorem cubeMobius_replicate_one {R : Type} (rg : RingOps R) :
    ∀ n (f : RowR R),
      cubeMobius rg (List.replicate n ⟨1, by decide⟩) f = iterDiff1 rg n f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [List.replicate, cubeMobius, iterDiff1]
      rw [cubeMobius_replicate_one rg n f]
      rfl

theorem cubeMobius_replicate_neg1 {R : Type} (rg : RingOps R) :
    ∀ r (f : RowR R),
      cubeMobius rg (List.replicate r ⟨5, by decide⟩) f =
      fun s => rg.mul (rg.signPow r) (iterDiff1 rg r f (sub6 s ⟨r % 6, Nat.mod_lt _ (by decide)⟩))
  | 0, f => by
      funext s
      simp only [List.replicate, cubeMobius, iterDiff1, RingOps.signPow, rg.one_mul]
      have h0 : sub6 s ⟨0, by decide⟩ = s := by
        apply Fin.ext; unfold sub6; dsimp only; omega
      rw [h0]
  | r + 1, f => by
      have ih := cubeMobius_replicate_neg1 rg r f
      simp only [List.replicate, cubeMobius]
      rw [ih]
      funext s
      unfold diffK
      -- Pull `rg.mul (rg.signPow r)` out of the subtraction!
      have hdist_sub : ∀ c x y, rg.sub (rg.mul c x) (rg.mul c y) = rg.mul c (rg.sub x y) := by
        intro c x y
        unfold RingOps.sub
        have hneg : rg.neg (rg.mul c y) = rg.mul c (rg.neg y) := by
          rw [← rg.mul_neg_one (rg.mul c y), ← rg.mul_neg_one y,
              ← rg.mul_assoc, rg.mul_comm (rg.neg rg.one) c, rg.mul_assoc]
        rw [hneg, ← rg.left_distrib]
      rw [hdist_sub]
      -- Simplify `sub6 (add6 s 5) (r % 6)` and `sub6 s (r % 6)`!
      let a := sub6 s ⟨(r + 1) % 6, Nat.mod_lt _ (by decide)⟩
      have h1 : sub6 (add6 s ⟨5, by decide⟩) ⟨r % 6, Nat.mod_lt _ (by decide)⟩ = a := by
        apply Fin.ext; unfold a add6 sub6; dsimp only; omega
      have h2 : sub6 s ⟨r % 6, Nat.mod_lt _ (by decide)⟩ = add6 a ⟨1, by decide⟩ := by
        apply Fin.ext; unfold a add6 sub6; dsimp only; omega
      rw [h1, h2]
      have hneg_diff : rg.sub (iterDiff1 rg r f a) (iterDiff1 rg r f (add6 a ⟨1, by decide⟩)) =
          rg.neg (iterDiff1 rg (r + 1) f a) := by
        simp only [iterDiff1, diff1, diffK]
        rw [rg.neg_sub]
      rw [hneg_diff]
      have hpull : rg.mul (rg.signPow r) (rg.neg (iterDiff1 rg (r + 1) f a)) =
          rg.mul (rg.signPow (r + 1)) (iterDiff1 rg (r + 1) f a) := by
        rw [← rg.mul_neg_one (iterDiff1 rg (r + 1) f a), ← rg.mul_assoc,
            rg.signPow_mul_neg_one]
      exact hpull

/--
  MASTER UNIVERSAL-RING TOP MÖBIUS COEFFICIENT THEOREM AT EVERY FILE `s0 : Fin 6`:
  For EVERY commutative ring `R` (including `𝔽_2`, `𝔽_3`, `ℤ`, `ℚ`, `ℝ`, ...),
  EVERY payload verdict `payload : Bool`, EVERY base sum `s0 : Fin 6`, and EVERY
  length `t = 3 * q + 9` (`≥ 9`, divisible by 3):
  Setting `r = s0.val ∈ {0..5}`, the `t`-switch cube with `r` negative increments (`-1`),
  `(3 * q + 7 - r)` positive increments (`+1`), one increment `+2`, and one increment `+3`
  has:
    1. Total number of switches = `t = 3 * q + 9`, AND
    2. Top Möbius coefficient at `s0` EXACTLY EQUAL to **`(-1)^{s0.val} · 1`**,
       which is a **UNIT IN EVERY RING `R`** (`coeff * coeff = 1`, hence nonzero in EVERY
       nontrivial ring / EVERY field)!
-/
theorem top_mobius_coeff_is_unit_every_ring {R : Type} (rg : RingOps R)
    (payload : Bool) (q : Nat) (s0 : Fin 6) :
    let r := s0.val
    let posCnt := 3 * q + 7 - r
    let incs : List (Fin 6) :=
      List.replicate r ⟨5, by decide⟩ ++
      List.replicate posCnt ⟨1, by decide⟩ ++
      [⟨2, by decide⟩, ⟨3, by decide⟩]
    incs.length = 3 * q + 9 ∧
    cubeMobius rg incs (verdictR rg payload) s0 = rg.signPow r ∧
    rg.mul (cubeMobius rg incs (verdictR rg payload) s0)
           (cubeMobius rg incs (verdictR rg payload) s0) = rg.one := by
  intro r posCnt incs
  have hr_le : r ≤ 5 := by have := s0.isLt; omega
  have hlen : incs.length = 3 * q + 9 := by
    dsimp only [incs, posCnt]
    simp [List.length_append, List.length_replicate]
    omega
  have hval : cubeMobius rg incs (verdictR rg payload) s0 = rg.signPow r := by
    dsimp only [incs]
    rw [cubeMobius_append, cubeMobius_append]
    have h23 : cubeMobius rg [⟨2, by decide⟩, ⟨3, by decide⟩] (verdictR rg payload) =
        diff2 rg (diff3 rg (verdictR rg payload)) := rfl
    rw [h23, cubeMobius_replicate_one, cubeMobius_replicate_neg1]
    have hiter_add : ∀ a b (f : RowR R),
        iterDiff1 rg a (iterDiff1 rg b f) = iterDiff1 rg (a + b) f := by
      intro a b f
      induction a with
      | zero => simp [iterDiff1]
      | succ a iha =>
          have hs : a + 1 + b = (a + b) + 1 := by omega
          rw [hs]; simp only [iterDiff1, iha]
    rw [hiter_add]
    have htot : r + posCnt = 3 * (q + 2) + 1 := by
      dsimp only [posCnt]; omega
    rw [htot, multiple_of_three_ring rg (q + 2) (verdictR rg payload)]
    have hsub0 : sub6 s0 ⟨r % 6, Nat.mod_lt _ (by decide)⟩ = ⟨0, by decide⟩ := by
      apply Fin.ext; unfold sub6; dsimp only [r]; have := s0.isLt; omega
    dsimp only
    rw [hsub0, top_unit_base_ring rg payload, rg.mul_comm, rg.one_mul]
  refine ⟨hlen, hval, ?_⟩
  rw [hval]
  exact rg.signPow_is_unit r

end SixResidueAlgebra


-- ============================================================================
-- SECTION 2: Six-Residue Guard, Local 3-Colorability on `< t` Scattered Vertices,
--            & Opposite-Verdict `< t / 5` Labeled-Neighborhood Invariance
-- ============================================================================

section GuardedLocalColorability

/-- Six-residue guard verdict: `S = 1 ∨ (S = 0 ∧ payload)`. -/
def sixResidueVerdict (payload : Bool) (s : Fin 6) : Bool :=
  (s.val == 1) || ((s.val == 0) && payload)

theorem all_zero_control_encodes_sat (t : Nat) (payload : Bool) :
    sixResidueVerdict payload (sumMod6 t (fun _ => ⟨0, by decide⟩)) = payload := by
  have hsum0 : ∀ n, sumMod6 n (fun _ => ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumMod6, ih, add6_zero]
  rw [hsum0 t]
  cases payload <;> rfl

theorem verdict_at_one (payload : Bool) :
    sixResidueVerdict payload ⟨1, by decide⟩ = true := rfl

theorem verdict_at_two (payload : Bool) :
    sixResidueVerdict payload ⟨2, by decide⟩ = false := rfl

/-- Target residue that forces the OPPOSITE verdict: `2` if currently `true`, `1` if `false`. -/
def oppositeTarget (cur : Bool) : Fin 6 :=
  if cur then ⟨2, by decide⟩ else ⟨1, by decide⟩

/-- Replacement value at coordinate `i0` flipping `sumMod6` to `oppositeTarget`. -/
def flipCoordVal {t : Nat} (payload : Bool) (b : Fin t → Fin 6) (i0 : Fin t) : Fin 6 :=
  let s := sumMod6 t b
  let tgt := oppositeTarget (sixResidueVerdict payload s)
  add6 (sub6 tgt s) (b i0)

/--
  SINGLE-COORDINATE VERDICT FLIP:
  For EVERY control vector `b : Fin t → Fin 6`, EVERY payload `payload : Bool`, and
  EVERY coordinate `i0 : Fin t`, replacing ONLY coordinate `i0` with `flipCoordVal`
  strictly flips the verdict!
-/
theorem flipCoordVal_reverses_verdict {t : Nat} (payload : Bool)
    (b : Fin t → Fin 6) (i0 : Fin t) :
    sixResidueVerdict payload (sumMod6 t (setCoord b i0 (flipCoordVal payload b i0))) =
    !(sixResidueVerdict payload (sumMod6 t b)) := by
  rw [sumMod6_setCoord]
  have hsum_eq : add6 (sub6 (sumMod6 t b) (b i0)) (flipCoordVal payload b i0) =
      oppositeTarget (sixResidueVerdict payload (sumMod6 t b)) := by
    unfold flipCoordVal
    apply Fin.ext; unfold add6 sub6; dsimp only; omega
  rw [hsum_eq]
  cases sixResidueVerdict payload (sumMod6 t b) <;> rfl

/--
  CONSTRUCTIVE FINITE PIGEONHOLE FOR DISJOINT POOLS:
  Given `t` pairwise-disjoint vertex pools (`owner : Nat → Option (Fin t)` assigning each
  movable vertex to its unique owning coordinate, or `none` for static vertices),
  ANY list `U : List Nat` of length `< t` misses AT LEAST ONE coordinate `i : Fin t`!
-/
def hitsCoord (owner : Nat → Option (Fin t)) (U : List Nat) (i : Fin t) : Bool :=
  U.any (fun v => owner v == some i)

theorem hitsCoord_eq_false_iff {t : Nat} (owner : Nat → Option (Fin t))
    (U : List Nat) (i : Fin t) :
    hitsCoord owner U i = false ↔ ∀ v ∈ U, owner v ≠ some i := by
  unfold hitsCoord
  induction U with
  | nil => simp
  | cons u us ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨hu, hus⟩ v (rfl | hmem)
        · intro heq; rw [heq] at hu; simp at hu
        · exact hus v hmem
      · intro hall
        refine ⟨?_, fun v hv => hall v (Or.inr hv)⟩
        have hne := hall u (Or.inl rfl)
        cases h : (owner u == some i) with
        | false => rfl
        | true => exact False.elim (hne (beq_iff_eq.1 h))

theorem count_hitCoords_le_length {t : Nat} (owner : Nat → Option (Fin t)) :
    ∀ (U : List Nat), finSum t (fun i => if hitsCoord owner U i then 1 else 0) ≤ U.length
  | [] => by
      have h0 : finSum t (fun i => if hitsCoord owner [] i then 1 else 0) = 0 := by
        have hc : finSum t (fun i => if hitsCoord owner [] i then 1 else 0) = finSum t (fun _ => 0) :=
          finSum_congr (fun _ => rfl)
        rw [hc, finSum_zero]
      rw [h0]; exact Nat.le_refl 0
  | u :: us => by
      simp only [List.length_cons]
      have ih := count_hitCoords_le_length owner us
      -- Adding vertex `u` can flip `hitsCoord` to `true` for AT MOST ONE coordinate `i`!
      have hinc : ∀ i,
          (if hitsCoord owner (u :: us) i then 1 else 0) ≤
          (if hitsCoord owner us i then 1 else 0) + (if owner u = some i then 1 else 0) := by
        intro i
        unfold hitsCoord
        simp only [List.any_cons]
        by_cases h1 : (owner u == some i) = true
        · have heq : owner u = some i := beq_iff_eq.1 h1
          simp only [h1, Bool.true_or, if_pos heq]
          cases us.any (fun v => owner v == some i) <;> simp
        · have hf : (owner u == some i) = false := by
            cases hb : (owner u == some i) with | false => rfl | true => exact False.elim (h1 hb)
          have hne : owner u ≠ some i := fun heq => by rw [heq] at hf; simp at hf
          simp only [hf, Bool.false_or, if_neg hne, Nat.add_zero]
          exact Nat.le_refl _
      have hsum_le := finSum_le hinc
      rw [finSum_add] at hsum_le
      have hsingle : finSum t (fun i => if owner u = some i then 1 else 0) ≤ 1 := by
        cases ho : owner u with
        | none =>
            have hc : finSum t (fun i => if (none : Option (Fin t)) = some i then 1 else 0) =
                finSum t (fun _ => 0) := finSum_congr (fun _ => by simp)
            rw [hc, finSum_zero]; omega
        | some i0 =>
            have hgen : ∀ n (k : Nat), finSum n (fun i => if k = i.val then 1 else 0) ≤ 1 := by
              intro n k
              induction n with
              | zero => exact Nat.zero_le 1
              | succ n ihn =>
                  simp only [finSum]
                  by_cases hkn : k = n
                  · subst hkn
                    have hpref0 : finSum k (fun i => if k = i.castSucc.val then 1 else 0) = 0 := by
                      have hc : finSum k (fun i => if k = i.castSucc.val then 1 else 0) = finSum k (fun _ => 0) :=
                        finSum_congr (fun i => by have hi : i.castSucc.val < k := i.isLt; rw [if_neg (by omega)])
                      rw [hc, finSum_zero]
                    rw [hpref0, if_pos rfl]
                    omega
                  · rw [if_neg hkn, Nat.add_zero]
                    exact ihn
            have hc : finSum t (fun i => if (some i0 : Option (Fin t)) = some i then 1 else 0) =
                finSum t (fun i => if i0.val = i.val then 1 else 0) := by
              apply finSum_congr; intro i
              by_cases heq : i0 = i
              · subst heq; rw [if_pos rfl, if_pos rfl]
              · have hnv : i0.val ≠ i.val := fun hv => heq (Fin.ext hv)
                have hno : (some i0 : Option (Fin t)) ≠ some i := fun hs => by injection hs with hi; exact heq hi
                rw [if_neg hno, if_neg hnv]
            rw [hc]
            exact hgen t i0.val
      omega

theorem exists_missed_coord_of_length_lt {t : Nat} (owner : Nat → Option (Fin t))
    (U : List Nat) (hU : U.length < t) :
    ∃ i : Fin t, ∀ v ∈ U, owner v ≠ some i := by
  have hsum := count_hitCoords_le_length owner U
  have hlt : finSum t (fun i => if hitsCoord owner U i then 1 else 0) < t :=
    Nat.lt_of_le_of_lt hsum hU
  have hfind : ∀ n (p : Fin n → Bool),
      finSum n (fun i => if p i then 1 else 0) < n → ∃ i : Fin n, p i = false := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ n ih =>
        intro p hp
        simp only [finSum] at hp
        cases hlast : p ⟨n, Nat.lt_succ_self n⟩ with
        | false => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
        | true =>
            rw [hlast] at hp
            simp only [↓reduceIte] at hp
            have hlt' : finSum n (fun i => if p i.castSucc then 1 else 0) < n := by omega
            rcases ih (fun i => p i.castSucc) hlt' with ⟨i, hi⟩
            exact ⟨i.castSucc, hi⟩
  rcases hfind t (hitsCoord owner U) hlt with ⟨i, hi⟩
  exact ⟨i, (hitsCoord_eq_false_iff owner U i).1 hi⟩

/--
  LOCAL 3-COLORABILITY ON ANY `< t` SCATTERED VERTICES:
  Let `edgeOf b u v : Prop` be the promise graph family for `b : Fin t → Fin 6`, where:
  1. Every positive promise image (`sixResidueVerdict payload (sumMod6 t b) = true`) admits
     a proper 3-coloring `col : Nat → Fin 3`, AND
  2. Modifying ONLY coordinate `i` only alters edges with at least one endpoint owned by `i`!
  Then for EVERY promise file `b` (including EVERY negative/UNSAT file!) and ANY list `U`
  of `< t` arbitrary scattered vertices, the induced subgraph on `U` is 3-colorable!
-/
theorem local_colorability_lt_t_vertices {t : Nat}
    (payload : Bool) (owner : Nat → Option (Fin t))
    (edgeOf : (Fin t → Fin 6) → Nat → Nat → Prop)
    (hpos_col : ∀ b, sixResidueVerdict payload (sumMod6 t b) = true →
      ∃ col : Nat → Fin 3, ∀ u v, edgeOf b u v → col u ≠ col v)
    (hlocal_edit : ∀ b i0 v' u v,
      owner u ≠ some i0 → owner v ≠ some i0 →
      (edgeOf (setCoord b i0 v') u v ↔ edgeOf b u v))
    (b : Fin t → Fin 6) (U : List Nat) (hU : U.length < t) :
    ∃ col : Nat → Fin 3, ∀ u ∈ U, ∀ v ∈ U, edgeOf b u v → col u ≠ col v := by
  rcases exists_missed_coord_of_length_lt owner U hU with ⟨i0, hmiss⟩
  -- Set coordinate i0 so total sumMod6 becomes 1 (force-YES positive promise image!)
  let vYes : Fin 6 := add6 (sub6 ⟨1, by decide⟩ (sumMod6 t b)) (b i0)
  let bYes := setCoord b i0 vYes
  have hsumYes : sumMod6 t bYes = ⟨1, by decide⟩ := by
    dsimp only [bYes, vYes]
    rw [sumMod6_setCoord]
    apply Fin.ext; unfold add6 sub6; dsimp only; omega
  have hpos : sixResidueVerdict payload (sumMod6 t bYes) = true := by
    rw [hsumYes]; exact verdict_at_one payload
  rcases hpos_col bYes hpos with ⟨col, hcol⟩
  refine ⟨col, fun u hu v hv hedge => ?_⟩
  have hedgeYes : edgeOf bYes u v := (hlocal_edit b i0 vYes u v (hmiss u hu) (hmiss v hv)).2 hedge
  exact hcol u v hedgeYes

/--
  OPPOSITE-VERDICT `< t / 5` LABELED-NEIGHBORHOOD INVARIANCE:
  In a bounded-degree (`≤ 4`) two-path graph, every vertex `v ∈ T` has closed neighborhood
  `closedNbh v` of length `≤ 5` (itself + at most 4 incident neighbors).
  For EVERY vertex list `T` with `5 * T.length < t`:
  there exists an OPPOSITE-VERDICT legal promise image `b'` whose ENTIRE list of edges
  incident to ANY `u ∈ T` (both endpoints and labels!) coincides identically with `b`!
-/
def flatClosedNbh (closedNbh : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | u :: us => closedNbh u ++ flatClosedNbh closedNbh us

theorem length_flatClosedNbh_le (closedNbh : Nat → List Nat)
    (hdeg : ∀ u, (closedNbh u).length ≤ 5) :
    ∀ T : List Nat, (flatClosedNbh closedNbh T).length ≤ 5 * T.length
  | [] => Nat.le_refl 0
  | u :: us => by
      simp only [flatClosedNbh, List.length_append, List.length_cons]
      have h1 := hdeg u
      have h2 := length_flatClosedNbh_le closedNbh hdeg us
      omega

theorem mem_flatClosedNbh {closedNbh : Nat → List Nat} {u w : Nat} :
    ∀ {T : List Nat}, u ∈ T → w ∈ closedNbh u → w ∈ flatClosedNbh closedNbh T
  | [], h, _ => by cases h
  | x :: xs, h, hw => by
      simp only [flatClosedNbh, List.mem_append]
      cases h with
      | head => exact Or.inl hw
      | tail _ htail => exact Or.inr (mem_flatClosedNbh htail hw)

theorem labeled_neighborhood_invariance_lt_t_div_5 {t : Nat}
    (payload : Bool) (owner : Nat → Option (Fin t))
    (closedNbh : Nat → List Nat)
    (hdeg : ∀ u, (closedNbh u).length ≤ 5)
    (edgeOf : (Fin t → Fin 6) → Nat → Nat → Prop)
    -- Any edge incident to u in either b or a single-coord flip avoiding closedNbh(u) is unchanged!
    (hlocal_nbh : ∀ b i0 v' u w,
      (∀ z ∈ closedNbh u, owner z ≠ some i0) →
      (edgeOf (setCoord b i0 v') u w ↔ edgeOf b u w))
    (b : Fin t → Fin 6) (T : List Nat) (hT : 5 * T.length < t) :
    ∃ b' : Fin t → Fin 6,
      sixResidueVerdict payload (sumMod6 t b') = !(sixResidueVerdict payload (sumMod6 t b)) ∧
      ∀ u ∈ T, ∀ w, edgeOf b' u w ↔ edgeOf b u w := by
  let N_T := flatClosedNbh closedNbh T
  have hlen : N_T.length < t :=
    Nat.lt_of_le_of_lt (length_flatClosedNbh_le closedNbh hdeg T) hT
  rcases exists_missed_coord_of_length_lt owner N_T hlen with ⟨i0, hmiss⟩
  let vOpp := flipCoordVal payload b i0
  let b' := setCoord b i0 vOpp
  refine ⟨b', flipCoordVal_reverses_verdict payload b i0, fun u hu w => ?_⟩
  have hnbh_miss : ∀ z ∈ closedNbh u, owner z ≠ some i0 :=
    fun z hz => hmiss z (mem_flatClosedNbh hu hz)
  exact hlocal_nbh b i0 vOpp u w hnbh_miss

end GuardedLocalColorability


-- ============================================================================
-- SECTION 3: Exact Marginal Bijection (`< t` Coordinates), Deterministic `≥ t`,
--            & Monte Carlo `≥ (1 - 2ε) · t` Query Lower Bound
-- ============================================================================

section QueryAndMarginalBounds

/--
  EXACT MARGINAL BIJECTION ON `< t` COORDINATES:
  Fix ANY omitted coordinate `i0 : Fin t` and ANY two target sums `r1, r2 : Fin 6`
  (e.g., `r1 = 1` for all-YES and `r2 = 2` for all-NO!).
  The shift map `b ↦ setCoord b i0 (add6 (sub6 r2 r1) (b i0))` is an EXACT BIJECTION
  between `{b | sumMod6 t b = r1}` and `{b | sumMod6 t b = r2}` that leaves EVERY OTHER
  coordinate `i ≠ i0` IDENTICAL!
  Therefore the uniform distributions on `S = 1` and `S = 2` have IDENTICAL marginals on
  ANY subset of `< t` coordinates (and on any adaptive transcript reading `< t` coordinates)!
-/
def shiftSumBijection {t : Nat} (i0 : Fin t) (r1 r2 : Fin 6) (b : Fin t → Fin 6) : Fin t → Fin 6 :=
  setCoord b i0 (add6 (sub6 r2 r1) (b i0))

theorem uniform_sum_marginal_bijection {t : Nat} (i0 : Fin t) (r1 r2 : Fin 6)
    (b : Fin t → Fin 6) (hb : sumMod6 t b = r1) :
    sumMod6 t (shiftSumBijection i0 r1 r2 b) = r2 ∧
    (∀ i, i ≠ i0 → shiftSumBijection i0 r1 r2 b i = b i) ∧
    shiftSumBijection i0 r2 r1 (shiftSumBijection i0 r1 r2 b) = b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftSumBijection
    rw [sumMod6_setCoord, hb]
    apply Fin.ext; unfold add6 sub6; dsimp only; omega
  · intro i hi
    unfold shiftSumBijection setCoord
    rw [if_neg hi]
  · funext i
    unfold shiftSumBijection setCoord
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, if_pos rfl]
      apply Fin.ext; unfold add6 sub6; dsimp only; omega
    · rw [if_neg hi, if_neg hi]

/--
  DETERMINISTIC `≥ t` COORDINATE-QUERY LOWER BOUND:
  Suppose a deterministic algorithm `out : (Fin t → Fin 6) → Bool` decides
  `sixResidueVerdict payload (sumMod6 t b)` on EVERY control vector `b`, and
  `queried b i = false` implies changing ONLY coordinate `i` does not alter `out`.
  Then on EVERY single input `b`, `out` MUST query ALL `t` coordinates (`finSum t = t`)!
-/
theorem deterministic_promise_hits_all_t_groups {t : Nat}
    (payload : Bool)
    (out : (Fin t → Fin 6) → Bool)
    (queried : (Fin t → Fin 6) → Fin t → Bool)
    (hcorrect : ∀ b, out b = sixResidueVerdict payload (sumMod6 t b))
    (hblind : ∀ b i v', queried b i = false → out (setCoord b i v') = out b)
    (b : Fin t → Fin 6) :
    (∀ i : Fin t, queried b i = true) ∧
    finSum t (fun i => if queried b i then 1 else 0) = t := by
  have hall : ∀ i : Fin t, queried b i = true := by
    intro i
    cases hq : queried b i with
    | true => rfl
    | false =>
        exfalso
        let vOpp := flipCoordVal payload b i
        have hsame := hblind b i vOpp hq
        rw [hcorrect (setCoord b i vOpp), hcorrect b,
            flipCoordVal_reverses_verdict payload b i] at hsame
        have hnot : ∀ x : Bool, (!x) = x → False := fun x hx => by cases x <;> cases hx
        exact hnot _ hsame
  refine ⟨hall, ?_⟩
  have hcon : finSum t (fun i => if queried b i then 1 else 0) = finSum t (fun _ => 1) :=
    finSum_congr (fun i => by rw [hall i]; rfl)
  rw [hcon, finSum_const, Nat.mul_one]

/--
  MONTE CARLO SINGLE-COORDINATE COUPLING LOWER BOUND (EXACT FINITE-COIN ARITHMETIC):
  For a randomized algorithm over `C` equiprobable coins `c : Fin C` with error count
  at most `errCount` on EVERY promise input `b` (`ε = errCount / C < 1/2`),
  coupling `b` and its single-coordinate opposite-verdict neighbor `b'` on the SAME coin `c`
  proves that for EVERY `b` and EVERY coordinate `i : Fin t`:
    `hitCount(b, i) + 2 * errCount ≥ C`!
-/
theorem monte_carlo_single_coord_hit_lb {t C : Nat}
    (payload : Bool) (errCount : Nat)
    (out : Fin C → (Fin t → Fin 6) → Bool)
    (queried : Fin C → (Fin t → Fin 6) → Fin t → Bool)
    (herror : ∀ b, finSum C (fun c =>
        if out c b ≠ sixResidueVerdict payload (sumMod6 t b) then 1 else 0) ≤ errCount)
    (hblind : ∀ c b i v', queried c b i = false → out c (setCoord b i v') = out c b)
    (b : Fin t → Fin 6) (i : Fin t) :
    C ≤ finSum C (fun c => if queried c b i then 1 else 0) + 2 * errCount := by
  let b' := setCoord b i (flipCoordVal payload b i)
  have hflip : sixResidueVerdict payload (sumMod6 t b') =
      !(sixResidueVerdict payload (sumMod6 t b)) :=
    flipCoordVal_reverses_verdict payload b i
  -- Pointwise on every coin c: either queried c b i = true, or c errs on b, or c errs on b'!
  have hpt : ∀ c : Fin C,
      1 ≤ (if queried c b i then 1 else 0) +
          (if out c b ≠ sixResidueVerdict payload (sumMod6 t b) then 1 else 0) +
          (if out c b' ≠ sixResidueVerdict payload (sumMod6 t b') then 1 else 0) := by
    intro c
    cases hq : queried c b i with
    | true => simp; omega
    | false =>
        have hsame := hblind c b i (flipCoordVal payload b i) hq
        by_cases herr1 : out c b ≠ sixResidueVerdict payload (sumMod6 t b)
        · rw [if_pos herr1]; omega
        · have heq1 : out c b = sixResidueVerdict payload (sumMod6 t b) := by
            cases ha : out c b <;> cases hb : sixResidueVerdict payload (sumMod6 t b) <;>
              simp_all
          have herr2 : out c b' ≠ sixResidueVerdict payload (sumMod6 t b') := by
            dsimp only [b']
            rw [hsame, heq1, hflip]
            cases sixResidueVerdict payload (sumMod6 t b) <;> decide
          rw [if_pos herr2]; omega
  have hsum := finSum_le hpt
  rw [finSum_const, Nat.mul_one, finSum_add, finSum_add] at hsum
  have he1 := herror b
  have he2 := herror b'
  omega

/--
  MASTER MONTE CARLO EXPECTED-QUERY LOWER BOUND (`E[queries] ≥ (1 - 2ε) · t`):
  Summing `monte_carlo_single_coord_hit_lb` over all `i : Fin t` and swapping sums proves
  that for EVERY single promise file `b : Fin t → Fin 6`:
    `C * t ≤ ∑_{c : Fin C} (groupsHit c b) + 2 * errCount * t`!
  Dividing by `C` gives `E_c[groupsHit c b] ≥ (1 - 2ε) · t` on EVERY file of BOTH verdicts!
-/
theorem monte_carlo_expected_queries_lb {t C : Nat}
    (payload : Bool) (errCount : Nat)
    (out : Fin C → (Fin t → Fin 6) → Bool)
    (queried : Fin C → (Fin t → Fin 6) → Fin t → Bool)
    (herror : ∀ b, finSum C (fun c =>
        if out c b ≠ sixResidueVerdict payload (sumMod6 t b) then 1 else 0) ≤ errCount)
    (hblind : ∀ c b i v', queried c b i = false → out c (setCoord b i v') = out c b)
    (b : Fin t → Fin 6) :
    C * t ≤
      finSum C (fun c => finSum t (fun i => if queried c b i then 1 else 0)) +
      2 * errCount * t := by
  have hcoord : ∀ i : Fin t,
      C ≤ finSum C (fun c => if queried c b i then 1 else 0) + 2 * errCount :=
    fun i => monte_carlo_single_coord_hit_lb payload errCount out queried herror hblind b i
  have hsum := finSum_le hcoord
  rw [finSum_const, finSum_add, finSum_const] at hsum
  rw [finSum_swap t C (fun i c => if queried c b i then 1 else 0)] at hsum
  have h1 : t * C = C * t := Nat.mul_comm t C
  have h2 : t * (2 * errCount) = 2 * errCount * t := Nat.mul_comm t (2 * errCount)
  rw [h1, h2] at hsum
  exact hsum

end QueryAndMarginalBounds

end GuardedColoringSingleLane
