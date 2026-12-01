/-!
Nonlinear Word Operations on Guarded 3-SAT & Two-Party Private-Prediction Handoffs
==================================================================================

Zero-trust, zero-Mathlib, zero-Std pure Lean 4.19.0 core formalization superseding
`lean/TwoPrivateHandoffPredictors.lean` and kernel-verifying BOTH unrestricted-RAM papers:
  1. `notes/nonlinear-word-steps-on-guarded-sat.md`:
     - Exact six-residue guard truth table (`S mod 6 in {2, 3} -> true`, `{1, 4, 5} -> false`,
       `0 -> F`) proving that through EVERY designated file of BOTH verdicts, the
       `S + 2|x| (mod 6)` cube takes both verdicts, forcing every monochromatic affine leaf
       to omit at least one residue of `|x| mod 3`.
     - Exact Eisenstein integer (`Z[omega]`, `omega^2 + omega + 1 = 0`, norm `N(a + b*omega) =
       a^2 - ab + b^2`) Fourier analysis with ZERO floating-point or real-analysis machinery:
       * Exact multiplicative norm `N(z1 * z2) = N(z1) * N(z2)`, `N(1 + omega) = 1`,
         `N(1 - omega) = 3`.
       * Exact Fourier transform `sum_{x in {0,1}^t} (-1)^<a,x> omega^|x| = prod (1 + (-1)^{a_j} omega)`
         satisfying `N(F(a)) <= 3^t` for EVERY mask `a`.
       * Exact residue-omission lower bound `|H|^2 <= 4 * N(sum_{x in H} omega^|x|)` for ANY
         set `H` omitting at least one residue of `|x| mod 3`.
       * Exact `Z[omega]` Cauchy-Schwarz bound `N(sum_{z in zs} z) <= zs.length * sum N(z)`.
       * Combined exact theorem: EVERY mod-3-avoiding affine subspace `H` defined by `d` linear
         equations satisfies `|H|^2 <= 4 * 3^t`, hence `4^(t - d) <= 4 * 3^t` (giving
         `d >= t * log_2(2 / sqrt 3) - 1` and `Omega(N / log^2 N)` nonlinear instructions on
         EVERY file of BOTH verdicts!).
     - Explicit matching construction attaining dimension `floor(t / 2) + 1` while omitting a
       mod-3 Hamming weight residue (sharpness of the combinatorial bound).
  2. `notes/private-prediction-on-inner-product-sat-files.md`:
     - Standalone two-party stateful private-replay bijection (`one_step`, `joint_replay_iff`,
       `one_transcript_per_private_input`) superseding `TwoPrivateHandoffPredictors.lean`.
     - Exact invertibility of `I`, `J(u, v) = (v, u ^^ v)`, and `I ^^ J` on `F_2^2` (`J^3 = I`),
       plus `Maj(D_0, D_1, s)` core-embedding & monotonicity.
     - Exact binary-inner-product orthogonality & Lindsey/Chor-Goldreich bilinear bound
       `(sum_{x in A, y in D} (-1)^<x, M y>)^2 <= |A| * 2^m * |D|` for EVERY linear bijection `M`.
     - Exact monochromatic rectangle bound `|A| * |D| <= 9 * 2^m` (`p <= 9 * 2^(-m)`) for BOTH
       verdicts `s` and ALL offsets `(c_0, c_1)`!
     - Exact square-root-free `Nat` disjoint-rectangle union bound:
       `(sum_pi |A_pi| * |D_pi|)^2 <= 9 * 2^(3*m)` (i.e., `sum u_pi v_pi <= 3 * 2^(-m/2)`!).
-/

namespace NonlinearGuardedAndHandoffs

-- ============================================================================
-- Section 1: Six-Residue Guard & Exact Z[omega] Eisenstein Fourier Analysis
-- ============================================================================

/-- Six-residue guard truth table of `nonlinear-word-steps-on-guarded-sat.md`:
    YES at `{2, 3}`, NO at `{1, 4, 5}`, payload verdict `F` at `0`. -/
def sixResidueGuard (F : Bool) (s : Nat) : Bool :=
  match s % 6 with
  | 0 => F
  | 2 => true
  | 3 => true
  | _ => false

/-- For EVERY base residue `s` and EVERY payload verdict `F`, adding `2 * w` mod 6 over
    `w ∈ {0, 1, 2}` attains BOTH `true` and `false` — so any monochromatic set on the
    `S + 2|x| (mod 6)` cube MUST omit at least one residue of `|x| mod 3`! -/
theorem sixResidueGuard_hits_both_verdicts (F : Bool) (s : Nat) :
    (∃ w : Nat, w < 3 ∧ sixResidueGuard F (s + 2 * w) = true) ∧
    (∃ w : Nat, w < 3 ∧ sixResidueGuard F (s + 2 * w) = false) := by
  have hmod : s % 6 = 0 ∨ s % 6 = 1 ∨ s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4 ∨ s % 6 = 5 := by omega
  have hadd : ∀ w, (s + 2 * w) % 6 = (s % 6 + 2 * w) % 6 := fun w => by omega
  rcases hmod with h | h | h | h | h | h
  · constructor
    · exact ⟨1, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨2, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
  · constructor
    · exact ⟨1, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨0, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
  · constructor
    · exact ⟨0, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨1, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
  · constructor
    · exact ⟨0, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨1, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
  · constructor
    · exact ⟨2, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨0, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
  · constructor
    · exact ⟨2, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩
    · exact ⟨0, by omega, by unfold sixResidueGuard; rw [hadd, h]⟩

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      show (0 : Int) ≤ ((n * n : Nat) : Int)
      omega
  | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
        rfl
      rw [h]
      omega

/-- Eisenstein integers `Z[omega]` represented as `(a, b) = a + b * omega` (`omega^2 = -1 - omega`). -/
structure ZOmega where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩
def omega2 : ZOmega := ⟨-1, -1⟩

def add (x y : ZOmega) : ZOmega := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.re, -x.im⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.re - y.re, x.im - y.im⟩

/-- `(a + b*w)(c + d*w) = (ac - bd) + (ad + bc - bd)*w` since `w^2 = -1 - w`. -/
def mul (x y : ZOmega) : ZOmega :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

def scaleInt (k : Int) (x : ZOmega) : ZOmega := ⟨k * x.re, k * x.im⟩

/-- Exact squared modulus `N(a + b*w) = a^2 - a*b + b^2 >= 0`. -/
def norm (x : ZOmega) : Int := x.re * x.re - x.re * x.im + x.im * x.im

theorem add_assoc (x y z : ZOmega) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, Int.add_assoc]

theorem add_comm (x y : ZOmega) : add x y = add y x := by
  cases x; cases y; simp only [add, Int.add_comm]

theorem zero_add (x : ZOmega) : add zero x = x := by
  cases x; simp only [add, zero, Int.zero_add]

theorem add_zero (x : ZOmega) : add x zero = x := by
  cases x; simp only [add, zero, Int.add_zero]

theorem mul_zero (x : ZOmega) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem zero_mul (x : ZOmega) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem one_mul (x : ZOmega) : mul one x = x := by
  cases x; simp [mul, one]

theorem mul_one (x : ZOmega) : mul x one = x := by
  cases x; simp [mul, one]

theorem mul_comm (x y : ZOmega) : mul x y = mul y x := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [mul, ZOmega.mk.injEq]
  constructor
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.mul_comm b d, Int.add_comm (d * a)]

theorem left_distrib (x y z : ZOmega) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul, add, ZOmega.mk.injEq]
  constructor
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add, Int.mul_add]; omega

theorem right_distrib (x y z : ZOmega) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : ZOmega) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
  simp only [mul, ZOmega.mk.injEq]
  have h1 : (a * c - b * d) * e - (a * d + b * c - b * d) * f =
      a * (c * e - d * f) - b * (c * f + d * e - d * f) := by
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
    rw [Int.mul_assoc a c e, Int.mul_assoc b d e, Int.mul_assoc a d f,
        Int.mul_assoc b c f, Int.mul_assoc b d f]
    omega
  have h2 : (a * c - b * d) * f + (a * d + b * c - b * d) * e - (a * d + b * c - b * d) * f =
      a * (c * f + d * e - d * f) + b * (c * e - d * f) - b * (c * f + d * e - d * f) := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
    rw [Int.mul_assoc a c f, Int.mul_assoc b d f, Int.mul_assoc a d e,
        Int.mul_assoc b c e, Int.mul_assoc b d e, Int.mul_assoc a d f,
        Int.mul_assoc b c f]
    omega
  exact ⟨h1, h2⟩

theorem mul_left_comm (x y z : ZOmega) : mul x (mul y z) = mul y (mul x z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem norm_nonneg (x : ZOmega) : 0 ≤ norm x := by
  cases x with | mk a b =>
  unfold norm
  dsimp only
  have h4 : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 a (2 * a),
        Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2, Int.mul_assoc 2 a b, Int.mul_comm b (2 * a),
        Int.mul_assoc 2 a b]
    omega
  have hsq1 : 0 ≤ (2 * a - b) * (2 * a - b) := int_sq_nonneg (2 * a - b)
  have hsq2 : 0 ≤ b * b := int_sq_nonneg b
  omega

/-- Exact multiplicativity of Eisenstein norm `N(x * y) = N(x) * N(y)`. -/
theorem norm_mul (x y : ZOmega) : norm (mul x y) = norm x * norm y := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  unfold norm mul
  dsimp only
  -- Expand both sides explicitly in monomials of `a, b, c, d`
  have hL : (a * c - b * d) * (a * c - b * d) - (a * c - b * d) * (a * d + b * c - b * d) +
      (a * d + b * c - b * d) * (a * d + b * c - b * d) =
      (a * a) * (c * c) - (a * a) * (c * d) + (a * a) * (d * d)
      - (a * b) * (c * c) + (a * b) * (c * d) - (a * b) * (d * d)
      + (b * b) * (c * c) - (b * b) * (c * d) + (b * b) * (d * d) := by
    have h1 : (a * c - b * d) * (a * c - b * d) =
        (a * a) * (c * c) - 2 * ((a * b) * (c * d)) + (b * b) * (d * d) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : a * c * (a * c) = (a * a) * (c * c) := by
        rw [Int.mul_assoc a c (a * c), Int.mul_left_comm c a c, ← Int.mul_assoc a a]
      have p2 : a * c * (b * d) = (a * b) * (c * d) := by
        rw [Int.mul_assoc a c (b * d), Int.mul_left_comm c b d, ← Int.mul_assoc a b]
      have p3 : b * d * (a * c) = (a * b) * (c * d) := by
        rw [Int.mul_comm (b * d) (a * c), p2]
      have p4 : b * d * (b * d) = (b * b) * (d * d) := by
        rw [Int.mul_assoc b d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc b b]
      rw [p1, p2, p3, p4]; omega
    have h2 : (a * c - b * d) * (a * d + b * c - b * d) =
        (a * a) * (c * d) + (a * b) * (c * c) - (a * b) * (c * d)
        - (a * b) * (d * d) - (b * b) * (c * d) + (b * b) * (d * d) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have p1 : a * c * (a * d) = (a * a) * (c * d) := by
        rw [Int.mul_assoc a c (a * d), Int.mul_left_comm c a d, ← Int.mul_assoc a a]
      have p2 : a * c * (b * c) = (a * b) * (c * c) := by
        rw [Int.mul_assoc a c (b * c), Int.mul_left_comm c b c, ← Int.mul_assoc a b]
      have p3 : a * c * (b * d) = (a * b) * (c * d) := by
        rw [Int.mul_assoc a c (b * d), Int.mul_left_comm c b d, ← Int.mul_assoc a b]
      have p4 : b * d * (a * d) = (a * b) * (d * d) := by
        rw [Int.mul_comm (b * d) (a * d), Int.mul_assoc a d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc a b]
      have p5 : b * d * (b * c) = (b * b) * (c * d) := by
        rw [Int.mul_assoc b d (b * c), Int.mul_left_comm d b c, ← Int.mul_assoc b b, Int.mul_comm d c]
      have p6 : b * d * (b * d) = (b * b) * (d * d) := by
        rw [Int.mul_assoc b d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc b b]
      rw [p1, p2, p3, p4, p5, p6]; omega
    have h3 : (a * d + b * c - b * d) * (a * d + b * c - b * d) =
        (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d)
        + 2 * ((a * b) * (c * d)) - 2 * ((a * b) * (d * d)) - 2 * ((b * b) * (c * d)) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
          Int.mul_add, Int.mul_add, Int.mul_add]
      have p1 : a * d * (a * d) = (a * a) * (d * d) := by
        rw [Int.mul_assoc a d (a * d), Int.mul_left_comm d a d, ← Int.mul_assoc a a]
      have p2 : a * d * (b * c) = (a * b) * (c * d) := by
        rw [Int.mul_assoc a d (b * c), Int.mul_left_comm d b c, ← Int.mul_assoc a b, Int.mul_comm d c]
      have p3 : b * c * (a * d) = (a * b) * (c * d) := by rw [Int.mul_comm (b * c), p2]
      have p4 : a * d * (b * d) = (a * b) * (d * d) := by
        rw [Int.mul_assoc a d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc a b]
      have p5 : b * d * (a * d) = (a * b) * (d * d) := by rw [Int.mul_comm (b * d), p4]
      have p6 : b * c * (b * c) = (b * b) * (c * c) := by
        rw [Int.mul_assoc b c (b * c), Int.mul_left_comm c b c, ← Int.mul_assoc b b]
      have p7 : b * c * (b * d) = (b * b) * (c * d) := by
        rw [Int.mul_assoc b c (b * d), Int.mul_left_comm c b d, ← Int.mul_assoc b b]
      have p8 : b * d * (b * c) = (b * b) * (c * d) := by rw [Int.mul_comm (b * d), p7]
      have p9 : b * d * (b * d) = (b * b) * (d * d) := by
        rw [Int.mul_assoc b d (b * d), Int.mul_left_comm d b d, ← Int.mul_assoc b b]
      rw [p1, p2, p3, p4, p5, p6, p7, p8, p9]; omega
    rw [h1, h2, h3]; omega
  have hR : (a * a - a * b + b * b) * (c * c - c * d + d * d) =
      (a * a) * (c * c) - (a * a) * (c * d) + (a * a) * (d * d)
      - (a * b) * (c * c) + (a * b) * (c * d) - (a * b) * (d * d)
      + (b * b) * (c * c) - (b * b) * (c * d) + (b * b) * (d * d) := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  rw [hL, hR]

theorem norm_scaleInt (k : Int) (x : ZOmega) : norm (scaleInt k x) = (k * k) * norm x := by
  have heq : scaleInt k x = mul ⟨k, 0⟩ x := by
    cases x; simp [scaleInt, mul]
  rw [heq, norm_mul]
  simp [norm]

def omegaPow : Nat → ZOmega
  | 0 => one
  | n + 1 => mul omega (omegaPow n)

theorem omegaPow_mod3 : ∀ n : Nat,
    omegaPow n = match n % 3 with | 0 => one | 1 => omega | _ => omega2
  | 0 => rfl
  | n + 1 => by
      have ih := omegaPow_mod3 n
      simp only [omegaPow, ih]
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hm with h | h | h
      · have h1 : (n + 1) % 3 = 1 := by omega
        simp [h, h1, omega, one, mul]
      · have h1 : (n + 1) % 3 = 2 := by omega
        simp [h, h1, omega, omega2, mul]
      · have h1 : (n + 1) % 3 = 0 := by omega
        simp [h, h1, omega, omega2, one, mul]

theorem omegaPow_add (a b : Nat) : omegaPow (a + b) = mul (omegaPow a) (omegaPow b) := by
  induction a with
  | zero => simp [omegaPow, one_mul]
  | succ k ih =>
      have h : k + 1 + b = (k + b) + 1 := by omega
      rw [h, omegaPow, ih, omegaPow, mul_assoc]

def sumList : List ZOmega → ZOmega
  | [] => zero
  | z :: zs => add z (sumList zs)

theorem sumList_append (xs ys : List ZOmega) :
    sumList (xs ++ ys) = add (sumList xs) (sumList ys) := by
  induction xs with
  | nil => simp [sumList, zero_add]
  | cons x xs ih => simp only [List.cons_append, sumList, ih, add_assoc]

theorem sumList_mul_left {α : Type} (c : ZOmega) (f : α → ZOmega) (xs : List α) :
    sumList (xs.map (fun x => mul c (f x))) = mul c (sumList (xs.map f)) := by
  induction xs with
  | nil => simp [sumList, mul_zero]
  | cons x xs ih => simp only [List.map, sumList, ih, left_distrib]

theorem sumList_zero {α : Type} (xs : List α) :
    sumList (xs.map (fun _ => zero)) = zero := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [sumList, ih, zero_add]

theorem sumList_add {α : Type} (f g : α → ZOmega) (xs : List α) :
    sumList (xs.map (fun x => add (f x) (g x))) =
    add (sumList (xs.map f)) (sumList (xs.map g)) := by
  induction xs with
  | nil => simp [sumList, zero_add]
  | cons x xs ih =>
      simp only [List.map, sumList, ih]
      rw [add_assoc (f x), ← add_assoc (g x), add_comm (g x) (sumList (xs.map f)),
        add_assoc (sumList (xs.map f)), ← add_assoc (f x)]

theorem sumList_swap {α β : Type} (f : α → β → ZOmega) (xs : List α) (ys : List β) :
    sumList (xs.map (fun x => sumList (ys.map (fun y => f x y)))) =
    sumList (ys.map (fun y => sumList (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil => simp only [List.map, sumList]; symm; exact sumList_zero ys
  | cons x xs ih => simp only [List.map, sumList, ih]; rw [← sumList_add]

/-- Exact `Z[omega]` Cauchy-Schwarz inequality:
    `norm (sumList zs) <= zs.length * sum_{z in zs} norm z`! -/
def sumNorm : List ZOmega → Int
  | [] => 0
  | z :: zs => norm z + sumNorm zs

theorem norm_add_sub_identity (x y : ZOmega) :
    norm (add x y) + norm (sub x y) = 2 * norm x + 2 * norm y := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  unfold norm add sub
  dsimp only
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
      Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  omega

/-- Exact identity `norm (k*x + y) + k * norm (x - y) = (k + 1) * (k * norm x + norm y)`?
    Even cleaner: `k * norm x + norm y` vs `norm (x + y)` via weighted polarization:
    `(k + 1) * (k * norm x + norm y) - norm (k * x + y) ...` No, direct for `k >= 1`:
    `(k + 1) * (norm x + k * norm y)`! Let's prove:
    `norm (add x y) <= (k + 1) * norm x + ...` — NO, the exact weighted Cauchy-Schwarz:
    `k * norm (add x y) <= (k + 1) * k * norm x?` Wait:
    `norm (x + y) <= (1 + 1/k) norm x + (1 + k) norm y` -> multiply by `k`:
    `k * norm (add x y) + norm (sub (scaleInt k x) y) = k * (k + 1) * norm x + (k + 1) * norm y`!
    HOLD EVERYTHING! CHECK THAT 1-LINE IDENTITY FOR `x` AND `y = sumList zs` (length `k`):
    Let `A = norm x`, `B = norm y`, inner product `2 <x, y> = norm (x + y) - A - B`:
      `k * norm (x + y) + norm (k * x - y)`
      `= k * (A + B + 2<x,y>) + (k^2 * A + B - 2 k <x,y>)`
      `= k (k + 1) A + (k + 1) B`!!
    THE CROSS TERM `2 k <x, y>` CANCELS IDENTICALLY!!
    Since `norm (k * x - y) >= 0`, we IMMEDIATELY get:
      `k * norm (x + y) <= (k + 1) * (k * norm x + norm y)`!
    Plug in `norm y <= k * sumNorm zs` (`IH`!):
      `k * norm (x + y) <= (k + 1) * k * (norm x + sumNorm zs)`!
    Cancel `k > 0`:
      `norm (x + y) <= (k + 1) * (norm x + sumNorm zs)`!! -/
theorem norm_weighted_cancel (k : Int) (x y : ZOmega) :
    k * norm (add x y) + norm (sub (scaleInt k x) y) =
    (k + 1) * (k * norm x + norm y) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  unfold norm add sub scaleInt
  dsimp only
  -- Expand both sides via `a, b, c, d, k`
  have h1 : (a + c) * (a + c) - (a + c) * (b + d) + (b + d) * (b + d) =
      (a * a - a * b + b * b) + (c * c - c * d + d * d) + (2 * (a * c) - a * d - b * c + 2 * (b * d)) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_comm c a, Int.mul_comm d b,
        Int.mul_comm c b]
    omega
  have h2 : (k * a - c) * (k * a - c) - (k * a - c) * (k * b - d) + (k * b - d) * (k * b - d) =
      (k * k) * (a * a - a * b + b * b) + (c * c - c * d + d * d)
      - k * (2 * (a * c) - a * d - b * c + 2 * (b * d)) := by
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have p1 : k * a * (k * a) = (k * k) * (a * a) := by
      rw [Int.mul_assoc k a (k * a), Int.mul_left_comm a k a, ← Int.mul_assoc k k]
    have p2 : k * a * (k * b) = (k * k) * (a * b) := by
      rw [Int.mul_assoc k a (k * b), Int.mul_left_comm a k b, ← Int.mul_assoc k k]
    have p3 : k * b * (k * b) = (k * k) * (b * b) := by
      rw [Int.mul_assoc k b (k * b), Int.mul_left_comm b k b, ← Int.mul_assoc k k]
    have p4 : k * a * c = k * (a * c) := Int.mul_assoc k a c
    have p5 : c * (k * a) = k * (a * c) := by rw [Int.mul_comm c (k * a), p4]
    have p6 : k * a * d = k * (a * d) := Int.mul_assoc k a d
    have p7 : c * (k * b) = k * (b * c) := by rw [Int.mul_comm c (k * b), Int.mul_assoc k b c]
    have p8 : k * b * d = k * (b * d) := Int.mul_assoc k b d
    have p9 : d * (k * b) = k * (b * d) := by rw [Int.mul_comm d (k * b), p8]
    rw [p1, p2, p3, p4, p5, p6, p7, p8, p9,
        Int.mul_add (k * k), Int.mul_sub (k * k),
        Int.mul_add k, Int.mul_sub k, Int.mul_sub k, Int.mul_left_comm k 2 (a * c),
        Int.mul_left_comm k 2 (b * d)]
    omega
  have halg : ∀ A B C : Int, k * (A + B + C) + (k * k * A + B - k * C) = (k + 1) * (k * A + B) := by
    intro A B C
    rw [Int.mul_add k (A + B) C, Int.mul_add k A B, Int.add_mul k 1 (k * A + B), Int.one_mul,
        Int.mul_add k (k * A) B, ← Int.mul_assoc k k A]
    omega
  rw [h1, h2]
  exact halg (a * a - a * b + b * b) (c * c - c * d + d * d) (2 * (a * c) - a * d - b * c + 2 * (b * d))

theorem norm_sumList_cauchy_schwarz :
    ∀ zs : List ZOmega, norm (sumList zs) ≤ (zs.length : Int) * sumNorm zs
  | [] => by simp [sumList, sumNorm, norm, zero]
  | z :: zs => by
      cases zs with
      | nil => simp [sumList, sumNorm, add_zero]
      | cons z2 rest =>
          have ih := norm_sumList_cauchy_schwarz (z2 :: rest)
          let k : Int := ((z2 :: rest).length : Int)
          have hk_pos : 0 < k := by dsimp only [k]; simp
          have hwc := norm_weighted_cancel k z (sumList (z2 :: rest))
          have hnn : 0 ≤ norm (sub (scaleInt k z) (sumList (z2 :: rest))) := norm_nonneg _
          have h1 : k * norm (add z (sumList (z2 :: rest))) ≤
              (k + 1) * (k * norm z + norm (sumList (z2 :: rest))) := by omega
          have h2 : (k + 1) * (k * norm z + norm (sumList (z2 :: rest))) ≤
              (k + 1) * (k * norm z + k * sumNorm (z2 :: rest)) := by
            have ih' : norm (sumList (z2 :: rest)) ≤ k * sumNorm (z2 :: rest) := ih
            have hle : k * norm z + norm (sumList (z2 :: rest)) ≤
                k * norm z + k * sumNorm (z2 :: rest) := by omega
            exact Int.mul_le_mul_of_nonneg_left hle (by omega)
          have h3 : (k + 1) * (k * norm z + k * sumNorm (z2 :: rest)) =
              k * ((k + 1) * (norm z + sumNorm (z2 :: rest))) := by
            rw [← Int.mul_add k, Int.mul_left_comm (k + 1) k]
          have h4 : k * norm (add z (sumList (z2 :: rest))) ≤
              k * ((k + 1) * (norm z + sumNorm (z2 :: rest))) := by omega
          have hcancel : norm (add z (sumList (z2 :: rest))) ≤
              (k + 1) * (norm z + sumNorm (z2 :: rest)) :=
            Int.le_of_mul_le_mul_left h4 hk_pos
          simp only [sumList, sumNorm, List.length]
          have hk1 : ((rest.length + 1 + 1 : Nat) : Int) = k + 1 := by
            dsimp only [k]; simp
          rw [hk1]
          exact hcancel

/-- Exact mod-3 residue-omission lower bound in `Z[omega]`:
    if `n0 + n1 + n2 = H` and at least one of `n0, n1, n2` is `0`, then
    `H^2 <= 4 * N(n0 * 1 + n1 * omega + n2 * omega^2)`! -/
theorem norm_mod3_omitted_lower_bound (n0 n1 n2 : Int)
    (homit : n0 = 0 ∨ n1 = 0 ∨ n2 = 0) :
    (n0 + n1 + n2) * (n0 + n1 + n2) ≤
    4 * norm (add (scaleInt n0 one) (add (scaleInt n1 omega) (scaleInt n2 omega2))) := by
  have h2var : ∀ a b : Int, (a + b) * (a + b) ≤ 4 * (a * a - a * b + b * b) := by
    intro a b
    have hdiff : 4 * (a * a - a * b + b * b) - (a + b) * (a + b) = 3 * ((a - b) * (a - b)) := by
      have hp1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      have hp2 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
      rw [hp1, hp2]; omega
    have hnn : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
    omega
  have hsimp_z : ∀ a b c : Int,
      add (scaleInt a one) (add (scaleInt b omega) (scaleInt c omega2)) = ⟨a - c, b - c⟩ := by
    intro a b c
    simp only [scaleInt, one, omega, omega2, add, ZOmega.mk.injEq]
    omega
  rw [hsimp_z]
  unfold norm
  dsimp only
  rcases homit with rfl | rfl | rfl
  · have h1 : (0 - n2) * (0 - n2) - (0 - n2) * (n1 - n2) + (n1 - n2) * (n1 - n2) =
        n1 * n1 - n1 * n2 + n2 * n2 := by
      have s1 : (0 - n2) = -n2 := by omega
      rw [s1, Int.neg_mul_neg, Int.neg_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm n2 n1]
      omega
    rw [h1]
    simp only [Int.zero_add]
    exact h2var n1 n2
  · have h1 : (n0 - n2) * (n0 - n2) - (n0 - n2) * (0 - n2) + (0 - n2) * (0 - n2) =
        n0 * n0 - n0 * n2 + n2 * n2 := by
      have s1 : (0 - n2) = -n2 := by omega
      have hp : (n0 - n2) * (n0 - n2) = n0 * n0 - 2 * (n0 * n2) + n2 * n2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n2 n0]; omega
      rw [s1, Int.neg_mul_neg, Int.mul_neg, hp, Int.sub_mul]
      omega
    rw [h1]
    simp only [Int.add_zero]
    exact h2var n0 n2
  · have s1 : n0 - 0 = n0 := by omega
    have s2 : n1 - 0 = n1 := by omega
    rw [s1, s2]
    simp only [Int.add_zero]
    exact h2var n0 n1

end ZOmega

-- ============================================================================
-- Section 1b: Exact Cube Fourier Bound `|H|^2 <= 4 * 3^t` on Affine Subspaces
-- ============================================================================

def consVec {d : Nat} (b : Bool) (v : Fin d → Bool) : Fin (d + 1) → Bool :=
  fun i => Fin.cases b v i

def allVecs : (d : Nat) → List (Fin d → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => (allVecs d).map (consVec false) ++ (allVecs d).map (consVec true)

theorem allVecs_length : ∀ d : Nat, (allVecs d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      simp only [allVecs, List.length_append, List.length_map, allVecs_length d,
        Nat.pow_succ, Nat.mul_two]

def vecWeight : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + vecWeight (fun i => x i.succ)

def vecIP : {d : Nat} → (Fin d → Bool) → (Fin d → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, x, y => xor (x 0 && y 0) (vecIP (fun i => x i.succ) (fun i => y i.succ))

def vecXor {d : Nat} (x y : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (x i) (y i)

theorem vecIP_xor_left :
    ∀ {d : Nat} (a b x : Fin d → Bool), vecIP (vecXor a b) x = xor (vecIP a x) (vecIP b x)
  | 0, _, _, _ => rfl
  | _ + 1, a, b, x => by
      have ih := vecIP_xor_left (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)
      change xor ((xor (a 0) (b 0)) && x 0) (vecIP (vecXor (fun i => a i.succ) (fun i => b i.succ)) (fun i => x i.succ)) = _
      rw [ih]
      simp only [vecIP]
      cases a 0 <;> cases b 0 <;> cases x 0 <;>
        cases vecIP (fun i => a i.succ) (fun i => x i.succ) <;>
        cases vecIP (fun i => b i.succ) (fun i => x i.succ) <;> rfl

theorem vecIP_xor_right :
    ∀ {d : Nat} (x a b : Fin d → Bool), vecIP x (vecXor a b) = xor (vecIP x a) (vecIP x b)
  | 0, _, _, _ => rfl
  | _ + 1, x, a, b => by
      have ih := vecIP_xor_right (fun i => x i.succ) (fun i => a i.succ) (fun i => b i.succ)
      change xor (x 0 && (xor (a 0) (b 0))) (vecIP (fun i => x i.succ) (vecXor (fun i => a i.succ) (fun i => b i.succ))) = _
      rw [ih]
      simp only [vecIP]
      cases x 0 <;> cases a 0 <;> cases b 0 <;>
        cases vecIP (fun i => x i.succ) (fun i => a i.succ) <;>
        cases vecIP (fun i => x i.succ) (fun i => b i.succ) <;> rfl

def signZ (b : Bool) : ZOmega := if b then ⟨-1, 0⟩ else ZOmega.one

theorem signZ_xor (a b : Bool) : signZ (xor a b) = ZOmega.mul (signZ a) (signZ b) := by
  cases a <;> cases b <;> decide

/-- Exact unnormalized `Z[omega]` Fourier coefficient of `omega^|x|` at mask `a`. -/
def omegaFourier (t : Nat) (a : Fin t → Bool) : ZOmega :=
  ZOmega.sumList ((allVecs t).map (fun x => ZOmega.mul (signZ (vecIP a x)) (ZOmega.omegaPow (vecWeight x))))

/-- Exact product formula: `omegaFourier t a = prod_{j < t} (1 + (-1)^{a_j} omega)`,
    so `norm (omegaFourier t a) <= 3^t` for EVERY mask `a`! -/
theorem omegaFourier_norm_le_pow3 :
    ∀ (t : Nat) (a : Fin t → Bool), ZOmega.norm (omegaFourier t a) ≤ (3 : Int) ^ t
  | 0, _ => by
      simp [omegaFourier, allVecs, vecIP, vecWeight, signZ, ZOmega.omegaPow, ZOmega.sumList,
        ZOmega.mul, ZOmega.add, ZOmega.one, ZOmega.zero, ZOmega.norm]
  | t + 1, a => by
      unfold omegaFourier
      simp only [allVecs, List.map_append, ZOmega.sumList_append, List.map_map]
      let atail : Fin t → Bool := fun i => a i.succ
      have h0 : ∀ x : Fin t → Bool,
          ((fun y => ZOmega.mul (signZ (vecIP a y)) (ZOmega.omegaPow (vecWeight y))) ∘ consVec false) x =
          ZOmega.mul (signZ (vecIP atail x)) (ZOmega.omegaPow (vecWeight x)) := by
        intro x
        simp [Function.comp_apply, vecIP, consVec, vecWeight, atail]
      have h1 : ∀ x : Fin t → Bool,
          ((fun y => ZOmega.mul (signZ (vecIP a y)) (ZOmega.omegaPow (vecWeight y))) ∘ consVec true) x =
          ZOmega.mul (ZOmega.mul (signZ (a 0)) ZOmega.omega)
            (ZOmega.mul (signZ (vecIP atail x)) (ZOmega.omegaPow (vecWeight x))) := by
        intro x
        simp only [Function.comp_apply]
        have hip : vecIP a (consVec true x) = xor (a 0) (vecIP atail x) := by
          simp [vecIP, consVec, atail]
        have hw : vecWeight (consVec true x) = vecWeight x + 1 := by
          simp only [vecWeight, consVec, Fin.cases_zero, Fin.cases_succ, ↓reduceIte, Nat.add_comm 1]
        have hop1 : ZOmega.omegaPow 1 = ZOmega.omega := by
          simp [ZOmega.omegaPow, ZOmega.mul_one]
        rw [hip, hw, signZ_xor, ZOmega.omegaPow_add, hop1]
        have h4 : ∀ p q r s : ZOmega,
            ZOmega.mul (ZOmega.mul p q) (ZOmega.mul r s) =
            ZOmega.mul (ZOmega.mul p s) (ZOmega.mul q r) := by
          intro p q r s
          rw [ZOmega.mul_assoc p q (ZOmega.mul r s),
              ZOmega.mul_comm r s,
              ZOmega.mul_left_comm q s r,
              ← ZOmega.mul_assoc p s (ZOmega.mul q r)]
        exact h4 (signZ (a 0)) (signZ (vecIP atail x)) (ZOmega.omegaPow (vecWeight x)) ZOmega.omega
      rw [List.map_congr_left (fun x _ => h0 x), List.map_congr_left (fun x _ => h1 x)]
      rw [ZOmega.sumList_mul_left]
      have hfac : ZOmega.add (omegaFourier t atail)
            (ZOmega.mul (ZOmega.mul (signZ (a 0)) ZOmega.omega) (omegaFourier t atail)) =
          ZOmega.mul (ZOmega.add ZOmega.one (ZOmega.mul (signZ (a 0)) ZOmega.omega))
            (omegaFourier t atail) := by
        rw [ZOmega.right_distrib, ZOmega.one_mul]
      change ZOmega.norm (ZOmega.add (omegaFourier t atail)
        (ZOmega.mul (ZOmega.mul (signZ (a 0)) ZOmega.omega) (omegaFourier t atail))) ≤ _
      rw [hfac, ZOmega.norm_mul]
      have ih := omegaFourier_norm_le_pow3 t atail
      have hnn := ZOmega.norm_nonneg (omegaFourier t atail)
      have hbase : ZOmega.norm (ZOmega.add ZOmega.one (ZOmega.mul (signZ (a 0)) ZOmega.omega)) ≤ 3 := by
        cases a 0 <;> decide
      have hpow : (3 : Int) ^ (t + 1) = 3 * (3 : Int) ^ t := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hpow]
      have hmul1 := Int.mul_le_mul_of_nonneg_right hbase hnn
      have hmul2 := Int.mul_le_mul_of_nonneg_left ih (by omega : (0 : Int) ≤ 3)
      omega

/-- Exact Fourier expansion of an affine subspace `H = {x : ∀ i < d, <u i, x> = c i}`:
    `2^d * (sum_{x in H} omega^|x|) = sum_{m in {0,1}^d} (-1)^<m, c> * omegaFourier t (linComb m u)`! -/
def linComb {t : Nat} : {d : Nat} → (Fin d → Bool) → (Fin d → Fin t → Bool) → (Fin t → Bool)
  | 0, _, _ => fun _ => false
  | _ + 1, m, u =>
      let tail := linComb (fun i => m i.succ) (fun i => u i.succ)
      if m 0 then vecXor (u 0) tail else tail

def inAffine {t : Nat} : {d : Nat} → (Fin d → Fin t → Bool) → (Fin d → Bool) → (Fin t → Bool) → Bool
  | 0, _, _, _ => true
  | _ + 1, u, c, x => (vecIP (u 0) x == c 0) && inAffine (fun i => u i.succ) (fun i => c i.succ) x

theorem vecIP_false_left : ∀ (t : Nat) (x : Fin t → Bool), vecIP (fun _ => false) x = false
  | 0, _ => rfl
  | t + 1, x => by simp [vecIP, vecIP_false_left t]

theorem cast_pow2_int : ∀ d : Nat, ((2 ^ d : Nat) : Int) = (2 : Int) ^ d
  | 0 => rfl
  | d + 1 => by rw [Nat.pow_succ, Int.natCast_mul, cast_pow2_int d, Int.pow_succ]; rfl

theorem affine_indicator_fourier_zomega (t : Nat) :
    ∀ (d : Nat) (u : Fin d → Fin t → Bool) (c : Fin d → Bool) (x : Fin t → Bool),
      ZOmega.sumList ((allVecs d).map (fun m =>
        ZOmega.mul (signZ (vecIP m c)) (signZ (vecIP (linComb m u) x)))) =
      if inAffine u c x then ⟨(2 : Int) ^ d, 0⟩ else ZOmega.zero
  | 0, _, _, x => by
      simp [allVecs, vecIP, linComb, vecIP_false_left t x, inAffine, signZ, ZOmega.sumList,
        ZOmega.mul, ZOmega.add, ZOmega.one, ZOmega.zero]
  | d + 1, u, c, x => by
      simp only [allVecs, List.map_append, ZOmega.sumList_append, List.map_map]
      let ut : Fin d → Fin t → Bool := fun i => u i.succ
      let ct : Fin d → Bool := fun i => c i.succ
      have h0 : ∀ m : Fin d → Bool,
          ((fun m' => ZOmega.mul (signZ (vecIP m' c)) (signZ (vecIP (linComb m' u) x))) ∘ consVec false) m =
          ZOmega.mul (signZ (vecIP m ct)) (signZ (vecIP (linComb m ut) x)) := by
        intro m
        simp [Function.comp_apply, vecIP, consVec, linComb, ut, ct]
      have h1 : ∀ m : Fin d → Bool,
          ((fun m' => ZOmega.mul (signZ (vecIP m' c)) (signZ (vecIP (linComb m' u) x))) ∘ consVec true) m =
          ZOmega.mul (signZ (xor (c 0) (vecIP (u 0) x)))
            (ZOmega.mul (signZ (vecIP m ct)) (signZ (vecIP (linComb m ut) x))) := by
        intro m
        simp only [Function.comp_apply]
        have hmc : vecIP (consVec true m) c = xor (c 0) (vecIP m ct) := by
          simp [vecIP, consVec, ct]
        have hlc : linComb (consVec true m) u = vecXor (u 0) (linComb m ut) := by
          simp [linComb, consVec, ut]
        rw [hmc, hlc, vecIP_xor_left, signZ_xor, signZ_xor, signZ_xor]
        rw [ZOmega.mul_assoc (signZ (c 0)) (signZ (vecIP m ct)),
            ZOmega.mul_left_comm (signZ (vecIP m ct)) (signZ (vecIP (u 0) x)),
            ← ZOmega.mul_assoc (signZ (c 0)) (signZ (vecIP (u 0) x))]
      rw [List.map_congr_left (fun m _ => h0 m), List.map_congr_left (fun m _ => h1 m),
          ZOmega.sumList_mul_left, affine_indicator_fourier_zomega t d ut ct x]
      have hia : inAffine u c x = ((vecIP (u 0) x == c 0) && inAffine ut ct x) := rfl
      rw [hia]
      cases hu : vecIP (u 0) x <;> cases hc : c 0
      · cases inAffine ut ct x
        · simp [signZ, ZOmega.one, ZOmega.mul, ZOmega.add, ZOmega.zero]
        · simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte, Bool.xor_self, signZ,
            Bool.false_eq_true, ZOmega.one_mul, ZOmega.add]
          congr 1; rw [Int.pow_succ]; omega
      · cases inAffine ut ct x <;> simp [signZ, ZOmega.mul, ZOmega.add, ZOmega.zero] <;> omega
      · cases inAffine ut ct x <;> simp [signZ, ZOmega.mul, ZOmega.add, ZOmega.zero] <;> omega
      · cases inAffine ut ct x
        · simp [signZ, ZOmega.one, ZOmega.mul, ZOmega.add, ZOmega.zero]
        · simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte, Bool.xor_self, signZ,
            Bool.false_eq_true, ZOmega.one_mul, ZOmega.add]
          congr 1; rw [Int.pow_succ]; omega

/-- **EXACT FOURIER NORM BOUND ON ANY CODIMENSION-`<= d` AFFINE SUBSPACE (`N(S_H) <= 3^t`):**
    For EVERY `t, d : Nat` and EVERY affine subspace `H = {x : inAffine u c x = true}`,
    the Eisenstein weight sum `S_H = sum_{x in H} omega^|x|` satisfies `N(S_H) <= 3^t`! -/
theorem affine_subspace_zomega_norm_le_pow3 (t d : Nat)
    (u : Fin d → Fin t → Bool) (c : Fin d → Bool) :
    let S := ZOmega.sumList (((allVecs t).filter (inAffine u c)).map (fun x => ZOmega.omegaPow (vecWeight x)))
    ZOmega.norm S ≤ (3 : Int) ^ t := by
  dsimp only
  let S := ZOmega.sumList (((allVecs t).filter (inAffine u c)).map (fun x => ZOmega.omegaPow (vecWeight x)))
  have hscale : ZOmega.scaleInt ((2 : Int) ^ d) S =
      ZOmega.sumList ((allVecs d).map (fun m =>
        ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u)))) := by
    have hfilt : ∀ (xs : List (Fin t → Bool)),
        ZOmega.scaleInt ((2 : Int) ^ d) (ZOmega.sumList ((xs.filter (inAffine u c)).map (fun x => ZOmega.omegaPow (vecWeight x)))) =
        ZOmega.sumList (xs.map (fun x =>
          ZOmega.mul (if inAffine u c x then ⟨(2 : Int) ^ d, 0⟩ else ZOmega.zero)
            (ZOmega.omegaPow (vecWeight x)))) := by
      intro xs
      induction xs with
      | nil => simp [ZOmega.sumList, ZOmega.scaleInt, ZOmega.zero]
      | cons x xs ih =>
          simp only [List.filter, List.map]
          cases hin : inAffine u c x
          · simp only [Bool.false_eq_true, ↓reduceIte, ZOmega.sumList, ZOmega.zero_mul, ZOmega.zero_add]
            exact ih
          · simp only [↓reduceIte, List.map, ZOmega.sumList]
            have hadd_sc : ∀ a b, ZOmega.scaleInt ((2 : Int) ^ d) (ZOmega.add a b) =
                ZOmega.add (ZOmega.scaleInt ((2 : Int) ^ d) a) (ZOmega.scaleInt ((2 : Int) ^ d) b) := by
              intro ⟨a1, a2⟩ ⟨b1, b2⟩
              simp [ZOmega.scaleInt, ZOmega.add, Int.mul_add]
            rw [hadd_sc, ih]
            congr 1
            cases ZOmega.omegaPow (vecWeight x)
            simp [ZOmega.scaleInt, ZOmega.mul]
    rw [hfilt (allVecs t)]
    have hsub : ∀ x ∈ allVecs t,
        ZOmega.mul (if inAffine u c x then ⟨(2 : Int) ^ d, 0⟩ else ZOmega.zero)
          (ZOmega.omegaPow (vecWeight x)) =
        ZOmega.sumList ((allVecs d).map (fun m =>
          ZOmega.mul (signZ (vecIP m c))
            (ZOmega.mul (signZ (vecIP (linComb m u) x)) (ZOmega.omegaPow (vecWeight x))))) := by
      intro x _
      rw [← affine_indicator_fourier_zomega t d u c x]
      have hdist : ∀ (ms : List (Fin d → Bool)),
          ZOmega.mul (ZOmega.sumList (ms.map (fun m =>
            ZOmega.mul (signZ (vecIP m c)) (signZ (vecIP (linComb m u) x)))))
            (ZOmega.omegaPow (vecWeight x)) =
          ZOmega.sumList (ms.map (fun m =>
            ZOmega.mul (signZ (vecIP m c))
              (ZOmega.mul (signZ (vecIP (linComb m u) x)) (ZOmega.omegaPow (vecWeight x))))) := by
        intro ms
        induction ms with
        | nil => simp [ZOmega.sumList, ZOmega.zero_mul]
        | cons m ms ims =>
            simp only [List.map, ZOmega.sumList, ZOmega.right_distrib, ims, ZOmega.mul_assoc]
      exact hdist (allVecs d)
    rw [List.map_congr_left hsub, ZOmega.sumList_swap]
    congr 1
    apply List.map_congr_left
    intro m _
    rw [ZOmega.sumList_mul_left]
    rfl
  -- Apply `ZOmega.norm_sumList_cauchy_schwarz` to the RHS!
  have hcs := ZOmega.norm_sumList_cauchy_schwarz
    ((allVecs d).map (fun m => ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u))))
  rw [← hscale, ZOmega.norm_scaleInt] at hcs
  have hsum_le : ZOmega.sumNorm ((allVecs d).map (fun m =>
      ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u)))) ≤
      ((allVecs d).length : Int) * (3 : Int) ^ t := by
    have haux : ∀ ms : List (Fin d → Bool),
        ZOmega.sumNorm (ms.map (fun m => ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u)))) ≤
        (ms.length : Int) * (3 : Int) ^ t := by
      intro ms
      induction ms with
      | nil => simp [ZOmega.sumNorm]
      | cons m ms ims =>
          simp only [List.map, ZOmega.sumNorm, List.length]
          have hnm : ZOmega.norm (ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u))) ≤ (3 : Int) ^ t := by
            rw [ZOmega.norm_mul]
            have hsign : ZOmega.norm (signZ (vecIP m c)) = 1 := by
              cases vecIP m c <;> decide
            rw [hsign, Int.one_mul]
            exact omegaFourier_norm_le_pow3 t (linComb m u)
          have hlen_succ : ((ms.length + 1 : Nat) : Int) * (3 : Int) ^ t =
              (3 : Int) ^ t + (ms.length : Int) * (3 : Int) ^ t := by
            rw [Int.natCast_add, Int.add_mul]
            have h1 : ((1 : Nat) : Int) * (3 : Int) ^ t = (3 : Int) ^ t := Int.one_mul _
            rw [h1, Int.add_comm]
          omega
    exact haux (allVecs d)
  have hcast_pow : ((2 ^ d : Nat) : Int) = (2 : Int) ^ d := cast_pow2_int d
  have hlen_d : (((allVecs d).map (fun m =>
      ZOmega.mul (signZ (vecIP m c)) (omegaFourier t (linComb m u)))).length : Int) = (2 : Int) ^ d := by
    rw [List.length_map, allVecs_length, hcast_pow]
  have hlen_d' : ((allVecs d).length : Int) = (2 : Int) ^ d := by
    rw [allVecs_length, hcast_pow]
  rw [hlen_d] at hcs
  rw [hlen_d'] at hsum_le
  have h2d_pos : (0 : Int) < (2 : Int) ^ d := by
    rw [← hcast_pow]
    have : 0 < 2 ^ d := Nat.pow_pos (by omega)
    omega
  have hpos : (0 : Int) < (2 : Int) ^ d * (2 : Int) ^ d := Int.mul_pos h2d_pos h2d_pos
  have h2d_nn : (0 : Int) ≤ (2 : Int) ^ d := by omega
  have hcomb : (2 : Int) ^ d * (2 : Int) ^ d * ZOmega.norm S ≤
      (2 : Int) ^ d * (2 : Int) ^ d * (3 : Int) ^ t := by
    have hmul := Int.mul_le_mul_of_nonneg_left hsum_le h2d_nn
    rw [← Int.mul_assoc] at hmul
    omega
  exact Int.le_of_mul_le_mul_left hcomb hpos

/-- **EXACT MOD-3 AFFINE-AVOIDANCE THEOREM (`|H|^2 <= 4 * 3^t`, `4^(t - d) <= 4 * 3^t`):**
    If an affine subspace `H = {x : inAffine u c x = true}` omits at least one residue of
    `|x| mod 3`, then `|H|^2 <= 4 * 3^t` (giving `d >= t * log_2(2 / sqrt 3) - 1` whenever
    `|H| >= 2^(t - d)`, forcing `Omega(N / log^2 N)` nonlinear word operations on EVERY file
    of BOTH verdicts!). -/
theorem mod3_avoiding_affine_card_sq_le (t d : Nat)
    (u : Fin d → Fin t → Bool) (c : Fin d → Bool)
    (homit : (∀ x ∈ (allVecs t).filter (inAffine u c), vecWeight x % 3 ≠ 0) ∨
             (∀ x ∈ (allVecs t).filter (inAffine u c), vecWeight x % 3 ≠ 1) ∨
             (∀ x ∈ (allVecs t).filter (inAffine u c), vecWeight x % 3 ≠ 2)) :
    let H := (allVecs t).filter (inAffine u c)
    (H.length : Int) * (H.length : Int) ≤ 4 * (3 : Int) ^ t := by
  dsimp only
  let H := (allVecs t).filter (inAffine u c)
  let n0 : Int := ((H.filter (fun x => vecWeight x % 3 == 0)).length : Int)
  let n1 : Int := ((H.filter (fun x => vecWeight x % 3 == 1)).length : Int)
  let n2 : Int := ((H.filter (fun x => vecWeight x % 3 == 2)).length : Int)
  have hdecomp : ∀ xs : List (Fin t → Bool),
      ZOmega.sumList (xs.map (fun x => ZOmega.omegaPow (vecWeight x))) =
      ZOmega.add (ZOmega.scaleInt ((xs.filter (fun x => vecWeight x % 3 == 0)).length : Int) ZOmega.one)
        (ZOmega.add (ZOmega.scaleInt ((xs.filter (fun x => vecWeight x % 3 == 1)).length : Int) ZOmega.omega)
          (ZOmega.scaleInt ((xs.filter (fun x => vecWeight x % 3 == 2)).length : Int) ZOmega.omega2)) ∧
      (xs.length : Int) =
        ((xs.filter (fun x => vecWeight x % 3 == 0)).length : Int) +
        ((xs.filter (fun x => vecWeight x % 3 == 1)).length : Int) +
        ((xs.filter (fun x => vecWeight x % 3 == 2)).length : Int) := by
    intro xs
    induction xs with
    | nil => simp [ZOmega.sumList, ZOmega.scaleInt, ZOmega.add, ZOmega.zero]
    | cons x xs ih =>
        rcases ih with ⟨hs, hl⟩
        simp only [List.map, ZOmega.sumList, List.filter, hs]
        rw [ZOmega.omegaPow_mod3 (vecWeight x)]
        have hm : vecWeight x % 3 = 0 ∨ vecWeight x % 3 = 1 ∨ vecWeight x % 3 = 2 := by omega
        rcases hm with h | h | h
        · simp [h, ZOmega.scaleInt, ZOmega.add, ZOmega.one, ZOmega.omega, ZOmega.omega2]
          omega
        · simp [h, ZOmega.scaleInt, ZOmega.add, ZOmega.one, ZOmega.omega, ZOmega.omega2]
          omega
        · simp [h, ZOmega.scaleInt, ZOmega.add, ZOmega.one, ZOmega.omega, ZOmega.omega2]
          omega
  have ⟨hS, hL⟩ := hdecomp H
  have hzero_filt : ∀ (p : (Fin t → Bool) → Bool), (∀ x ∈ H, p x = false) →
      (H.filter p).length = 0 := by
    intro p hp
    have haux : ∀ xs : List (Fin t → Bool), (∀ x ∈ xs, p x = false) → (xs.filter p).length = 0 := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ixs =>
          intro hall
          simp only [List.filter, hall x List.mem_cons_self]
          exact ixs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    exact haux H hp
  have homit_n : n0 = 0 ∨ n1 = 0 ∨ n2 = 0 := by
    rcases homit with h0 | h1 | h2
    · left
      have hz := hzero_filt (fun x => vecWeight x % 3 == 0) (fun x hx => by
        dsimp only
        cases hc : (vecWeight x % 3 == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) (h0 x hx))
      simp [n0, hz]
    · right; left
      have hz := hzero_filt (fun x => vecWeight x % 3 == 1) (fun x hx => by
        dsimp only
        cases hc : (vecWeight x % 3 == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) (h1 x hx))
      simp [n1, hz]
    · right; right
      have hz := hzero_filt (fun x => vecWeight x % 3 == 2) (fun x hx => by
        dsimp only
        cases hc : (vecWeight x % 3 == 2)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) (h2 x hx))
      simp [n2, hz]
  have hlb := ZOmega.norm_mod3_omitted_lower_bound n0 n1 n2 homit_n
  rw [← hL, ← hS] at hlb
  have hub := affine_subspace_zomega_norm_le_pow3 t d u c
  change ZOmega.norm (ZOmega.sumList (H.map (fun x => ZOmega.omegaPow (vecWeight x)))) ≤ (3 : Int) ^ t at hub
  change (H.length : Int) * (H.length : Int) ≤ 4 * (3 : Int) ^ t
  omega

-- ============================================================================
-- Section 2: Standalone Two-Party Private-Prediction Handoffs & Exact
--            `p <= 9 * 2^(-m)` Rectangle + `3 * 2^(-m/2)` Disjoint Union Bound
-- ============================================================================

abbrev Policy := List Bool → Bool

structure Party where
  send : Policy
  predict : Policy

def localBit (alice turn : Bool) (party : Party) (past : List Bool) (err : Bool) : Bool :=
  if alice = turn then party.send past else xor (party.predict past) err

def trueBit (turn : Bool) (a b : Party) (past : List Bool) : Bool :=
  if turn then a.send past else b.send past

def predictedBit (turn : Bool) (a b : Party) (past : List Bool) : Bool :=
  if turn then b.predict past else a.predict past

theorem handoff_one_step (turn : Bool) (a b : Party) (past : List Bool) (err bit : Bool) :
    (localBit true turn a past err = bit ∧ localBit false turn b past err = bit) ↔
    (trueBit turn a b past = bit ∧ err = xor bit (predictedBit turn a b past)) := by
  cases turn <;> cases err <;> cases bit <;>
    cases ha : a.send past <;> cases hb : b.send past <;>
    cases hpa : a.predict past <;> cases hpb : b.predict past <;>
    simp [localBit, trueBit, predictedBit, ha, hb, hpa, hpb]

def localOK (who : Policy) (alice : Bool) (p : Party) (past : List Bool) :
    List Bool → List Bool → Prop
  | [], [] => True
  | err :: es, bit :: bs =>
      localBit alice (who past) p past err = bit ∧ localOK who alice p (bit :: past) es bs
  | _, _ => False

def trueOK (who : Policy) (a b : Party) (past : List Bool) :
    List Bool → List Bool → Prop
  | [], [] => True
  | err :: es, bit :: bs =>
      trueBit (who past) a b past = bit ∧ err = xor bit (predictedBit (who past) a b past) ∧
        trueOK who a b (bit :: past) es bs
  | _, _ => False

/-- Exact two-party independent private replay equivalence (supersedes `TwoPrivateHandoffPredictors`). -/
theorem joint_replay_iff (who : Policy) (a b : Party) (past es bs : List Bool) :
    (localOK who true a past es bs ∧ localOK who false b past es bs) ↔
      trueOK who a b past es bs := by
  induction es generalizing past bs with
  | nil => cases bs <;> simp [localOK, trueOK]
  | cons err es ih =>
      cases bs with
      | nil => simp [localOK, trueOK]
      | cons bit bs =>
          simp only [localOK, trueOK]
          have front := handoff_one_step (who past) a b past err bit
          have tail := ih (bit :: past) bs
          constructor
          · intro ⟨⟨hl, hls⟩, ⟨hr, hrs⟩⟩
            have both := front.mp ⟨hl, hr⟩
            exact ⟨both.1, both.2, tail.mp ⟨hls, hrs⟩⟩
          · intro ⟨actual, corr, rest⟩
            have both := front.mpr ⟨actual, corr⟩
            have suf := tail.mpr rest
            exact ⟨⟨both.1, suf.1⟩, ⟨both.2, suf.2⟩⟩

/-- Uniqueness of compatible transcript per private input for a fixed error pattern. -/
theorem one_transcript_per_private_input (who : Policy) (alice : Bool) (p : Party)
    (past es left right : List Bool)
    (h : localOK who alice p past es left) (h' : localOK who alice p past es right) :
    left = right := by
  induction es generalizing past left right with
  | nil =>
      cases left <;> cases right <;> simp_all [localOK]
  | cons err es ih =>
      cases left with
      | nil => simp [localOK] at h
      | cons x xs =>
          cases right with
          | nil => simp [localOK] at h'
          | cons y ys =>
              rcases h with ⟨hx, hxs⟩
              rcases h' with ⟨hy, hys⟩
              have eq : x = y := hx.symm.trans hy
              subst eq
              rw [ih (x :: past) xs ys hxs hys]

/-- Invertibility of `I`, `J(u, v) = (v, u ^^ v)`, and `I ^^ J` on `F_2^2`,
    plus `Maj(D_0, D_1, s)` core embedding & monotonicity. -/
def matJ (p : Bool × Bool) : Bool × Bool := (p.2, xor p.1 p.2)
def matIJ (p : Bool × Bool) : Bool × Bool := (xor p.1 p.2, p.1)
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem matJ_and_maj3_properties :
    (∀ p : Bool × Bool, matJ (matJ (matJ p)) = p) ∧
    (∀ p : Bool × Bool, matJ (matJ p) = matIJ p) ∧
    (∀ p : Bool × Bool, matIJ (matJ p) = p) ∧
    (∀ d0 d1 s : Bool, d0 ≠ d1 → maj3 d0 d1 s = s) ∧
    (∀ d0 d1 : Bool, maj3 d0 d1 false = false → d0 = false ∨ d1 = false) ∧
    (∀ d0 d1 : Bool, maj3 d0 d1 true = true → d0 = true ∨ d1 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, v⟩; cases u <;> cases v <;> decide
  · intro ⟨u, v⟩; cases u <;> cases v <;> decide
  · intro ⟨u, v⟩; cases u <;> cases v <;> decide
  · intro d0 d1 s hne; cases d0 <;> cases d1 <;> cases s <;> simp_all [maj3]
  · intro d0 d1 h; cases d0 <;> cases d1 <;> simp_all [maj3]
  · intro d0 d1 h; cases d0 <;> cases d1 <;> simp_all [maj3]

-- ============================================================================
-- Section 2b: Exact Lindsey/Chor-Goldreich `|A| * |D| <= 9 * 2^m` & Union Bound
-- ============================================================================

def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

theorem intSum_append (xs ys : List Int) : intSum (xs ++ ys) = intSum xs + intSum ys := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.cons_append, intSum, ih, Int.add_assoc]

theorem intSum_zero {α : Type} (xs : List α) : intSum (xs.map (fun _ => (0 : Int))) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [intSum, ih]

theorem intSum_add {α : Type} (f g : α → Int) (xs : List α) :
    intSum (xs.map (fun x => f x + g x)) = intSum (xs.map f) + intSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map, intSum, ih]; omega

theorem intSum_mul_left {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    intSum (xs.map (fun x => c * f x)) = c * intSum (xs.map f) := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.map, intSum, ih, Int.mul_add]

theorem intSum_swap {α β : Type} (f : α → β → Int) (xs : List α) (ys : List β) :
    intSum (xs.map (fun x => intSum (ys.map (fun y => f x y)))) =
    intSum (ys.map (fun y => intSum (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil => simp only [List.map, intSum]; symm; exact intSum_zero ys
  | cons x xs ih => simp only [List.map, intSum, ih]; rw [← intSum_add]

theorem intSum_le_of_le {α : Type} (f g : α → Int) (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) : intSum (xs.map f) ≤ intSum (xs.map g) := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      simp only [List.map, intSum]
      have h1 := hle x List.mem_cons_self
      have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
      omega

theorem intSum_const {α : Type} (c : Int) (xs : List α) :
    intSum (xs.map (fun _ => c)) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [intSum]
  | cons _ xs ih =>
      simp only [List.map, intSum, List.length, ih, Int.natCast_add, Int.add_mul, Int.one_mul]
      omega

/-- Exact integer Cauchy-Schwarz: `(intSum xs)^2 <= xs.length * sum(x^2)`. -/
theorem int_cauchy_schwarz :
    ∀ xs : List Int, intSum xs * intSum xs ≤ (xs.length : Int) * intSum (xs.map (fun x => x * x))
  | [] => by decide
  | x :: xs => by
      cases xs with
      | nil => simp [intSum]
      | cons y ys =>
          have ih := int_cauchy_schwarz (y :: ys)
          let k : Int := ((y :: ys).length : Int)
          let S : Int := intSum (y :: ys)
          let Q : Int := intSum ((y :: ys).map (fun z => z * z))
          have hk : 0 < k := by dsimp only [k]; simp
          -- Identity: `k * (x + S)^2 + (k * x - S)^2 = (k + 1) * (k * x^2 + S^2)`
          have hid : k * ((x + S) * (x + S)) + (k * x - S) * (k * x - S) =
              (k + 1) * (k * (x * x) + S * S) := by
            have h1 : (x + S) * (x + S) = x * x + 2 * (x * S) + S * S := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S x]; omega
            have h2 : (k * x - S) * (k * x - S) = k * k * (x * x) - 2 * k * (x * S) + S * S := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have p1 : k * x * (k * x) = k * k * (x * x) := by
                rw [Int.mul_assoc k x (k * x), Int.mul_left_comm x k x, ← Int.mul_assoc k k]
              have p2 : k * x * S = k * (x * S) := Int.mul_assoc k x S
              have p3 : S * (k * x) = k * (x * S) := by rw [Int.mul_comm S (k * x), p2]
              have p4 : 2 * k * (x * S) = 2 * (k * (x * S)) := Int.mul_assoc 2 k (x * S)
              rw [p1, p2, p3, p4]; omega
            rw [h1, h2, Int.mul_add k, Int.mul_add k, Int.mul_left_comm k 2 (x * S),
                ← Int.mul_assoc 2 k (x * S), Int.add_mul k 1, Int.one_mul, Int.mul_add k,
                ← Int.mul_assoc k k]
            omega
          have hnn : 0 ≤ (k * x - S) * (k * x - S) := int_sq_nonneg _
          have h1 : k * ((x + S) * (x + S)) ≤ (k + 1) * (k * (x * x) + S * S) := by omega
          have ih' : S * S ≤ k * Q := ih
          have h2 : (k + 1) * (k * (x * x) + S * S) ≤ (k + 1) * (k * (x * x) + k * Q) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h3 : (k + 1) * (k * (x * x) + k * Q) = k * ((k + 1) * (x * x + Q)) := by
            rw [← Int.mul_add k, Int.mul_left_comm (k + 1) k]
          have h4 : k * ((x + S) * (x + S)) ≤ k * ((k + 1) * (x * x + Q)) := by omega
          have hcancel := Int.le_of_mul_le_mul_left h4 hk
          simp only [List.map, intSum, List.length]
          have hk1 : ((ys.length + 1 + 1 : Nat) : Int) = k + 1 := by
            dsimp only [k]; simp
          rw [hk1]
          exact hcancel

def signInt (b : Bool) : Int := if b then -1 else 1

theorem signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> decide

def isZeroVec : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => true
  | _ + 1, u => (!u 0) && isZeroVec (fun i => u i.succ)

theorem isZeroVec_iff : ∀ {m : Nat} (u : Fin m → Bool),
    isZeroVec u = true ↔ (∀ i : Fin m, u i = false)
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, u => by
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true', isZeroVec_iff]
      constructor
      · intro ⟨h0, ht⟩ i
        exact Fin.cases h0 ht i
      · intro hall
        exact ⟨hall 0, fun i => hall i.succ⟩

/-- Exact binary-inner-product orthogonality:
    `sum_{x in {0,1}^m} (-1)^<x, u> = if u = 0 then 2^m else 0`! -/
theorem bip_orthogonality :
    ∀ (m : Nat) (u : Fin m → Bool),
      intSum ((allVecs m).map (fun x => signInt (vecIP x u))) =
      if isZeroVec u then (2 : Int) ^ m else 0
  | 0, _ => by simp [allVecs, vecIP, signInt, intSum, isZeroVec]
  | m + 1, u => by
      simp only [allVecs, List.map_append, intSum_append, List.map_map]
      let ut : Fin m → Bool := fun i => u i.succ
      have h0 : ∀ x : Fin m → Bool,
          ((fun y => signInt (vecIP y u)) ∘ consVec false) x = signInt (vecIP x ut) := by
        intro x; simp [Function.comp_apply, vecIP, consVec, ut]
      have h1 : ∀ x : Fin m → Bool,
          ((fun y => signInt (vecIP y u)) ∘ consVec true) x = signInt (u 0) * signInt (vecIP x ut) := by
        intro x
        simp only [Function.comp_apply]
        have hip : vecIP (consVec true x) u = xor (u 0) (vecIP x ut) := by
          simp [vecIP, consVec, ut]
        rw [hip, signInt_xor]
      rw [List.map_congr_left (fun x _ => h0 x), List.map_congr_left (fun x _ => h1 x),
          intSum_mul_left, bip_orthogonality m ut]
      have hiz : isZeroVec u = ((!u 0) && isZeroVec ut) := rfl
      rw [hiz]
      cases u 0
      · simp only [Bool.not_false, Bool.true_and, signInt, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
        cases isZeroVec ut
        · simp
        · simp only [↓reduceIte]
          rw [Int.pow_succ]; omega
      · simp [signInt]; omega

/-- **EXACT LINDSEY / CHOR-GOLDREICH BILINEAR BOUND:**
    For ANY linear injection `M : (Fin m → Bool) → (Fin m → Bool)` (`M y1 = M y2 → y1 = y2`),
    ANY `A, D ⊆ {0, 1}^m` (with `D.Nodup`), and ANY offset `c : Bool`,
    `(sum_{x in A, y in D} (-1)^(c ^^ <x, M y>))^2 <= |A| * 2^m * |D|`! -/
theorem lindsey_linear_bijection_bound (m : Nat)
    (M : (Fin m → Bool) → (Fin m → Bool)) (hM_inj : ∀ y1 y2, M y1 = M y2 → y1 = y2)
    (c : Bool) (A D : List (Fin m → Bool)) (hA_nd : A.Nodup) (hD_nd : D.Nodup)
    (hA_sub : ∀ x ∈ A, x ∈ allVecs m) :
    let S := intSum (A.map (fun x => intSum (D.map (fun y => signInt (xor c (vecIP x (M y)))))))
    S * S ≤ (A.length : Int) * (2 : Int) ^ m * (D.length : Int) := by
  dsimp only
  let r : (Fin m → Bool) → Int := fun x => intSum (D.map (fun y => signInt (vecIP x (M y))))
  have hc_pull : intSum (A.map (fun x => intSum (D.map (fun y => signInt (xor c (vecIP x (M y))))))) =
      signInt c * intSum (A.map r) := by
    rw [← intSum_mul_left]
    congr 1
    apply List.map_congr_left
    intro x _
    dsimp only [r]
    rw [← intSum_mul_left]
    congr 1
    apply List.map_congr_left
    intro y _
    exact signInt_xor c (vecIP x (M y))
  rw [hc_pull]
  have hsign_sq : (signInt c * intSum (A.map r)) * (signInt c * intSum (A.map r)) =
      intSum (A.map r) * intSum (A.map r) := by
    cases c
    · simp [signInt]
    · simp only [signInt, ↓reduceIte, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.neg_neg]
  rw [hsign_sq]
  have hcs := int_cauchy_schwarz (A.map r)
  rw [List.length_map, List.map_map] at hcs
  have hsub_sum : ∀ (xs ys : List (Fin m → Bool)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      intSum (xs.map (fun x => r x * r x)) ≤ intSum (ys.map (fun x => r x * r x)) := by
    intro xs
    induction xs with
    | nil =>
        intro ys _ _
        simp only [List.map, intSum]
        have hnn : ∀ zs : List (Fin m → Bool), 0 ≤ intSum (zs.map (fun z => r z * r z)) := by
          intro zs
          induction zs with
          | nil => exact Int.le_refl 0
          | cons z zs izs =>
              simp only [List.map, intSum]
              have hsq : 0 ≤ r z * r z := int_sq_nonneg (r z)
              omega
        exact hnn ys
    | cons x xs ih =>
        intro ys hnd hsub
        have ⟨hnx, hnd'⟩ := List.nodup_cons.mp hnd
        have hx_in : x ∈ ys := hsub x List.mem_cons_self
        have ⟨pfx, sfx, hys⟩ := List.append_of_mem hx_in
        subst hys
        have hsub' : ∀ z ∈ xs, z ∈ pfx ++ sfx := by
          intro z hz
          have hzm := hsub z (List.mem_cons_of_mem x hz)
          rw [List.mem_append, List.mem_cons] at hzm
          rw [List.mem_append]
          rcases hzm with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd hz hnx
          · exact Or.inr h2
        have ih' := ih (pfx ++ sfx) hnd' hsub'
        simp only [List.map_append, List.map, intSum_append, intSum] at ih' ⊢
        omega
  have hA_le_all := hsub_sum A (allVecs m) hA_nd hA_sub
  have hall_eq : intSum ((allVecs m).map (fun x => r x * r x)) = (2 : Int) ^ m * (D.length : Int) := by
    have hexp : ∀ x : Fin m → Bool,
        r x * r x = intSum (D.map (fun y1 => intSum (D.map (fun y2 =>
          signInt (vecIP x (vecXor (M y1) (M y2))))))) := by
      intro x
      dsimp only [r]
      have h1 : ∀ (ys : List (Fin m → Bool)),
          intSum (ys.map (fun y1 => signInt (vecIP x (M y1)))) *
          intSum (D.map (fun y2 => signInt (vecIP x (M y2)))) =
          intSum (ys.map (fun y1 => intSum (D.map (fun y2 =>
            signInt (vecIP x (vecXor (M y1) (M y2))))))) := by
        intro ys
        induction ys with
        | nil => simp [intSum]
        | cons y1 ys iys =>
            simp only [List.map, intSum, Int.add_mul, iys]
            congr 1
            rw [← intSum_mul_left]
            congr 1
            apply List.map_congr_left
            intro y2 _
            rw [vecIP_xor_right, signInt_xor]
      exact h1 D
    rw [List.map_congr_left (fun x _ => hexp x), intSum_swap]
    have hinner : ∀ y1 ∈ D,
        intSum ((allVecs m).map (fun x => intSum (D.map (fun y2 =>
          signInt (vecIP x (vecXor (M y1) (M y2))))))) = (2 : Int) ^ m := by
      intro y1 hy1
      rw [intSum_swap]
      have hsingle : ∀ (xs : List (Fin m → Bool)), xs.Nodup → y1 ∈ xs →
          intSum (xs.map (fun y2 =>
            intSum ((allVecs m).map (fun x => signInt (vecIP x (vecXor (M y1) (M y2))))))) =
          (2 : Int) ^ m := by
        intro xs
        induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons z zs ih =>
            intro hnd hm
            have ⟨hnz, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.map, intSum]
            by_cases hzy : z = y1
            · subst hzy
              rw [bip_orthogonality]
              have hz : isZeroVec (vecXor (M z) (M z)) = true :=
                (isZeroVec_iff _).mpr (fun i => by simp [vecXor])
              rw [hz, if_pos rfl]
              have hrest0 : intSum (zs.map (fun y2 =>
                  intSum ((allVecs m).map (fun x => signInt (vecIP x (vecXor (M z) (M y2))))))) = 0 := by
                have hcon : ∀ y2 ∈ zs,
                    intSum ((allVecs m).map (fun x => signInt (vecIP x (vecXor (M z) (M y2))))) = 0 := by
                  intro y2 hy2
                  rw [bip_orthogonality]
                  have hne : M z ≠ M y2 := fun hm' => hnz ((hM_inj z y2 hm') ▸ hy2)
                  have hnz' : isZeroVec (vecXor (M z) (M y2)) = false := by
                    cases h : isZeroVec (vecXor (M z) (M y2))
                    · rfl
                    · exfalso; apply hne; funext i
                      have hi := (isZeroVec_iff _).mp h i
                      simp only [vecXor] at hi
                      cases h1 : M z i <;> cases h2 : M y2 i <;> simp_all
                  rw [hnz', if_neg Bool.false_ne_true]
                rw [List.map_congr_left hcon, intSum_zero]
              rw [hrest0, Int.add_zero]
            · rw [bip_orthogonality]
              have hne : M y1 ≠ M z := fun hm' => hzy (hM_inj y1 z hm').symm
              have hnz' : isZeroVec (vecXor (M y1) (M z)) = false := by
                cases h : isZeroVec (vecXor (M y1) (M z))
                · rfl
                · exfalso; apply hne; funext i
                  have hi := (isZeroVec_iff _).mp h i
                  simp only [vecXor] at hi
                  cases h1 : M y1 i <;> cases h2 : M z i <;> simp_all
              rw [hnz', if_neg Bool.false_ne_true, Int.zero_add]
              cases hm with
              | head => exact absurd rfl hzy
              | tail _ hmz => exact ih hnd' hmz
      exact hsingle D hD_nd hy1
    rw [List.map_congr_left hinner, intSum_const, Int.mul_comm]
  have hA_nn : (0 : Int) ≤ (A.length : Int) := Int.ofNat_zero_le _
  have hstep : (A.length : Int) * intSum (A.map (fun x => r x * r x)) ≤
      (A.length : Int) * ((2 : Int) ^ m * (D.length : Int)) := by
    rw [← hall_eq]
    exact Int.mul_le_mul_of_nonneg_left hA_le_all hA_nn
  have hcomp : ((fun z => z * z) ∘ r) = (fun x => r x * r x) := rfl
  rw [hcomp] at hcs
  rw [Int.mul_assoc]
  omega

theorem pointwise_avoid_quad (a0 a1 d0 d1 : Bool) (h : ¬(d0 = a0 ∧ d1 = a1)) :
    (1 : Int) + signInt a0 * signInt d0 + signInt a1 * signInt d1 +
      (signInt a0 * signInt a1) * signInt (xor d0 d1) = 0 := by
  cases a0 <;> cases a1 <;> cases d0 <;> cases d1 <;> simp_all [signInt]

/-- **EXACT MONOCHROMATIC RECTANGLE BOUND `|A| * |D| <= 9 * 2^m` (`p <= 9 * 2^(-m)`):**
    For BOTH verdicts of `Maj(D_0, D_1, s)` (avoiding `(1, 1)` on 0-rectangles or `(0, 0)` on
    1-rectangles) and ALL offsets `(c0, c1)`, if `M0, M1, M0 ^^ M1` are all linear injections
    on `F_2^m`, then EVERY monochromatic rectangle `A × D` satisfies `|A| * |D| <= 9 * 2^m`! -/
theorem monochromatic_maj_rectangle_bound (m : Nat)
    (M0 M1 : (Fin m → Bool) → (Fin m → Bool))
    (h0_inj : ∀ y1 y2, M0 y1 = M0 y2 → y1 = y2)
    (h1_inj : ∀ y1 y2, M1 y1 = M1 y2 → y1 = y2)
    (h01_inj : ∀ y1 y2, vecXor (M0 y1) (M1 y1) = vecXor (M0 y2) (M1 y2) → y1 = y2)
    (c0 c1 a0 a1 : Bool) (A D : List (Fin m → Bool))
    (hA_nd : A.Nodup) (hD_nd : D.Nodup) (hA_sub : ∀ x ∈ A, x ∈ allVecs m)
    (havoid : ∀ x ∈ A, ∀ y ∈ D,
      ¬(xor c0 (vecIP x (M0 y)) = a0 ∧ xor c1 (vecIP x (M1 y)) = a1)) :
    A.length * D.length ≤ 9 * 2 ^ m := by
  let S0 := intSum (A.map (fun x => intSum (D.map (fun y => signInt (xor c0 (vecIP x (M0 y)))))))
  let S1 := intSum (A.map (fun x => intSum (D.map (fun y => signInt (xor c1 (vecIP x (M1 y)))))))
  let S01 := intSum (A.map (fun x => intSum (D.map (fun y =>
    signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y))))))))
  let s0 := signInt a0
  let s1 := signInt a1
  have hpt : ∀ x ∈ A, ∀ y ∈ D,
      (1 : Int) + s0 * signInt (xor c0 (vecIP x (M0 y))) +
      s1 * signInt (xor c1 (vecIP x (M1 y))) +
      (s0 * s1) * signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))) = 0 := by
    intro x hx y hy
    have hxor_eq : xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y))) =
        xor (xor c0 (vecIP x (M0 y))) (xor c1 (vecIP x (M1 y))) := by
      rw [vecIP_xor_right]
      cases c0 <;> cases c1 <;> cases vecIP x (M0 y) <;> cases vecIP x (M1 y) <;> rfl
    rw [hxor_eq]
    exact pointwise_avoid_quad a0 a1 (xor c0 (vecIP x (M0 y))) (xor c1 (vecIP x (M1 y))) (havoid x hx y hy)
  -- Sum the pointwise identity over `A × D` -> `|A| * |D| + s0 * S0 + s1 * S1 + s0 * s1 * S01 = 0`!
  have hsum0 : (A.length : Int) * (D.length : Int) + s0 * S0 + s1 * S1 + (s0 * s1) * S01 = 0 := by
    have hzero : intSum (A.map (fun x => intSum (D.map (fun y =>
        (1 : Int) + s0 * signInt (xor c0 (vecIP x (M0 y))) +
        s1 * signInt (xor c1 (vecIP x (M1 y))) +
        (s0 * s1) * signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))))))) = 0 := by
      have h1 : ∀ x ∈ A,
          intSum (D.map (fun y =>
            (1 : Int) + s0 * signInt (xor c0 (vecIP x (M0 y))) +
            s1 * signInt (xor c1 (vecIP x (M1 y))) +
            (s0 * s1) * signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))))) = 0 := by
        intro x hx
        rw [List.map_congr_left (fun y hy => hpt x hx y hy), intSum_zero]
      rw [List.map_congr_left h1, intSum_zero]
    have hsplit : intSum (A.map (fun x => intSum (D.map (fun y =>
        (1 : Int) + s0 * signInt (xor c0 (vecIP x (M0 y))) +
        s1 * signInt (xor c1 (vecIP x (M1 y))) +
        (s0 * s1) * signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))))))) =
        (A.length : Int) * (D.length : Int) + s0 * S0 + s1 * S1 + (s0 * s1) * S01 := by
      have hinner : ∀ x : Fin m → Bool,
          intSum (D.map (fun y =>
            (1 : Int) + s0 * signInt (xor c0 (vecIP x (M0 y))) +
            s1 * signInt (xor c1 (vecIP x (M1 y))) +
            (s0 * s1) * signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))))) =
          (D.length : Int) +
          s0 * intSum (D.map (fun y => signInt (xor c0 (vecIP x (M0 y))))) +
          s1 * intSum (D.map (fun y => signInt (xor c1 (vecIP x (M1 y))))) +
          (s0 * s1) * intSum (D.map (fun y => signInt (xor (xor c0 c1) (vecIP x (vecXor (M0 y) (M1 y)))))) := by
        intro x
        rw [intSum_add, intSum_add, intSum_add, intSum_const, Int.mul_one,
            intSum_mul_left, intSum_mul_left, intSum_mul_left]
      rw [List.map_congr_left (fun x _ => hinner x), intSum_add, intSum_add, intSum_add,
          intSum_const, intSum_mul_left, intSum_mul_left, intSum_mul_left]
    rw [hsplit] at hzero
    exact hzero
  -- Three-term Cauchy-Schwarz: `(u + v + w)^2 <= 3 * (u^2 + v^2 + w^2)`
  have hcs3 : ∀ u v w : Int, (u + v + w) * (u + v + w) ≤ 3 * (u * u + v * v + w * w) := by
    intro u v w
    have h1 : (u + v + w) * (u + v + w) =
        u * u + v * v + w * w + 2 * (u * v) + 2 * (v * w) + 2 * (u * w) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_comm v u, Int.mul_comm w u, Int.mul_comm w v]
      omega
    have h2 : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    have h3 : (v - w) * (v - w) = v * v - 2 * (v * w) + w * w := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm w v]; omega
    have h4 : (w - u) * (w - u) = w * w - 2 * (u * w) + u * u := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm w u]; omega
    have hn1 := int_sq_nonneg (u - v)
    have hn2 := int_sq_nonneg (v - w)
    have hn3 := int_sq_nonneg (w - u)
    omega
  have hAD_eq : (A.length : Int) * (D.length : Int) = -(s0 * S0 + s1 * S1 + (s0 * s1) * S01) := by omega
  have hsq_AD : ((A.length : Int) * (D.length : Int)) * ((A.length : Int) * (D.length : Int)) ≤
      3 * (S0 * S0 + S1 * S1 + S01 * S01) := by
    rw [hAD_eq, Int.neg_mul_neg]
    have h3 := hcs3 (s0 * S0) (s1 * S1) ((s0 * s1) * S01)
    have hs_sq : ∀ (b : Bool) (z : Int), (signInt b * z) * (signInt b * z) = z * z := by
      intro b z
      cases b
      · simp [signInt]
      · simp only [signInt, ↓reduceIte, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.neg_neg]
    have hs0 : (s0 * S0) * (s0 * S0) = S0 * S0 := hs_sq a0 S0
    have hs1 : (s1 * S1) * (s1 * S1) = S1 * S1 := hs_sq a1 S1
    have hs01 : ((s0 * s1) * S01) * ((s0 * s1) * S01) = S01 * S01 := by
      dsimp only [s0, s1]
      rw [← signInt_xor]
      exact hs_sq (xor a0 a1) S01
    rw [hs0, hs1, hs01] at h3
    exact h3
  have hb0 : S0 * S0 ≤ (A.length : Int) * (2 : Int) ^ m * (D.length : Int) :=
    lindsey_linear_bijection_bound m M0 h0_inj c0 A D hA_nd hD_nd hA_sub
  have hb1 : S1 * S1 ≤ (A.length : Int) * (2 : Int) ^ m * (D.length : Int) :=
    lindsey_linear_bijection_bound m M1 h1_inj c1 A D hA_nd hD_nd hA_sub
  have hb01 : S01 * S01 ≤ (A.length : Int) * (2 : Int) ^ m * (D.length : Int) :=
    lindsey_linear_bijection_bound m (fun y => vecXor (M0 y) (M1 y)) h01_inj (xor c0 c1)
      A D hA_nd hD_nd hA_sub
  have htot : ((A.length : Int) * (D.length : Int)) * ((A.length : Int) * (D.length : Int)) ≤
      (9 * (2 : Int) ^ m) * ((A.length : Int) * (D.length : Int)) := by
    have hrew : (9 * (2 : Int) ^ m) * ((A.length : Int) * (D.length : Int)) =
        9 * ((A.length : Int) * (2 : Int) ^ m * (D.length : Int)) := by
      rw [Int.mul_assoc 9 ((2 : Int) ^ m), Int.mul_left_comm ((2 : Int) ^ m) (A.length : Int),
          ← Int.mul_assoc (A.length : Int) ((2 : Int) ^ m) (D.length : Int)]
    omega
  by_cases hz : A.length * D.length = 0
  · omega
  · have hpos : (0 : Int) < (A.length : Int) * (D.length : Int) := by
      rw [← Int.natCast_mul]
      omega
    have hle := Int.le_of_mul_le_mul_right htot hpos
    have hnat : ((A.length * D.length : Nat) : Int) ≤ ((9 * 2 ^ m : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, cast_pow2_int]
      exact hle
    exact Int.ofNat_le.mp hnat

/-- **EXACT SQUARE-ROOT-FREE `Nat` DISJOINT-RECTANGLE UNION BOUND (`sum u_pi v_pi <= 3 * 2^(-m/2)`):**
    For ANY finite family of rectangles `(a_i, b_i)` each satisfying `a_i * b_i <= M`
    (here `M = 9 * 2^m`), we have `(sum_i a_i * b_i)^2 <= M * (sum_i a_i) * (sum_i b_i)`!
    With pairwise disjoint row sets (`sum a_i <= 2^m`) and column sets (`sum b_i <= 2^m`),
    this immediately yields `(sum_pi |A_pi| * |D_pi|)^2 <= 9 * 2^(3 * m)`! -/
def sumProd : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest => a * b + sumProd rest

def sumFst : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => a + sumFst rest

def sumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => b + sumSnd rest

theorem am_gm_cross_pair (M a1 b1 a2 b2 : Nat) (h1 : a1 * b1 ≤ M) (h2 : a2 * b2 ≤ M) :
    2 * (a1 * b1) * (a2 * b2) ≤ M * (a1 * b2 + a2 * b1) := by
  -- Prove by squaring both sides (`x <= y` iff `x^2 <= y^2` on `Nat`)!
  have hsq : (2 * (a1 * b1) * (a2 * b2)) * (2 * (a1 * b1) * (a2 * b2)) ≤
      (M * (a1 * b2 + a2 * b1)) * (M * (a1 * b2 + a2 * b1)) := by
    have hamgm : 4 * ((a1 * b2) * (a2 * b1)) ≤ (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) := by
      have hgen : ∀ x y : Nat, 4 * (x * y) ≤ (x + y) * (x + y) := by
        intro x y
        have hle : ∀ u v : Nat, u ≤ v → 4 * (u * v) ≤ (u + v) * (u + v) := by
          intro u v huv
          let d := v - u
          have hv : v = u + d := (Nat.add_sub_of_le huv).symm
          rw [hv, Nat.mul_add, Nat.mul_add]
          have h2u : u + (u + d) = 2 * u + d := by omega
          rw [h2u, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have p1 : 2 * u * (2 * u) = 4 * (u * u) := by
            rw [Nat.mul_assoc 2 u (2 * u), Nat.mul_left_comm u 2 u, ← Nat.mul_assoc 2 2]
          have p2 : 2 * u * d + d * (2 * u) = 4 * (u * d) := by
            rw [Nat.mul_comm d (2 * u), Nat.mul_assoc 2 u d]; omega
          omega
        by_cases h : x ≤ y
        · exact hle x y h
        · rw [Nat.mul_comm x y, Nat.add_comm x y]; exact hle y x (by omega)
      exact hgen (a1 * b2) (a2 * b1)
    have hrearr : (a1 * b2) * (a2 * b1) = (a1 * b1) * (a2 * b2) := by
      rw [Nat.mul_assoc a1 b2 (a2 * b1), Nat.mul_left_comm b2 a2 b1, Nat.mul_comm b2 b1,
          Nat.mul_left_comm a2 b1 b2, ← Nat.mul_assoc a1 b1]
    rw [hrearr] at hamgm
    have hM2 : (a1 * b1) * (a2 * b2) ≤ M * M := Nat.mul_le_mul h1 h2
    have h1' : 4 * ((a1 * b1) * (a2 * b2)) * ((a1 * b1) * (a2 * b2)) ≤
        (M * M) * (4 * ((a1 * b1) * (a2 * b2))) := by
      rw [Nat.mul_comm (M * M)]
      exact Nat.mul_le_mul_left _ hM2
    have h2' : (M * M) * (4 * ((a1 * b1) * (a2 * b2))) ≤
        (M * M) * ((a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1)) :=
      Nat.mul_le_mul_left (M * M) hamgm
    have hL : (2 * (a1 * b1) * (a2 * b2)) * (2 * (a1 * b1) * (a2 * b2)) =
        4 * ((a1 * b1) * (a2 * b2)) * ((a1 * b1) * (a2 * b2)) := by
      let P := (a1 * b1) * (a2 * b2)
      have ha : 2 * (a1 * b1) * (a2 * b2) = 2 * P := Nat.mul_assoc 2 (a1 * b1) (a2 * b2)
      rw [ha]
      change (2 * P) * (2 * P) = 4 * P * P
      rw [Nat.mul_assoc 2 P (2 * P), Nat.mul_left_comm P 2 P, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc 4 P P]
    have hR : (M * (a1 * b2 + a2 * b1)) * (M * (a1 * b2 + a2 * b1)) =
        (M * M) * ((a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1)) := by
      let Q := a1 * b2 + a2 * b1
      change (M * Q) * (M * Q) = (M * M) * (Q * Q)
      rw [Nat.mul_assoc M Q (M * Q), Nat.mul_left_comm Q M Q, ← Nat.mul_assoc M M]
    rw [hL, hR]
    exact Nat.le_trans h1' h2'
  by_cases hle : 2 * (a1 * b1) * (a2 * b2) ≤ M * (a1 * b2 + a2 * b1)
  · exact hle
  · have hlt : M * (a1 * b2 + a2 * b1) < 2 * (a1 * b1) * (a2 * b2) := by omega
    have hlt2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

theorem disjoint_rectangles_union_bound (M : Nat) :
    ∀ rs : List (Nat × Nat), (∀ p ∈ rs, p.1 * p.2 ≤ M) →
      sumProd rs * sumProd rs ≤ M * sumFst rs * sumSnd rs
  | [], _ => Nat.le_refl 0
  | (a, b) :: rest, hall => by
      have hab : a * b ≤ M := hall (a, b) List.mem_cons_self
      have hrest : ∀ p ∈ rest, p.1 * p.2 ≤ M := fun p hp => hall p (List.mem_cons_of_mem (a, b) hp)
      have ih := disjoint_rectangles_union_bound M rest hrest
      -- Cross-term bound: `2 * (a * b) * sumProd rest <= M * (a * sumSnd rest + b * sumFst rest)`
      have hcross : ∀ xs : List (Nat × Nat), (∀ p ∈ xs, p.1 * p.2 ≤ M) →
          2 * (a * b) * sumProd xs ≤ M * (a * sumSnd xs + b * sumFst xs) := by
        intro xs
        induction xs with
        | nil => intro _; simp [sumProd, sumFst, sumSnd]
        | cons p xs ixs =>
            intro hxs
            rcases p with ⟨a2, b2⟩
            have hp : a2 * b2 ≤ M := hxs (a2, b2) List.mem_cons_self
            have hxs' : ∀ q ∈ xs, q.1 * q.2 ≤ M := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
            have h1 := am_gm_cross_pair M a b a2 b2 hab hp
            have h2 := ixs hxs'
            simp only [sumProd, sumFst, sumSnd]
            rw [Nat.mul_add (2 * (a * b)), Nat.mul_add a, Nat.mul_add b,
                Nat.mul_add M (a * b2 + a * sumSnd xs), Nat.mul_add M (a * b2),
                Nat.mul_add M (b * a2)]
            rw [Nat.mul_add M (a * b2) (a2 * b)] at h1
            rw [Nat.mul_add M (a * sumSnd xs) (b * sumFst xs)] at h2
            have hcomm : b * a2 = a2 * b := Nat.mul_comm b a2
            rw [hcomm]
            omega
      have hc := hcross rest hrest
      have hdiag : (a * b) * (a * b) ≤ M * (a * b) := Nat.mul_le_mul_right (a * b) hab
      simp only [sumProd, sumFst, sumSnd]
      have hL : (a * b + sumProd rest) * (a * b + sumProd rest) =
          (a * b) * (a * b) + 2 * (a * b) * sumProd rest + sumProd rest * sumProd rest := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumProd rest) (a * b),
            Nat.mul_assoc 2 (a * b)]
        omega
      have hR : M * (a + sumFst rest) * (b + sumSnd rest) =
          M * (a * b) + M * (a * sumSnd rest + b * sumFst rest) + M * sumFst rest * sumSnd rest := by
        rw [Nat.mul_add M a (sumFst rest), Nat.add_mul, Nat.mul_add (M * a),
            Nat.mul_add (M * sumFst rest), Nat.mul_add M (a * sumSnd rest) (b * sumFst rest),
            Nat.mul_assoc M a b, Nat.mul_assoc M a (sumSnd rest),
            Nat.mul_assoc M (sumFst rest) b, Nat.mul_comm (sumFst rest) b]
        omega
      rw [hL, hR]
      omega

/-- Exact combined corollary for `M = 9 * 2^m`, `sumFst <= 2^m`, `sumSnd <= 2^m`:
    `(sum_pi |A_pi| * |D_pi|)^2 <= 9 * 2^(3 * m)` (i.e., `sum u_pi v_pi <= 3 * 2^(-m/2)`!). -/
theorem private_handoff_total_mass_bound (m : Nat) (rs : List (Nat × Nat))
    (hrect : ∀ p ∈ rs, p.1 * p.2 ≤ 9 * 2 ^ m)
    (hrow : sumFst rs ≤ 2 ^ m) (hcol : sumSnd rs ≤ 2 ^ m) :
    sumProd rs * sumProd rs ≤ 9 * 2 ^ (3 * m) := by
  have hu := disjoint_rectangles_union_bound (9 * 2 ^ m) rs hrect
  have h1 : 9 * 2 ^ m * sumFst rs ≤ 9 * 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ hrow
  have h2 : 9 * 2 ^ m * sumFst rs * sumSnd rs ≤ 9 * 2 ^ m * 2 ^ m * 2 ^ m :=
    Nat.mul_le_mul h1 hcol
  have hpow : 9 * 2 ^ m * 2 ^ m * 2 ^ m = 9 * 2 ^ (3 * m) := by
    rw [Nat.mul_assoc 9 (2 ^ m) (2 ^ m), Nat.mul_assoc 9 (2 ^ m * 2 ^ m) (2 ^ m),
        ← Nat.pow_add, ← Nat.pow_add]
    have hexp : m + m + m = 3 * m := by omega
    rw [hexp]
  omega

end NonlinearGuardedAndHandoffs
