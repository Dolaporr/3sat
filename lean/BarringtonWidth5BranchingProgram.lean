/-!
# Barrington's Theorem (STOC 1986 / JCSS 1989): `NC^1 ⊆ BP_5`
# Every Depth-`d` Boolean Formula Compiles Into a Width-`5` Permutation Branching Program of Length `≤ 4^d`!

**Wave 19 Launch — Batch 126 (Moonshot #1: Constant-Width Branching Programs & `NC^1 ⊆ L`).**

100% constructive, self-contained pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib,
ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings!).

## Main Machine-Verified Theorems

1. **Part I — Symmetric Group `S_5` on `Fin 5` (`Section 1`):**
   - Defines `Perm5` as an eagerly tabulated bijection on `Fin 5` (`f0..f4`, `g0..g4` with
     `left_inv`, `right_inv` — preventing nested closure blowup during recursive compilation),
     identity `id5`, composition `mul5`, inverse `inv5`, and commutator `comm5 a b = a * b * a⁻¹ * b⁻¹`.
   - Proves exact group axioms: `mul5_assoc`, `id5_mul5`, `mul5_id5`, `mul5_inv5`, `inv5_mul5`,
     `comm5_id_left`, `comm5_id_right`, and `comm5_conj` (`[γaγ⁻¹, γbγ⁻¹] = γ[a, b]γ⁻¹`).

2. **Part II — Explicit 5-Cycle Commutator & Universal Conjugacy in `S_5` (`Section 2`):**
   - Defines `isFiveCycle (σ : Perm5) : Bool` (orbit `0, σ(0), σ²(0), σ³(0), σ⁴(0)` has period 5
     and all 5 elements pairwise distinct).
   - Exhibits explicit 5-cycles `cycA = (0 1 2 3 4)`, `cycB = (0 1 4 2 3)`, and exact commutator
     `cycC = (0 4 2 1 3) = comm5 cycA cycB` (`cycC_eq_comm` verified by kernel `decide`).
   - **Constructive Universal Conjugacy (`conjPerm_conj_eq`):**
     For ANY two 5-cycles `σ, τ` in `S_5`, constructs an explicit conjugator `γ = conjPerm σ τ`
     (`γ(σ^k(0)) := τ^k(0)`) and proves **`γ * σ * γ⁻¹ = τ`**!
   - **Barrington Commutator Factorization (`comm5_factorA_factorB`):**
     For EVERY 5-cycle `σ : Perm5`, constructs explicit 5-cycles `factorA σ, factorB σ` with
     **`comm5 (factorA σ) (factorB σ) = σ`**!

3. **Part III — Width-5 Permutation Branching Programs & Exact Formula Compilation (`Section 3`):**
   - Defines `Instr5` (`var : Nat`, `perm0 perm1 : Perm5`), `BP5 := List Instr5`, and
     `evalBP5 : BP5 → (Nat → Bool) → Perm5` (`evalBP5_append`).
   - Defines `leftMulBP5 τ P` (merges a constant left-factor `τ` into the first instruction so
     negation adds **ZERO** instructions!) and recursive `compileBP5 φ σ hσ : BP5` for all
     Boolean formulas over `{var, not, and, or}` (handling `or` via De Morgan with zero overhead).
   - **MAIN THEOREM 1 (`barrington_eval`):**
     `evalBP5 (compileBP5 φ σ hσ) x = if φ.eval x then σ else id5`.
   - **MAIN THEOREM 2 (`barrington_length_le`):**
     `(compileBP5 φ σ hσ).length ≤ 4 ^ φ.depth`.
   - **COMBINED BARRINGTON'S THEOREM (`barrington_theorem`):**
     Every depth-`d` Boolean formula compiles to a width-5 permutation branching program of
     length `≤ 4^d` that `cycA`-computes `φ` (`cycA ≠ id5`).
   - **Kernel-Verified Live Witnesses (`sample_barrington_verified`):**
     Compiles live `XOR_2` (depth `2`, length `16 = 4^2`) and `MAJ_3` (depth `3`, length `40 ≤ 64 = 4^3`)
     and checks ALL inputs (`4/4` and `8/8`) by kernel reduction!
-/

namespace BarringtonWidth5BranchingProgram

-- ============================================================================
-- SECTION 1: Eagerly Tabulated Symmetric Group `S_5` on `Fin 5`
-- ============================================================================

/-- Lookup table helper for `Fin 5`. -/
@[inline] def lookup5 (a0 a1 a2 a3 a4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

/-- An element of `S_5`, stored as flat 5-entry forward and inverse tables so repeated
group multiplications never accumulate nested closures. -/
structure Perm5 where
  f0 : Fin 5
  f1 : Fin 5
  f2 : Fin 5
  f3 : Fin 5
  f4 : Fin 5
  g0 : Fin 5
  g1 : Fin 5
  g2 : Fin 5
  g3 : Fin 5
  g4 : Fin 5
  left_inv  : ∀ x : Fin 5, lookup5 g0 g1 g2 g3 g4 (lookup5 f0 f1 f2 f3 f4 x) = x
  right_inv : ∀ x : Fin 5, lookup5 f0 f1 f2 f3 f4 (lookup5 g0 g1 g2 g3 g4 x) = x

def Perm5.toFun (a : Perm5) : Fin 5 → Fin 5 := lookup5 a.f0 a.f1 a.f2 a.f3 a.f4
def Perm5.invFun (a : Perm5) : Fin 5 → Fin 5 := lookup5 a.g0 a.g1 a.g2 a.g3 a.g4

theorem Perm5.left_inv' (a : Perm5) (x : Fin 5) : a.invFun (a.toFun x) = x := a.left_inv x
theorem Perm5.right_inv' (a : Perm5) (x : Fin 5) : a.toFun (a.invFun x) = x := a.right_inv x

theorem lookup5_eq_of_fn (f : Fin 5 → Fin 5) (x : Fin 5) :
    lookup5 (f 0) (f 1) (f 2) (f 3) (f 4) x = f x := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- Eagerly tabulate a bijection `(f, g)` on `Fin 5` into a flat `Perm5`. -/
def Perm5.mkTab (f g : Fin 5 → Fin 5)
    (hl : ∀ x : Fin 5, g (f x) = x) (hr : ∀ x : Fin 5, f (g x) = x) : Perm5 where
  f0 := f 0; f1 := f 1; f2 := f 2; f3 := f 3; f4 := f 4
  g0 := g 0; g1 := g 1; g2 := g 2; g3 := g 3; g4 := g 4
  left_inv := fun x => by
    rw [lookup5_eq_of_fn f x, lookup5_eq_of_fn g (f x), hl x]
  right_inv := fun x => by
    rw [lookup5_eq_of_fn g x, lookup5_eq_of_fn f (g x), hr x]

theorem Perm5.mkTab_toFun (f g : Fin 5 → Fin 5) hl hr (x : Fin 5) :
    (Perm5.mkTab f g hl hr).toFun x = f x :=
  lookup5_eq_of_fn f x

theorem Perm5.mkTab_invFun (f g : Fin 5 → Fin 5) hl hr (x : Fin 5) :
    (Perm5.mkTab f g hl hr).invFun x = g x :=
  lookup5_eq_of_fn g x

theorem Perm5.ext {a b : Perm5} (h : ∀ x : Fin 5, a.toFun x = b.toFun x) : a = b := by
  have hinv : ∀ x : Fin 5, a.invFun x = b.invFun x := by
    intro x
    have h1 := a.right_inv' x
    have h2 : b.toFun (a.invFun x) = x := by rw [← h, h1]
    have h3 := congrArg b.invFun h2
    rw [b.left_inv'] at h3
    exact h3
  have hf0 : a.f0 = b.f0 := h 0
  have hf1 : a.f1 = b.f1 := h 1
  have hf2 : a.f2 = b.f2 := h 2
  have hf3 : a.f3 = b.f3 := h 3
  have hf4 : a.f4 = b.f4 := h 4
  have hg0 : a.g0 = b.g0 := hinv 0
  have hg1 : a.g1 = b.g1 := hinv 1
  have hg2 : a.g2 = b.g2 := hinv 2
  have hg3 : a.g3 = b.g3 := hinv 3
  have hg4 : a.g4 = b.g4 := hinv 4
  cases a; cases b
  simp only [Perm5.mk.injEq]
  exact ⟨hf0, hf1, hf2, hf3, hf4, hg0, hg1, hg2, hg3, hg4⟩

def id5 : Perm5 where
  f0 := 0; f1 := 1; f2 := 2; f3 := 3; f4 := 4
  g0 := 0; g1 := 1; g2 := 2; g3 := 3; g4 := 4
  left_inv  := by decide
  right_inv := by decide

theorem id5_toFun (x : Fin 5) : id5.toFun x = x := by
  match x with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

theorem id5_invFun (x : Fin 5) : id5.invFun x = x := by
  match x with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

/-- Eagerly tabulated composition `(mul5 a b).toFun x = a.toFun (b.toFun x)`. -/
def mul5 (a b : Perm5) : Perm5 :=
  Perm5.mkTab
    (fun x => a.toFun (b.toFun x))
    (fun x => b.invFun (a.invFun x))
    (fun x => by dsimp only; rw [a.left_inv', b.left_inv'])
    (fun x => by dsimp only; rw [b.right_inv', a.right_inv'])

theorem mul5_toFun (a b : Perm5) (x : Fin 5) : (mul5 a b).toFun x = a.toFun (b.toFun x) :=
  Perm5.mkTab_toFun _ _ _ _ x

theorem mul5_invFun (a b : Perm5) (x : Fin 5) : (mul5 a b).invFun x = b.invFun (a.invFun x) :=
  Perm5.mkTab_invFun _ _ _ _ x

/-- Exact inverse swaps forward and inverse tables in `O(1)`. -/
def inv5 (a : Perm5) : Perm5 where
  f0 := a.g0; f1 := a.g1; f2 := a.g2; f3 := a.g3; f4 := a.g4
  g0 := a.f0; g1 := a.f1; g2 := a.f2; g3 := a.f3; g4 := a.f4
  left_inv  := a.right_inv
  right_inv := a.left_inv

theorem inv5_toFun (a : Perm5) (x : Fin 5) : (inv5 a).toFun x = a.invFun x := rfl
theorem inv5_invFun (a : Perm5) (x : Fin 5) : (inv5 a).invFun x = a.toFun x := rfl

/-- Group commutator `[a, b] = a * b * a⁻¹ * b⁻¹`. -/
def comm5 (a b : Perm5) : Perm5 :=
  mul5 (mul5 a b) (mul5 (inv5 a) (inv5 b))

theorem mul5_assoc (a b c : Perm5) : mul5 (mul5 a b) c = mul5 a (mul5 b c) :=
  Perm5.ext fun x => by simp only [mul5_toFun]

theorem id5_mul5 (a : Perm5) : mul5 id5 a = a :=
  Perm5.ext fun x => by simp only [mul5_toFun, id5_toFun]

theorem mul5_id5 (a : Perm5) : mul5 a id5 = a :=
  Perm5.ext fun x => by simp only [mul5_toFun, id5_toFun]

theorem mul5_inv5 (a : Perm5) : mul5 a (inv5 a) = id5 :=
  Perm5.ext fun x => by simp only [mul5_toFun, inv5_toFun, id5_toFun, a.right_inv']

theorem inv5_mul5 (a : Perm5) : mul5 (inv5 a) a = id5 :=
  Perm5.ext fun x => by simp only [mul5_toFun, inv5_toFun, id5_toFun, a.left_inv']

theorem inv5_inv5 (a : Perm5) : inv5 (inv5 a) = a :=
  Perm5.ext fun _ => rfl

theorem inv5_id5 : inv5 id5 = id5 :=
  Perm5.ext fun _ => rfl

theorem comm5_id_left (b : Perm5) : comm5 id5 b = id5 := by
  unfold comm5
  rw [id5_mul5, inv5_id5, id5_mul5, mul5_inv5]

theorem comm5_id_right (a : Perm5) : comm5 a id5 = id5 := by
  unfold comm5
  rw [mul5_id5, inv5_id5, mul5_id5, mul5_inv5]

/-- Conjugation distributes over commutators: `[γaγ⁻¹, γbγ⁻¹] = γ[a, b]γ⁻¹`. -/
theorem comm5_conj (γ a b : Perm5) :
    comm5 (mul5 (mul5 γ a) (inv5 γ)) (mul5 (mul5 γ b) (inv5 γ)) =
    mul5 (mul5 γ (comm5 a b)) (inv5 γ) := by
  apply Perm5.ext
  intro x
  unfold comm5
  simp only [mul5_toFun, inv5_toFun, mul5_invFun, inv5_invFun, γ.left_inv']

/-- Conjugation distributes over inversion: `(γaγ⁻¹)⁻¹ = γa⁻¹γ⁻¹`. -/
theorem inv5_conj (γ a : Perm5) :
    inv5 (mul5 (mul5 γ a) (inv5 γ)) = mul5 (mul5 γ (inv5 a)) (inv5 γ) := by
  apply Perm5.ext
  intro x
  simp only [inv5_toFun, mul5_invFun, mul5_toFun, inv5_invFun]

/-- Decidable equality on `Perm5` (checking the 5 forward entries). -/
def perm5EqBool (a b : Perm5) : Bool :=
  (a.f0 == b.f0) && (a.f1 == b.f1) && (a.f2 == b.f2) && (a.f3 == b.f3) && (a.f4 == b.f4)

theorem perm5EqBool_true_iff (a b : Perm5) : perm5EqBool a b = true ↔ a = b := by
  unfold perm5EqBool
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    apply Perm5.ext
    intro x
    match x with
    | ⟨0, _⟩ => exact h.1.1.1.1
    | ⟨1, _⟩ => exact h.1.1.1.2
    | ⟨2, _⟩ => exact h.1.1.2
    | ⟨3, _⟩ => exact h.1.2
    | ⟨4, _⟩ => exact h.2
  · intro heq; subst heq
    simp

instance : DecidableEq Perm5 := fun a b =>
  if h : perm5EqBool a b = true then isTrue ((perm5EqBool_true_iff a b).mp h)
  else isFalse (fun heq => h ((perm5EqBool_true_iff a b).mpr heq))

-- ============================================================================
-- SECTION 2: 5-Cycles, Explicit Commutator in `S_5`, & Universal Conjugacy
-- ============================================================================

/-- Iterate `σ.toFun` `k` times starting at `x`. -/
def iter5 (σ : Perm5) : Nat → Fin 5 → Fin 5
  | 0, x => x
  | k + 1, x => σ.toFun (iter5 σ k x)

/-- `σ` is a 5-cycle iff `σ^5(0) = 0` and the 5 orbit elements `0, σ(0), σ²(0), σ³(0), σ⁴(0)`
are pairwise distinct. -/
def isFiveCycle (σ : Perm5) : Bool :=
  let o0 := iter5 σ 0 0
  let o1 := iter5 σ 1 0
  let o2 := iter5 σ 2 0
  let o3 := iter5 σ 3 0
  let o4 := iter5 σ 4 0
  let o5 := iter5 σ 5 0
  (o5 == o0) &&
  (o0 != o1) && (o0 != o2) && (o0 != o3) && (o0 != o4) &&
  (o1 != o2) && (o1 != o3) && (o1 != o4) &&
  (o2 != o3) && (o2 != o4) &&
  (o3 != o4)

/-- Explicit 5-cycle `cycA = (0 1 2 3 4)`. -/
def cycA : Perm5 where
  f0 := 1; f1 := 2; f2 := 3; f3 := 4; f4 := 0
  g0 := 4; g1 := 0; g2 := 1; g3 := 2; g4 := 3
  left_inv  := by decide
  right_inv := by decide

/-- Explicit 5-cycle `cycB = (0 1 4 2 3)`. -/
def cycB : Perm5 where
  f0 := 1; f1 := 4; f2 := 3; f3 := 0; f4 := 2
  g0 := 3; g1 := 0; g2 := 4; g3 := 2; g4 := 1
  left_inv  := by decide
  right_inv := by decide

/-- Explicit 5-cycle `cycC = (0 4 2 1 3) = comm5 cycA cycB`! -/
def cycC : Perm5 where
  f0 := 4; f1 := 3; f2 := 1; f3 := 0; f4 := 2
  g0 := 3; g1 := 2; g2 := 4; g3 := 1; g4 := 0
  left_inv  := by decide
  right_inv := by decide

theorem cycC_eq_comm : cycC = comm5 cycA cycB := by decide

theorem cycABC_are_five_cycles :
    isFiveCycle cycA = true ∧
    isFiveCycle cycB = true ∧
    isFiveCycle cycC = true ∧
    cycA ≠ id5 := by
  decide

/-- Find the orbit index `k ∈ {0, 1, 2, 3, 4}` of `x : Fin 5` in `orbit0 σ`. -/
def orbitIdx (σ : Perm5) (x : Fin 5) : Fin 5 :=
  if x == iter5 σ 0 0 then 0
  else if x == iter5 σ 1 0 then 1
  else if x == iter5 σ 2 0 then 2
  else if x == iter5 σ 3 0 then 3
  else 4

/-- Pure finite pigeonhole on `Fin 5`: if 5 elements `a0..a4 : Fin 5` are pairwise distinct,
then EVERY `x : Fin 5` equals one of them. -/
theorem fin5_all_covered : ∀ a0 a1 a2 a3 a4 x : Fin 5,
    a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
    a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 →
    a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
    x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
  decide

theorem isFiveCycle_orbit_props {σ : Perm5} (hσ : isFiveCycle σ = true) :
    iter5 σ 5 0 = iter5 σ 0 0 ∧
    (∀ k : Fin 5, orbitIdx σ (iter5 σ k.val 0) = k) ∧
    (∀ x : Fin 5, iter5 σ (orbitIdx σ x).val 0 = x) := by
  unfold isFiveCycle at hσ
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hσ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, h01⟩, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩ := hσ
  refine ⟨h5, ?_, ?_⟩
  · intro k
    match k with
    | ⟨0, _⟩ => unfold orbitIdx; simp
    | ⟨1, _⟩ => unfold orbitIdx; simp [h01.symm]
    | ⟨2, _⟩ => unfold orbitIdx; simp [h02.symm, h12.symm]
    | ⟨3, _⟩ => unfold orbitIdx; simp [h03.symm, h13.symm, h23.symm]
    | ⟨4, _⟩ => unfold orbitIdx; simp [h04.symm, h14.symm, h24.symm, h34.symm]
  · intro x
    have hcov := fin5_all_covered (iter5 σ 0 0) (iter5 σ 1 0) (iter5 σ 2 0) (iter5 σ 3 0) (iter5 σ 4 0) x
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    rcases hcov with rfl | rfl | rfl | rfl | rfl
    · unfold orbitIdx; simp
    · unfold orbitIdx; simp [h01.symm]
    · unfold orbitIdx; simp [h02.symm, h12.symm]
    · unfold orbitIdx; simp [h03.symm, h13.symm, h23.symm]; rfl
    · unfold orbitIdx; simp [h04.symm, h14.symm, h24.symm, h34.symm]; rfl

/-- Explicit eagerly tabulated conjugator `γ` mapping 5-cycle `σ` to 5-cycle `τ`:
`γ(σ^k(0)) := τ^k(0)` and `γ⁻¹(τ^k(0)) := σ^k(0)`! -/
def conjPerm (σ τ : Perm5) (hσ : isFiveCycle σ = true) (hτ : isFiveCycle τ = true) : Perm5 :=
  Perm5.mkTab
    (fun x => iter5 τ (orbitIdx σ x).val 0)
    (fun x => iter5 σ (orbitIdx τ x).val 0)
    (fun x => by
      dsimp only
      have ⟨_, hidxτ, _⟩ := isFiveCycle_orbit_props hτ
      have ⟨_, _, hhitσ⟩ := isFiveCycle_orbit_props hσ
      rw [hidxτ (orbitIdx σ x), hhitσ x])
    (fun x => by
      dsimp only
      have ⟨_, hidxσ, _⟩ := isFiveCycle_orbit_props hσ
      have ⟨_, _, hhitτ⟩ := isFiveCycle_orbit_props hτ
      rw [hidxσ (orbitIdx τ x), hhitτ x])

/-- **Universal 5-Cycle Conjugacy Theorem (`conjPerm_conj_eq`):**
For ANY two 5-cycles `σ, τ` in `S_5`, letting `γ = conjPerm σ τ`:
**`γ * σ * γ⁻¹ = τ`!!** -/
theorem conjPerm_conj_eq (σ τ : Perm5) (hσ : isFiveCycle σ = true) (hτ : isFiveCycle τ = true) :
    mul5 (mul5 (conjPerm σ τ hσ hτ) σ) (inv5 (conjPerm σ τ hσ hτ)) = τ := by
  have ⟨h5σ, hidxσ, _⟩ := isFiveCycle_orbit_props hσ
  have ⟨h5τ, _, hhitτ⟩ := isFiveCycle_orbit_props hτ
  have hi0 : orbitIdx σ (iter5 σ 0 0) = 0 := hidxσ ⟨0, by decide⟩
  have hi1 : orbitIdx σ (iter5 σ 1 0) = 1 := hidxσ ⟨1, by decide⟩
  have hi2 : orbitIdx σ (iter5 σ 2 0) = 2 := hidxσ ⟨2, by decide⟩
  have hi3 : orbitIdx σ (iter5 σ 3 0) = 3 := hidxσ ⟨3, by decide⟩
  have hi4 : orbitIdx σ (iter5 σ 4 0) = 4 := hidxσ ⟨4, by decide⟩
  apply Perm5.ext
  intro x
  simp only [mul5_toFun, inv5_toFun, conjPerm, Perm5.mkTab_toFun, Perm5.mkTab_invFun]
  have hstep : ∀ k : Fin 5,
      iter5 τ (orbitIdx σ (σ.toFun (iter5 σ k.val 0))).val 0 = τ.toFun (iter5 τ k.val 0) := by
    intro k
    match k with
    | ⟨0, _⟩ => change iter5 τ (orbitIdx σ (iter5 σ 1 0)).val 0 = iter5 τ 1 0; rw [hi1]; rfl
    | ⟨1, _⟩ => change iter5 τ (orbitIdx σ (iter5 σ 2 0)).val 0 = iter5 τ 2 0; rw [hi2]; rfl
    | ⟨2, _⟩ => change iter5 τ (orbitIdx σ (iter5 σ 3 0)).val 0 = iter5 τ 3 0; rw [hi3]; rfl
    | ⟨3, _⟩ => change iter5 τ (orbitIdx σ (iter5 σ 4 0)).val 0 = iter5 τ 4 0; rw [hi4]; rfl
    | ⟨4, _⟩ =>
      change iter5 τ (orbitIdx σ (iter5 σ 5 0)).val 0 = iter5 τ 5 0
      rw [h5σ, h5τ, hi0]; rfl
  rw [hstep (orbitIdx τ x), hhitτ x]

theorem iter5_conj (γ σ : Perm5) (k : Nat) (x : Fin 5) :
    iter5 (mul5 (mul5 γ σ) (inv5 γ)) k (γ.toFun x) = γ.toFun (iter5 σ k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold iter5
    rw [ih]
    simp only [mul5_toFun, inv5_toFun, γ.left_inv']

theorem perm5_toFun_inj (γ : Perm5) {x y : Fin 5} (h : γ.toFun x = γ.toFun y) : x = y := by
  have h1 := congrArg γ.invFun h
  rw [γ.left_inv', γ.left_inv'] at h1
  exact h1

theorem isFiveCycle_of_orbit_from_any {σ : Perm5} (a : Fin 5)
    (h5 : iter5 σ 5 a = a)
    (h01 : iter5 σ 0 a ≠ iter5 σ 1 a) (h02 : iter5 σ 0 a ≠ iter5 σ 2 a)
    (h03 : iter5 σ 0 a ≠ iter5 σ 3 a) (h04 : iter5 σ 0 a ≠ iter5 σ 4 a)
    (h12 : iter5 σ 1 a ≠ iter5 σ 2 a) (h13 : iter5 σ 1 a ≠ iter5 σ 3 a)
    (h14 : iter5 σ 1 a ≠ iter5 σ 4 a) (h23 : iter5 σ 2 a ≠ iter5 σ 3 a)
    (h24 : iter5 σ 2 a ≠ iter5 σ 4 a) (h34 : iter5 σ 3 a ≠ iter5 σ 4 a) :
    isFiveCycle σ = true := by
  have hcov := fin5_all_covered (iter5 σ 0 a) (iter5 σ 1 a) (iter5 σ 2 a) (iter5 σ 3 a) (iter5 σ 4 a) 0
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hiter_add : ∀ m n x, iter5 σ (m + n) x = iter5 σ m (iter5 σ n x) := by
    intro m n x
    induction m with
    | zero => simp [iter5]
    | succ m ih =>
      have heq : m + 1 + n = (m + n) + 1 := by omega
      rw [heq]; unfold iter5; rw [ih]
  have hmod5 : ∀ k, iter5 σ (k + 5) a = iter5 σ k a := by
    intro k; rw [hiter_add, h5]
  have hcheck : ∀ r : Nat, (0 : Fin 5) = iter5 σ r a → r < 5 → isFiveCycle σ = true := by
    intro r hr hlt
    have hrot : ∀ j, iter5 σ j 0 = iter5 σ ((j + r) % 5) a := by
      intro j
      rw [hr, ← hiter_add]
      have hred : ∀ m, iter5 σ m a = iter5 σ (m % 5) a := by
        intro m
        have hdm := Nat.div_add_mod m 5
        have hmul5 : ∀ q, iter5 σ (5 * q) a = a := by
          intro q
          induction q with
          | zero => rfl
          | succ q ihq =>
            have h5q : 5 * (q + 1) = 5 * q + 5 := by omega
            rw [h5q, hmod5, ihq]
        conv => lhs; rw [← hdm, Nat.add_comm, hiter_add, hmul5]
      exact hred (j + r)
    unfold isFiveCycle
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    rw [hrot 0, hrot 1, hrot 2, hrot 3, hrot 4, hrot 5]
    match r, hlt with
    | 0, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h01⟩, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    | 1, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h12⟩, h13⟩, h14⟩, h01.symm⟩, h23⟩, h24⟩, h02.symm⟩, h34⟩, h03.symm⟩, h04.symm⟩
    | 2, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h23⟩, h24⟩, h02.symm⟩, h12.symm⟩, h34⟩, h03.symm⟩, h13.symm⟩, h04.symm⟩, h14.symm⟩, h01⟩
    | 3, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h34⟩, h03.symm⟩, h13.symm⟩, h23.symm⟩, h04.symm⟩, h14.symm⟩, h24.symm⟩, h01⟩, h02⟩, h12⟩
    | 4, _ => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h04.symm⟩, h14.symm⟩, h24.symm⟩, h34.symm⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  rcases hcov with h0 | h1 | h2 | h3 | h4
  · exact hcheck 0 h0 (by omega)
  · exact hcheck 1 h1 (by omega)
  · exact hcheck 2 h2 (by omega)
  · exact hcheck 3 h3 (by omega)
  · exact hcheck 4 h4 (by omega)

theorem isFiveCycle_conj (γ σ : Perm5) (hσ : isFiveCycle σ = true) :
    isFiveCycle (mul5 (mul5 γ σ) (inv5 γ)) = true := by
  unfold isFiveCycle at hσ
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hσ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h5, h01⟩, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩ := hσ
  apply isFiveCycle_of_orbit_from_any (γ.toFun 0)
  · rw [iter5_conj]; exact congrArg γ.toFun h5
  · rw [iter5_conj, iter5_conj]; exact fun h => h01 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h02 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h03 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h04 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h12 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h13 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h14 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h23 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h24 (perm5_toFun_inj γ h)
  · rw [iter5_conj, iter5_conj]; exact fun h => h34 (perm5_toFun_inj γ h)

theorem isFiveCycle_inv5 (σ : Perm5) (hσ : isFiveCycle σ = true) :
    isFiveCycle (inv5 σ) = true := by
  have heq := conjPerm_conj_eq cycA σ cycABC_are_five_cycles.1 hσ
  rw [← heq, inv5_conj]
  have hinvA : isFiveCycle (inv5 cycA) = true := by decide
  exact isFiveCycle_conj _ (inv5 cycA) hinvA

/-- **Barrington Commutator Factorization (`factorA`, `factorB`):**
For EVERY 5-cycle `σ : Perm5`, constructs explicit 5-cycles `α, β : Perm5` such that
**`comm5 α β = σ`!!** -/
def factorA (σ : Perm5) (hσ : isFiveCycle σ = true) : Perm5 :=
  let γ := conjPerm cycC σ cycABC_are_five_cycles.2.2.1 hσ
  mul5 (mul5 γ cycA) (inv5 γ)

def factorB (σ : Perm5) (hσ : isFiveCycle σ = true) : Perm5 :=
  let γ := conjPerm cycC σ cycABC_are_five_cycles.2.2.1 hσ
  mul5 (mul5 γ cycB) (inv5 γ)

theorem factorA_isFiveCycle (σ : Perm5) (hσ : isFiveCycle σ = true) :
    isFiveCycle (factorA σ hσ) = true :=
  isFiveCycle_conj _ cycA cycABC_are_five_cycles.1

theorem factorB_isFiveCycle (σ : Perm5) (hσ : isFiveCycle σ = true) :
    isFiveCycle (factorB σ hσ) = true :=
  isFiveCycle_conj _ cycB cycABC_are_five_cycles.2.1

theorem comm5_factorA_factorB (σ : Perm5) (hσ : isFiveCycle σ = true) :
    comm5 (factorA σ hσ) (factorB σ hσ) = σ := by
  unfold factorA factorB
  rw [comm5_conj, ← cycC_eq_comm]
  exact conjPerm_conj_eq cycC σ cycABC_are_five_cycles.2.2.1 hσ

-- ============================================================================
-- SECTION 3: Width-5 Permutation Branching Programs & Formula Compilation (`NC^1 ⊆ BP_5`)
-- ============================================================================

/-- A single width-5 permutation branching program instruction:
reads variable `var`, applies `perm0` if `x(var) = false` and `perm1` if `x(var) = true`. -/
structure Instr5 where
  var   : Nat
  perm0 : Perm5
  perm1 : Perm5

abbrev BP5 := List Instr5

/-- Evaluate a width-5 branching program on Boolean assignment `x : Nat → Bool`
(left-to-right product of step permutations). -/
def evalBP5 : BP5 → (Nat → Bool) → Perm5
  | [], _ => id5
  | ins :: rest, x =>
    let step := if x ins.var then ins.perm1 else ins.perm0
    mul5 step (evalBP5 rest x)

theorem evalBP5_append (P Q : BP5) (x : Nat → Bool) :
    evalBP5 (P ++ Q) x = mul5 (evalBP5 P x) (evalBP5 Q x) := by
  induction P with
  | nil => simp [evalBP5, id5_mul5]
  | cons ins rest ih =>
    simp only [List.cons_append, evalBP5, ih, mul5_assoc]

/-- Left-multiply the FIRST instruction of a non-empty `BP5` by constant permutation `τ`!
Preserves program length (`(leftMulBP5 τ P).length = P.length`) and multiplies `evalBP5`
on the left by `τ` — giving ZERO-overhead negation in Barrington's construction! -/
def leftMulBP5 (τ : Perm5) : BP5 → BP5
  | [] => []
  | ins :: rest => { ins with perm0 := mul5 τ ins.perm0, perm1 := mul5 τ ins.perm1 } :: rest

theorem length_leftMulBP5 (τ : Perm5) (P : BP5) :
    (leftMulBP5 τ P).length = P.length := by
  cases P <;> rfl

theorem evalBP5_leftMulBP5 (τ : Perm5) {P : BP5} (hne : P ≠ []) (x : Nat → Bool) :
    evalBP5 (leftMulBP5 τ P) x = mul5 τ (evalBP5 P x) := by
  cases P with
  | nil => exact absurd rfl hne
  | cons ins rest =>
    unfold leftMulBP5 evalBP5
    cases x ins.var <;> simp only [Bool.false_eq_true, ite_true, ite_false, mul5_assoc]

/-- Propositional Boolean formulas over `{var, not, and, or}`. -/
inductive Formula
  | var (i : Nat)
  | not (φ : Formula)
  | and (φ ψ : Formula)
  | or  (φ ψ : Formula)

def Formula.eval (x : Nat → Bool) : Formula → Bool
  | .var i => x i
  | .not φ => !φ.eval x
  | .and φ ψ => φ.eval x && ψ.eval x
  | .or  φ ψ => φ.eval x || ψ.eval x

/-- Formula depth (`var` has depth `0`; `not` adds `0` depth in Barrington's construction, so
depth counts binary `and`/`or` layers). -/
def Formula.depth : Formula → Nat
  | .var _ => 0
  | .not φ => φ.depth
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or  φ ψ => max φ.depth ψ.depth + 1

/-- **Barrington's Recursive Compiler (`compileBP5`):**
Compiles ANY Boolean formula `φ` and ANY 5-cycle `σ` into a width-5 permutation branching
program `P` of length `≤ 4 ^ φ.depth` that `σ`-computes `φ`! -/
def compileBP5 : (φ : Formula) → (σ : Perm5) → isFiveCycle σ = true → BP5
  | .var i, σ, _ => [⟨i, id5, σ⟩]
  | .not φ, σ, hσ =>
    leftMulBP5 σ (compileBP5 φ (inv5 σ) (isFiveCycle_inv5 σ hσ))
  | .and φ ψ, σ, hσ =>
    let α := factorA σ hσ
    let β := factorB σ hσ
    let hα := factorA_isFiveCycle σ hσ
    let hβ := factorB_isFiveCycle σ hσ
    compileBP5 φ α hα ++
    compileBP5 ψ β hβ ++
    compileBP5 φ (inv5 α) (isFiveCycle_inv5 α hα) ++
    compileBP5 ψ (inv5 β) (isFiveCycle_inv5 β hβ)
  | .or φ ψ, σ, hσ =>
    let σ' := inv5 σ
    let hσ' := isFiveCycle_inv5 σ hσ
    let α := factorA σ' hσ'
    let β := factorB σ' hσ'
    let hα := factorA_isFiveCycle σ' hσ'
    let hβ := factorB_isFiveCycle σ' hσ'
    let pNotPhi1 := leftMulBP5 α (compileBP5 φ (inv5 α) (isFiveCycle_inv5 α hα))
    let pNotPsi1 := leftMulBP5 β (compileBP5 ψ (inv5 β) (isFiveCycle_inv5 β hβ))
    let pNotPhi2 := leftMulBP5 (inv5 α) (compileBP5 φ α hα)
    let pNotPsi2 := leftMulBP5 (inv5 β) (compileBP5 ψ β hβ)
    leftMulBP5 σ (pNotPhi1 ++ pNotPsi1 ++ pNotPhi2 ++ pNotPsi2)

theorem compileBP5_nonempty (φ : Formula) (σ : Perm5) (hσ : isFiveCycle σ = true) :
    compileBP5 φ σ hσ ≠ [] := by
  induction φ generalizing σ with
  | var i => intro h; cases h
  | not φ ih =>
    unfold compileBP5
    have hne := ih (inv5 σ) (isFiveCycle_inv5 σ hσ)
    cases h : compileBP5 φ (inv5 σ) (isFiveCycle_inv5 σ hσ) with
    | nil => exact absurd h hne
    | cons _ _ => intro h2; cases h2
  | and φ ψ ih1 _ =>
    unfold compileBP5
    have hne := ih1 (factorA σ hσ) (factorA_isFiveCycle σ hσ)
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_append, List.length_append, List.length_append, List.length_nil] at hlen
    have h0 : (compileBP5 φ (factorA σ hσ) (factorA_isFiveCycle σ hσ)).length = 0 := by omega
    exact hne (List.eq_nil_of_length_eq_zero h0)
  | or φ ψ ih1 _ =>
    unfold compileBP5
    intro heq
    have hlen := congrArg List.length heq
    rw [length_leftMulBP5, List.length_append, List.length_append, List.length_append,
        length_leftMulBP5, List.length_nil] at hlen
    have hne := ih1 (inv5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ)))
      (isFiveCycle_inv5 _ (factorA_isFiveCycle (inv5 σ) (isFiveCycle_inv5 σ hσ)))
    have h0 : (compileBP5 φ (inv5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ)))
      (isFiveCycle_inv5 _ (factorA_isFiveCycle (inv5 σ) (isFiveCycle_inv5 σ hσ)))).length = 0 := by omega
    exact hne (List.eq_nil_of_length_eq_zero h0)

/-- Algebraic helper for the `and` commutator case (keeps `α, β` opaque so `simp` is instantaneous). -/
private theorem and_comm_eval (α β σ : Perm5) (hcomm : comm5 α β = σ) (b1 b2 : Bool) :
    mul5 (mul5 (mul5 (if b1 then α else id5) (if b2 then β else id5))
               (if b1 then inv5 α else id5))
         (if b2 then inv5 β else id5) =
    if (b1 && b2) then σ else id5 := by
  cases b1 <;> cases b2
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, id5_mul5, mul5_id5]
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, ite_true, id5_mul5, mul5_id5, mul5_inv5]
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false, ite_true, id5_mul5, mul5_id5, mul5_inv5]
  · simp only [Bool.and_self, ite_true]
    rw [mul5_assoc]
    exact hcomm

/-- Algebraic helper for the De Morgan `or` commutator case. -/
private theorem or_comm_eval (α β σ : Perm5) (hcomm : comm5 α β = inv5 σ) (b1 b2 : Bool) :
    mul5 σ (mul5 (mul5 (mul5 (mul5 α (if b1 then inv5 α else id5))
                             (mul5 β (if b2 then inv5 β else id5)))
                       (mul5 (inv5 α) (if b1 then α else id5)))
                 (mul5 (inv5 β) (if b2 then β else id5))) =
    if (b1 || b2) then σ else id5 := by
  cases b1 <;> cases b2
  · simp only [Bool.false_or, Bool.false_eq_true, ite_false, mul5_id5]
    rw [mul5_assoc]
    change mul5 σ (comm5 α β) = id5
    rw [hcomm, mul5_inv5]
  · simp only [Bool.false_or, Bool.false_eq_true, ite_false, ite_true, mul5_id5, id5_mul5, mul5_inv5, inv5_mul5]
  · simp only [Bool.true_or, Bool.false_eq_true, ite_false, ite_true, mul5_id5, id5_mul5, mul5_inv5, inv5_mul5]
  · simp only [Bool.true_or, ite_true, mul5_id5, id5_mul5, mul5_inv5, inv5_mul5]

/-- **MAIN THEOREM 1 — BARRINGTON EXACT SEMANTIC COMPILATION (`barrington_eval`):**
For EVERY Boolean formula `φ`, EVERY 5-cycle `σ`, and EVERY assignment `x : Nat → Bool`:
**`evalBP5 (compileBP5 φ σ hσ) x = if φ.eval x then σ else id5`!!** -/
theorem barrington_eval (φ : Formula) (σ : Perm5) (hσ : isFiveCycle σ = true) (x : Nat → Bool) :
    evalBP5 (compileBP5 φ σ hσ) x = if φ.eval x then σ else id5 := by
  induction φ generalizing σ with
  | var i =>
    unfold compileBP5 evalBP5 Formula.eval
    cases x i
    · simp only [Bool.false_eq_true, ite_false, evalBP5, mul5_id5]
    · simp only [ite_true, evalBP5, mul5_id5]
  | not φ ih =>
    unfold compileBP5 Formula.eval
    rw [evalBP5_leftMulBP5 σ (compileBP5_nonempty φ _ _), ih]
    cases φ.eval x
    · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, mul5_id5]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, mul5_inv5]
  | and φ ψ ih1 ih2 =>
    unfold compileBP5 Formula.eval
    rw [evalBP5_append, evalBP5_append, evalBP5_append, ih1, ih2, ih1, ih2]
    exact and_comm_eval (factorA σ hσ) (factorB σ hσ) σ (comm5_factorA_factorB σ hσ)
      (φ.eval x) (ψ.eval x)
  | or φ ψ ih1 ih2 =>
    unfold compileBP5 Formula.eval
    have hneBig :
        (leftMulBP5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ))
            (compileBP5 φ (inv5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ)))
              (isFiveCycle_inv5 _ (factorA_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))) ++
          leftMulBP5 (factorB (inv5 σ) (isFiveCycle_inv5 σ hσ))
            (compileBP5 ψ (inv5 (factorB (inv5 σ) (isFiveCycle_inv5 σ hσ)))
              (isFiveCycle_inv5 _ (factorB_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))) ++
          leftMulBP5 (inv5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ)))
            (compileBP5 φ (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ))
              (factorA_isFiveCycle _ (isFiveCycle_inv5 σ hσ))) ++
          leftMulBP5 (inv5 (factorB (inv5 σ) (isFiveCycle_inv5 σ hσ)))
            (compileBP5 ψ (factorB (inv5 σ) (isFiveCycle_inv5 σ hσ))
              (factorB_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_append, List.length_append, List.length_append,
          length_leftMulBP5, List.length_nil] at hl
      have h0 : (compileBP5 φ (inv5 (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ)))
        (isFiveCycle_inv5 _ (factorA_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))).length = 0 := by omega
      exact compileBP5_nonempty φ _ _ (List.eq_nil_of_length_eq_zero h0)
    rw [evalBP5_leftMulBP5 σ hneBig, evalBP5_append, evalBP5_append, evalBP5_append,
        evalBP5_leftMulBP5 _ (compileBP5_nonempty φ _ _),
        evalBP5_leftMulBP5 _ (compileBP5_nonempty ψ _ _),
        evalBP5_leftMulBP5 _ (compileBP5_nonempty φ _ _),
        evalBP5_leftMulBP5 _ (compileBP5_nonempty ψ _ _),
        ih1, ih2, ih1, ih2]
    exact or_comm_eval
      (factorA (inv5 σ) (isFiveCycle_inv5 σ hσ))
      (factorB (inv5 σ) (isFiveCycle_inv5 σ hσ))
      σ
      (comm5_factorA_factorB (inv5 σ) (isFiveCycle_inv5 σ hσ))
      (φ.eval x) (ψ.eval x)

/-- **MAIN THEOREM 2 — BARRINGTON `4^d` LENGTH BOUND (`barrington_length_le`):**
For EVERY Boolean formula `φ` and EVERY 5-cycle `σ`:
**`(compileBP5 φ σ hσ).length ≤ 4 ^ φ.depth`!!** -/
theorem barrington_length_le (φ : Formula) (σ : Perm5) (hσ : isFiveCycle σ = true) :
    (compileBP5 φ σ hσ).length ≤ 4 ^ φ.depth := by
  induction φ generalizing σ with
  | var i => exact Nat.le_refl 1
  | not φ ih =>
    unfold compileBP5 Formula.depth
    rw [length_leftMulBP5]
    exact ih (inv5 σ) (isFiveCycle_inv5 σ hσ)
  | and φ ψ ih1 ih2 =>
    unfold compileBP5 Formula.depth
    rw [List.length_append, List.length_append, List.length_append]
    have h1 := ih1 (factorA σ hσ) (factorA_isFiveCycle σ hσ)
    have h2 := ih2 (factorB σ hσ) (factorB_isFiveCycle σ hσ)
    have h3 := ih1 (inv5 (factorA σ hσ)) (isFiveCycle_inv5 _ (factorA_isFiveCycle σ hσ))
    have h4 := ih2 (inv5 (factorB σ hσ)) (isFiveCycle_inv5 _ (factorB_isFiveCycle σ hσ))
    have hm1 : 4 ^ φ.depth ≤ 4 ^ max φ.depth ψ.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hm2 : 4 ^ ψ.depth ≤ 4 ^ max φ.depth ψ.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hpow : 4 ^ (max φ.depth ψ.depth + 1) = 4 ^ max φ.depth ψ.depth * 4 := Nat.pow_succ _ _
    omega
  | or φ ψ ih1 ih2 =>
    unfold compileBP5 Formula.depth
    rw [length_leftMulBP5, List.length_append, List.length_append, List.length_append,
        length_leftMulBP5, length_leftMulBP5, length_leftMulBP5, length_leftMulBP5]
    have h1 := ih1 _ (isFiveCycle_inv5 _ (factorA_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))
    have h2 := ih2 _ (isFiveCycle_inv5 _ (factorB_isFiveCycle _ (isFiveCycle_inv5 σ hσ)))
    have h3 := ih1 _ (factorA_isFiveCycle _ (isFiveCycle_inv5 σ hσ))
    have h4 := ih2 _ (factorB_isFiveCycle _ (isFiveCycle_inv5 σ hσ))
    have hm1 : 4 ^ φ.depth ≤ 4 ^ max φ.depth ψ.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hm2 : 4 ^ ψ.depth ≤ 4 ^ max φ.depth ψ.depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hpow : 4 ^ (max φ.depth ψ.depth + 1) = 4 ^ max φ.depth ψ.depth * 4 := Nat.pow_succ _ _
    omega

/-- **COMBINED BARRINGTON'S THEOREM (`barrington_theorem`):**
Every depth-`d` Boolean formula `φ` compiles into an explicit width-5 permutation branching
program `P` of length `≤ 4^d` that outputs `cycA` (`≠ id5`) when `φ(x) = true` and `id5`
when `φ(x) = false`! -/
theorem barrington_theorem (φ : Formula) :
    ∃ P : BP5, P.length ≤ 4 ^ φ.depth ∧
      ∀ x : Nat → Bool, evalBP5 P x = if φ.eval x then cycA else id5 :=
  ⟨compileBP5 φ cycA cycABC_are_five_cycles.1,
   barrington_length_le φ cycA cycABC_are_five_cycles.1,
   fun x => barrington_eval φ cycA cycABC_are_five_cycles.1 x⟩

-- ============================================================================
-- SECTION 4: Kernel-Verified Live Witnesses (`XOR_2` & `MAJ_3` Compiled to Width-5 BP!)
-- ============================================================================

/-- `MAJ_3 = (x_0 ∧ x_1) ∨ ((x_0 ∧ x_2) ∨ (x_1 ∧ x_2))` (depth `3`, `4^3 = 64`). -/
def maj3Formula : Formula :=
  .or (.and (.var 0) (.var 1))
      (.or (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))

/-- `XOR_2 = (x_0 ∧ ¬x_1) ∨ (¬x_0 ∧ x_1)` (depth `2`, `4^2 = 16`). -/
def xor2Formula : Formula :=
  .or (.and (.var 0) (.not (.var 1))) (.and (.not (.var 0)) (.var 1))

def assignBits (mask : Nat) (i : Nat) : Bool := (mask / 2 ^ i) % 2 == 1

theorem sample_barrington_verified :
    let pXor := compileBP5 xor2Formula cycA cycABC_are_five_cycles.1
    let pMaj := compileBP5 maj3Formula cycA cycABC_are_five_cycles.1
    pXor.length = 16 ∧
    pMaj.length = 40 ∧
    pMaj.length ≤ 4 ^ maj3Formula.depth ∧
    (List.range 4).all (fun m =>
      evalBP5 pXor (assignBits m) == (if xor2Formula.eval (assignBits m) then cycA else id5)) = true ∧
    (List.range 8).all (fun m =>
      evalBP5 pMaj (assignBits m) == (if maj3Formula.eval (assignBits m) then cycA else id5)) = true := by
  decide

end BarringtonWidth5BranchingProgram
