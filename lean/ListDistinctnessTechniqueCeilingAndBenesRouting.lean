/-!
# List-Distinctness Technique Ceiling (O(n log n)) and Constructive Beneš Routing

Zero-import pure Lean 4.19.0 core formalization of:
`notes/the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md`.

## Main Results
1. **§1. Lemma 1 — No-Ports Hypothesis `(H-np)` for `G_d = [AB = C over 𝔽_3]` & Rank-3 Obstruction:**
   - Pinning `B := P_π` (a `d × d` permutation matrix) and the high bit of every 2-bit entry
     of `A, C` to `0` reduces `[AB = C over 𝔽_3]` identically to the `r = d²` independent bit
     wires `∀ i < d, ∀ h < d, A i h = C i (π h)` (`f3_perm_restriction_eq_wire_product`).
   - Every source wire `(i, h)` has an exactly uniform destination distribution over the `q = d`
     target columns `k < d` across all `d!` permutations `π` (`perm_destination_uniform_bijection`).
   - Exact rank-3 vs rank-4 explanation of why high bits must be pinned: the `4 × 4` equality
     relation on 2-bit `𝔽_3` codes factors through dimension 3 (`f3CodeEqMat_factors_rank3`)
     and has exact rank 3, whereas a 2-bit wire pair is `I_4` and cannot factor through rank 3
     over `ℤ` (`bitPairEqMat_no_rank3_factorization`).
2. **§2. 3-Stage Trivalent XOR/Pass Switch Gadget (6 Trivalent Vertices, Exact `ℤ`-Tensor):**
   - Exact 3-stage trivalent gadget (`u ← u ⊕ v`, `v ← u ⊕ v`, `u ← u ⊕ v` for swap vs
     pass-first for identity), contracted explicitly over all `2^3 = 8` internal bit assignments
     in `ℤ` (`trivalentSwitchTensor`), hence valid over every field of every characteristic.
   - Exact identity/swap contraction theorems (`trivalentSwitchTensor_pass`,
     `trivalentSwitchTensor_swap`, `trivalentSwitchTensor_eq_switchGadget`).
3. **§3. Lemma 2 — Constructive Beneš Rearrangeability for ALL `r = 2^m` & `3r(2m-1)` Ceiling:**
   - Complete constructive proof that any two fixed-point-free involutions `α, β` on
     `{0, ..., N - 1}` have a proper alternating 2-coloring (`twoColorInvolutions_spec`),
     via the 6-line alternating-orbit parity obstruction (`involution_orbit_disjoint`) and
     pigeonhole orbit closure.
   - Recursive Beneš network topology `BenesConfig m` built purely from `switchGadget`
     (6 trivalent vertices per switch) with exact closed-form counts for every `m ≥ 1`:
     `stages = 2m - 1`, `switches = 2^{m-1}(2m - 1)`, `trivalent vertices = 3 · 2^m (2m - 1)`
     (`benes_counts_closed_form`), certifying `(r = 4 ⇒ 3, 6, 36)` and `(r = 8 ⇒ 5, 20, 120)`.
   - Constructive **`benes_rearrangeable_all_pow2`**: EVERY permutation `π` of `r = 2^m` wires
     is realized by setting only the vertex tables of the fixed Beneš topology!
   - Corollary **`no_ports_technique_ceiling`**: no lower bound derived solely from `(H-np)` on
     `r = 2^m` bits can exceed `3 r (2m - 1) < 6 r m = O(r log r)`.
4. **§4. Characteristic-3 Cell Indicator Identity & `1 + (d + 1)²` Selector Expansion:**
   - Exact mod-3 indicator `[dot(a, b) = c (mod 3)] = (1 - (dot(a, b) - c)²) mod 3`
     (`char3_cell_indicator_exact`) and exact `1 + (d + 1)²`-term bilinear expansion
     (`char3_cell_selector_expansion`), where every selector touches at most 2 entries of `A`
     and at most 2 entries of `B`, certifying `d = 1, 2, 3 ⇒ 5, 10, 17` choices per cell.
5. **§5. Ports-Branch Cap, Lemma 3 One-Hot Wire Obstruction, & Characteristic-Sensitive Thresholds:**
   - Ports-branch `O(t N h²) = O(n log n)` cap (`ports_branch_tag_ceiling`).
   - Lemma 3 one-hot exterior-wire mismatch `d² ≥ N² > C · N · h²` (`one_hot_tag_wire_obstruction`).
   - Route A threshold separation (`route_a_threshold_comparison`): both projections place the
     `O(n log n)` ceiling below the linear-time SAT RAM simulation threshold, and `G_d` is
     eliminated in characteristic 3 against exponent 2 (`K = 2`), isolating the open
     characteristic-sensitive target (`K > c_lin + 1` or `K > c_lin`).
-/

namespace ListDistinctnessTechniqueCeilingAndBenesRouting

/-! ### Helper Arithmetic and Bijection Preliminaries -/

/-- A bijection on `{0, ..., N - 1}` witnessed by an explicit inverse. -/
structure IsBijection (N : Nat) (f fInv : Nat → Nat) : Prop where
  map_lt : ∀ x, x < N → f x < N
  inv_lt : ∀ y, y < N → fInv y < N
  left_inv : ∀ x, x < N → fInv (f x) = x
  right_inv : ∀ y, y < N → f (fInv y) = y

/-- A fixed-point-free involution on `{0, ..., N - 1}`. -/
structure IsFpfInvolution (N : Nat) (f : Nat → Nat) : Prop where
  map_lt : ∀ x, x < N → f x < N
  invol : ∀ x, x < N → f (f x) = x
  no_fixed : ∀ x, x < N → f x ≠ x

/-- Iteration of an endofunction `t` times. -/
def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => f (iterN f t x)

theorem iterN_add (f : Nat → Nat) (a b x : Nat) :
    iterN f (a + b) x = iterN f a (iterN f b x) := by
  induction a with
  | zero => simp [iterN]
  | succ a ih =>
    rw [Nat.succ_add, iterN, iterN, ih]

theorem iterN_comm_succ (f : Nat → Nat) (t x : Nat) :
    iterN f t (f x) = f (iterN f t x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterN, ih]

theorem iterN_lt {N : Nat} {f : Nat → Nat}
    (hlt : ∀ x, x < N → f x < N) (t x : Nat) (hx : x < N) :
    iterN f t x < N := by
  induction t with
  | zero => exact hx
  | succ t ih => exact hlt _ ih

theorem iterN_inv_cancel {N : Nat} {f fInv : Nat → Nat}
    (hb : IsBijection N f fInv) (t x : Nat) (hx : x < N) :
    iterN fInv t (iterN f t x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterN, iterN, ← iterN_comm_succ fInv t]
    rw [hb.left_inv _ (iterN_lt hb.map_lt t x hx)]
    exact ih

theorem iterN_cancel_inv {N : Nat} {f fInv : Nat → Nat}
    (hb : IsBijection N f fInv) (t x : Nat) (hx : x < N) :
    iterN f t (iterN fInv t x) = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterN, iterN, ← iterN_comm_succ f t]
    rw [hb.right_inv _ (iterN_lt hb.inv_lt t x hx)]
    exact ih

theorem pow2_pos (m : Nat) : 0 < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem pow2_ge_one (m : Nat) : 1 ≤ 2 ^ m := pow2_pos m

/-- Standard sum of `f 0 + ... + f (n - 1)` in `Nat`. -/
def natSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => natSum k f + f k

theorem natSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, ih]
    omega

theorem natSum_mul_left (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih, Nat.mul_add]

theorem natSum_mul_right (n c : Nat) (f : Nat → Nat) :
    natSum n (fun i => f i * c) = natSum n f * c := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih, Nat.add_mul]

theorem natSum_mod (n m : Nat) (f : Nat → Nat) :
    natSum n (fun i => f i % m) % m = natSum n f % m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

theorem natSum_single_hit (n j v : Nat) (hj : j < n) :
    natSum n (fun i => if i == j then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hkj : k = j
    · subst hkj
      have hzero : natSum k (fun i => if i == k then v else 0) = 0 := by
        have : natSum k (fun i => if i == k then v else 0) = natSum k (fun _ => 0) := by
          apply natSum_congr
          intro i hi
          have hne : (i == k) = false := beq_false_of_ne (by omega)
          simp [hne]
        rw [this]
        clear this
        induction k with
        | zero => rfl
        | succ m ihm => simp [natSum, ihm]
      rw [hzero]
      simp
    · have hj' : j < k := by omega
      have hne : (k == j) = false := beq_false_of_ne hkj
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hj'

/-! ### §1. Lemma 1: Hypothesis `(H-np)` for `G_d = [AB = C over 𝔽_3]` and Rank-3 Obstruction -/

/-- Dot product of two length-`d` vectors over `𝔽_3` (represented in `{0, 1, 2}`). -/
def dotF3 (d : Nat) (a b : Nat → Nat) : Nat :=
  natSum d (fun h => a h * b h) % 3

/-- Matrix product `(A * B)_{i, k}` over `𝔽_3`. -/
def matMulF3 (d : Nat) (A B : Nat → Nat → Nat) (i k : Nat) : Nat :=
  dotF3 d (fun h => A i h) (fun h => B h k)

/-- Matrix equality `A * B = C` over `𝔽_3` on `d × d` matrices (entries reduced mod 3). -/
def matProdEqF3 (d : Nat) (A B C : Nat → Nat → Nat) : Prop :=
  ∀ i, i < d → ∀ k, k < d → matMulF3 d A B i k = C i k % 3

/-- Permutation matrix `P_π` where `P_π[h, k] = 1` iff `k = π(h)`. -/
def permMat (π : Nat → Nat) (h k : Nat) : Nat :=
  if k == π h then 1 else 0

/-- Bit-valued predicate (high bit of the 2-bit `𝔽_3` code pinned to 0). -/
def IsBitMatrix (d : Nat) (M : Nat → Nat → Nat) : Prop :=
  ∀ i, i < d → ∀ j, j < d → M i j < 2

/-- For any bijection `π` on `{0, ..., d - 1}` and bit-valued `A`, `(A * P_π)_{i, k} = A_{i, π^{-1}(k)}`
    over `𝔽_3` without any modular wraparound. -/
theorem f3_perm_mul_entry (d : Nat) (π πInv : Nat → Nat) (hπ : IsBijection d π πInv)
    (A : Nat → Nat → Nat) (hA : IsBitMatrix d A) (i k : Nat) (hi : i < d) (hk : k < d) :
    matMulF3 d A (permMat π) i k = A i (πInv k) := by
  unfold matMulF3 dotF3 permMat
  have hcongr :
      natSum d (fun h => A i h * (if k == π h then 1 else 0)) =
      natSum d (fun h => if h == πInv k then A i (πInv k) else 0) := by
    apply natSum_congr
    intro h hh
    by_cases heq : h = πInv k
    · subst heq
      have h1 : (k == π (πInv k)) = true := beq_iff_eq.mpr (hπ.right_inv k hk).symm
      simp [h1]
    · have hne : k ≠ π h := by
        intro hkp
        apply heq
        rw [hkp, hπ.left_inv h hh]
      have h1 : (k == π h) = false := beq_false_of_ne hne
      have h2 : (h == πInv k) = false := beq_false_of_ne heq
      simp [h1, h2]
  rw [hcongr, natSum_single_hit d (πInv k) (A i (πInv k)) (hπ.inv_lt k hk)]
  have hbit : A i (πInv k) < 2 := hA i hi (πInv k) (hπ.inv_lt k hk)
  omega

/-- **Lemma 1 (No-ports restriction of `G_d`).**
    Pinning `B := P_π` and pinning the high bit of every 2-bit entry of `A` and `C` to `0`
    reduces `[A B = C over 𝔽_3]` identically to `r = d²` independent bit-equality wires
    `∀ i < d, ∀ h < d, A_{i, h} = C_{i, π(h)}`. -/
theorem f3_perm_restriction_eq_wire_product (d : Nat) (π πInv : Nat → Nat)
    (hπ : IsBijection d π πInv)
    (A C : Nat → Nat → Nat) (hA : IsBitMatrix d A) (hC : IsBitMatrix d C) :
    matProdEqF3 d A (permMat π) C ↔
      ∀ i, i < d → ∀ h, h < d → A i h = C i (π h) := by
  constructor
  · intro hprod i hi h hh
    have h1 := hprod i hi (π h) (hπ.map_lt h hh)
    rw [f3_perm_mul_entry d π πInv hπ A hA i (π h) hi (hπ.map_lt h hh)] at h1
    rw [hπ.left_inv h hh] at h1
    have hCbit : C i (π h) < 2 := hC i hi (π h) (hπ.map_lt h hh)
    omega
  · intro hwires i hi k hk
    rw [f3_perm_mul_entry d π πInv hπ A hA i k hi hk]
    have hinvLt : πInv k < d := hπ.inv_lt k hk
    have h2 := hwires i hi (πInv k) hinvLt
    rw [hπ.right_inv k hk] at h2
    have hCbit : C i k < 2 := hC i hi k hk
    omega

/-- Transposition on `Nat` swapping `a` and `b`. -/
def swapNat (a b x : Nat) : Nat :=
  if x == a then b else if x == b then a else x

theorem swapNat_invol (a b x : Nat) : swapNat a b (swapNat a b x) = x := by
  unfold swapNat
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : x = b
    · subst h2; simp
    · have hba : (b == x) = false := beq_false_of_ne (Ne.symm h2)
      simp [hba]
  · have hxa : (x == a) = false := beq_false_of_ne h1
    by_cases h2 : x = b
    · subst h2
      simp [hxa]
    · have hxb : (x == b) = false := beq_false_of_ne h2
      simp [hxa, hxb]

theorem swapNat_lt {d a b x : Nat} (ha : a < d) (hb : b < d) (hx : x < d) :
    swapNat a b x < d := by
  unfold swapNat
  split
  · exact hb
  · split
    · exact ha
    · exact hx

/-- Post-composing a bijection `π` with `swapNat k₁ k₂` gives an explicit involution
    matching bijections sending `h ↦ k₁` one-to-one with bijections sending `h ↦ k₂`.
    Hence under uniform `π ∈ S_d`, every source wire `(i, h)` has an exactly uniform
    destination over all `q = d` target columns `k < d`. -/
theorem perm_destination_uniform_bijection (d h k₁ k₂ : Nat)
    (_hh : h < d) (hk₁ : k₁ < d) (hk₂ : k₂ < d)
    (π πInv : Nat → Nat) (hπ : IsBijection d π πInv) (hhit : π h = k₁) :
    let π' := fun x => swapNat k₁ k₂ (π x)
    let π'Inv := fun y => πInv (swapNat k₁ k₂ y)
    IsBijection d π' π'Inv ∧
      π' h = k₂ ∧
      (∀ x, swapNat k₁ k₂ (π' x) = π x) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact swapNat_lt hk₁ hk₂ (hπ.map_lt x hx)
    · intro y hy
      exact hπ.inv_lt _ (swapNat_lt hk₁ hk₂ hy)
    · intro x hx
      dsimp only
      rw [swapNat_invol, hπ.left_inv x hx]
    · intro y hy
      dsimp only
      rw [hπ.right_inv _ (swapNat_lt hk₁ hk₂ hy), swapNat_invol]
  · dsimp only
    rw [hhit]
    unfold swapNat
    simp
  · intro x
    exact swapNat_invol k₁ k₂ (π x)

/-- 2-bit code equality matrix for one `𝔽_3` entry: codes `0, 1, 2` match themselves and code `3`
    is invalid (all-zero row/column). -/
def f3CodeEqMat (x y : Nat) : Int :=
  if x < 3 && x == y then 1 else 0

/-- 2-bit wire-pair equality matrix `I_4` on `{0, 1, 2, 3}`. -/
def bitPairEqMat (x y : Nat) : Int :=
  if x < 4 && x == y then 1 else 0

/-- Explicit rank-3 factorization of `f3CodeEqMat` over `ℤ`:
    `f3CodeEqMat x y = ∑_{r < 3} L(x, r) * R(r, y)`. -/
def f3Rank3Factor (x r : Nat) : Int :=
  if x < 3 && x == r then 1 else 0

theorem f3CodeEqMat_factors_rank3 (x y : Nat) (hx : x < 4) (hy : y < 4) :
    f3CodeEqMat x y =
      f3Rank3Factor x 0 * f3Rank3Factor y 0 +
      f3Rank3Factor x 1 * f3Rank3Factor y 1 +
      f3Rank3Factor x 2 * f3Rank3Factor y 2 := by
  unfold f3CodeEqMat f3Rank3Factor
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide
  | _ + 4, _ => omega
  | _, _ + 4 => omega

/-- Step 1 of integer Gaussian elimination: any 2 integers have a nontrivial linear relation. -/
theorem two_vectors_in_z1_dependent (a b : Int) :
    ∃ c0 c1 : Int, (c0 ≠ 0 ∨ c1 ≠ 0) ∧ c0 * a + c1 * b = 0 := by
  by_cases ha : a = 0
  · refine ⟨1, 0, Or.inl (by decide), ?_⟩
    simp [ha]
  · refine ⟨-b, a, Or.inr ha, ?_⟩
    rw [Int.neg_mul, Int.mul_comm b a]
    omega

private theorem int_elim2_id1 (p d1 d2 a1 a2 : Int) :
    -(d1 * a1 + d2 * a2) * p + (d1 * p) * a1 + (d2 * p) * a2 = 0 := by
  have h1 : (d1 * a1) * p = (d1 * p) * a1 := by
    rw [Int.mul_assoc, Int.mul_comm a1 p, ← Int.mul_assoc]
  have h2 : (d2 * a2) * p = (d2 * p) * a2 := by
    rw [Int.mul_assoc, Int.mul_comm a2 p, ← Int.mul_assoc]
  rw [Int.neg_mul, Int.add_mul, h1, h2]
  omega

private theorem int_elim2_id2 (p d1 d2 a1 a2 b0 b1 b2 : Int) :
    -(d1 * a1 + d2 * a2) * b0 + (d1 * p) * b1 + (d2 * p) * b2 =
      d1 * (p * b1 - a1 * b0) + d2 * (p * b2 - a2 * b0) := by
  rw [Int.neg_mul, Int.add_mul, Int.mul_sub, Int.mul_sub]
  have h1 : d1 * (p * b1) = d1 * p * b1 := (Int.mul_assoc d1 p b1).symm
  have h2 : d1 * (a1 * b0) = d1 * a1 * b0 := (Int.mul_assoc d1 a1 b0).symm
  have h3 : d2 * (p * b2) = d2 * p * b2 := (Int.mul_assoc d2 p b2).symm
  have h4 : d2 * (a2 * b0) = d2 * a2 * b0 := (Int.mul_assoc d2 a2 b0).symm
  rw [h1, h2, h3, h4]
  omega

private theorem int_elim3_id1 (p d1 d2 d3 a1 a2 a3 : Int) :
    -(d1 * a1 + d2 * a2 + d3 * a3) * p + (d1 * p) * a1 + (d2 * p) * a2 + (d3 * p) * a3 = 0 := by
  have h1 : (d1 * a1) * p = (d1 * p) * a1 := by
    rw [Int.mul_assoc, Int.mul_comm a1 p, ← Int.mul_assoc]
  have h2 : (d2 * a2) * p = (d2 * p) * a2 := by
    rw [Int.mul_assoc, Int.mul_comm a2 p, ← Int.mul_assoc]
  have h3 : (d3 * a3) * p = (d3 * p) * a3 := by
    rw [Int.mul_assoc, Int.mul_comm a3 p, ← Int.mul_assoc]
  rw [Int.neg_mul, Int.add_mul, Int.add_mul, h1, h2, h3]
  omega

private theorem int_elim3_id2 (p d1 d2 d3 a1 a2 a3 b0 b1 b2 b3 : Int) :
    -(d1 * a1 + d2 * a2 + d3 * a3) * b0 + (d1 * p) * b1 + (d2 * p) * b2 + (d3 * p) * b3 =
      d1 * (p * b1 - a1 * b0) + d2 * (p * b2 - a2 * b0) + d3 * (p * b3 - a3 * b0) := by
  rw [Int.neg_mul, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : d1 * (p * b1) = d1 * p * b1 := (Int.mul_assoc d1 p b1).symm
  have h2 : d1 * (a1 * b0) = d1 * a1 * b0 := (Int.mul_assoc d1 a1 b0).symm
  have h3 : d2 * (p * b2) = d2 * p * b2 := (Int.mul_assoc d2 p b2).symm
  have h4 : d2 * (a2 * b0) = d2 * a2 * b0 := (Int.mul_assoc d2 a2 b0).symm
  have h5 : d3 * (p * b3) = d3 * p * b3 := (Int.mul_assoc d3 p b3).symm
  have h6 : d3 * (a3 * b0) = d3 * a3 * b0 := (Int.mul_assoc d3 a3 b0).symm
  rw [h1, h2, h3, h4, h5, h6]
  omega

private theorem three_vectors_in_z2_pivot0 (u0 u1 u2 : Int × Int) (hp : u0.1 ≠ 0) :
    ∃ c0 c1 c2 : Int,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * u0.1 + c1 * u1.1 + c2 * u2.1 = 0 ∧
      c0 * u0.2 + c1 * u1.2 + c2 * u2.2 = 0 := by
  obtain ⟨d1, d2, hdne, hdeq⟩ :=
    two_vectors_in_z1_dependent (u0.1 * u1.2 - u1.1 * u0.2) (u0.1 * u2.2 - u2.1 * u0.2)
  refine ⟨-(d1 * u1.1 + d2 * u2.1), d1 * u0.1, d2 * u0.1, ?_, ?_, ?_⟩
  · rcases hdne with h1 | h2
    · exact Or.inr (Or.inl (fun hz => by
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h1 h
        · exact hp h))
    · exact Or.inr (Or.inr (fun hz => by
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h2 h
        · exact hp h))
  · exact int_elim2_id1 u0.1 d1 d2 u1.1 u2.1
  · rw [int_elim2_id2 u0.1 d1 d2 u1.1 u2.1 u0.2 u1.2 u2.2]
    exact hdeq

/-- Step 2 of integer Gaussian elimination: any 3 vectors in `ℤ²` are linearly dependent. -/
theorem three_vectors_in_z2_dependent (u0 u1 u2 : Int × Int) :
    ∃ c0 c1 c2 : Int,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * u0.1 + c1 * u1.1 + c2 * u2.1 = 0 ∧
      c0 * u0.2 + c1 * u1.2 + c2 * u2.2 = 0 := by
  by_cases h0 : u0.1 ≠ 0
  · exact three_vectors_in_z2_pivot0 u0 u1 u2 h0
  · by_cases h1 : u1.1 ≠ 0
    · obtain ⟨c1, c0, c2, hne, e1, e2⟩ := three_vectors_in_z2_pivot0 u1 u0 u2 h1
      refine ⟨c0, c1, c2, by rcases hne with h | h | h <;> simp [h], by omega, by omega⟩
    · have hz0 : u0.1 = 0 := Decidable.byContradiction h0
      have hz1 : u1.1 = 0 := Decidable.byContradiction h1
      obtain ⟨c0, c1, hne, hsum⟩ := two_vectors_in_z1_dependent u0.2 u1.2
      refine ⟨c0, c1, 0, by rcases hne with h | h <;> simp [h], ?_, ?_⟩
      · simp [hz0, hz1]
      · simp [hsum]

private theorem four_vectors_in_z3_pivot0 (u0 u1 u2 u3 : Int × Int × Int) (hp : u0.1 ≠ 0) :
    ∃ c0 c1 c2 c3 : Int,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      c0 * u0.1 + c1 * u1.1 + c2 * u2.1 + c3 * u3.1 = 0 ∧
      c0 * u0.2.1 + c1 * u1.2.1 + c2 * u2.2.1 + c3 * u3.2.1 = 0 ∧
      c0 * u0.2.2 + c1 * u1.2.2 + c2 * u2.2.2 + c3 * u3.2.2 = 0 := by
  obtain ⟨d1, d2, d3, hdne, heq1, heq2⟩ :=
    three_vectors_in_z2_dependent
      (u0.1 * u1.2.1 - u1.1 * u0.2.1, u0.1 * u1.2.2 - u1.1 * u0.2.2)
      (u0.1 * u2.2.1 - u2.1 * u0.2.1, u0.1 * u2.2.2 - u2.1 * u0.2.2)
      (u0.1 * u3.2.1 - u3.1 * u0.2.1, u0.1 * u3.2.2 - u3.1 * u0.2.2)
  refine ⟨-(d1 * u1.1 + d2 * u2.1 + d3 * u3.1), d1 * u0.1, d2 * u0.1, d3 * u0.1, ?_, ?_, ?_, ?_⟩
  · rcases hdne with h1 | h2 | h3
    · exact Or.inr (Or.inl (fun hz => by
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h1 h
        · exact hp h))
    · exact Or.inr (Or.inr (Or.inl (fun hz => by
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h2 h
        · exact hp h)))
    · exact Or.inr (Or.inr (Or.inr (fun hz => by
        rcases Int.mul_eq_zero.mp hz with h | h
        · exact h3 h
        · exact hp h)))
  · exact int_elim3_id1 u0.1 d1 d2 d3 u1.1 u2.1 u3.1
  · rw [int_elim3_id2 u0.1 d1 d2 d3 u1.1 u2.1 u3.1 u0.2.1 u1.2.1 u2.2.1 u3.2.1]
    exact heq1
  · rw [int_elim3_id2 u0.1 d1 d2 d3 u1.1 u2.1 u3.1 u0.2.2 u1.2.2 u2.2.2 u3.2.2]
    exact heq2

/-- Step 3 of integer Gaussian elimination: any 4 vectors in `ℤ³` are linearly dependent over `ℤ`. -/
theorem four_vectors_in_z3_dependent (u0 u1 u2 u3 : Int × Int × Int) :
    ∃ c0 c1 c2 c3 : Int,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      c0 * u0.1 + c1 * u1.1 + c2 * u2.1 + c3 * u3.1 = 0 ∧
      c0 * u0.2.1 + c1 * u1.2.1 + c2 * u2.2.1 + c3 * u3.2.1 = 0 ∧
      c0 * u0.2.2 + c1 * u1.2.2 + c2 * u2.2.2 + c3 * u3.2.2 = 0 := by
  by_cases h0 : u0.1 ≠ 0
  · exact four_vectors_in_z3_pivot0 u0 u1 u2 u3 h0
  · by_cases h1 : u1.1 ≠ 0
    · obtain ⟨c1, c0, c2, c3, hne, e1, e2, e3⟩ := four_vectors_in_z3_pivot0 u1 u0 u2 u3 h1
      refine ⟨c0, c1, c2, c3, by rcases hne with h | h | h | h <;> simp [h],
              by omega, by omega, by omega⟩
    · by_cases h2 : u2.1 ≠ 0
      · obtain ⟨c2, c0, c1, c3, hne, e1, e2, e3⟩ := four_vectors_in_z3_pivot0 u2 u0 u1 u3 h2
        refine ⟨c0, c1, c2, c3, by rcases hne with h | h | h | h <;> simp [h],
                by omega, by omega, by omega⟩
      · have hz0 : u0.1 = 0 := Decidable.byContradiction h0
        have hz1 : u1.1 = 0 := Decidable.byContradiction h1
        have hz2 : u2.1 = 0 := Decidable.byContradiction h2
        obtain ⟨c0, c1, c2, hne, e2, e3⟩ :=
          three_vectors_in_z2_dependent (u0.2.1, u0.2.2) (u1.2.1, u1.2.2) (u2.2.1, u2.2.2)
        refine ⟨c0, c1, c2, 0, by rcases hne with h | h | h <;> simp [h], ?_, ?_, ?_⟩
        · simp [hz0, hz1, hz2]
        · simp [e2]
        · simp [e3]

/-- **Rank-4 obstruction for a 2-bit wire pair:** `bitPairEqMat = I_4` cannot be factored
    through inner dimension 3 over `ℤ`. Combined with `f3CodeEqMat_factors_rank3`, this
    proves why pinning the high bit of every `𝔽_3` entry is mandatory for `(H-np)`. -/
theorem bitPairEqMat_no_rank3_factorization (L R : Nat → Nat → Int) :
    ¬ (∀ i, i < 4 → ∀ j, j < 4 →
        bitPairEqMat i j = L i 0 * R 0 j + L i 1 * R 1 j + L i 2 * R 2 j) := by
  intro hfac
  obtain ⟨c0, c1, c2, c3, hne, h0, h1, h2⟩ :=
    four_vectors_in_z3_dependent
      (L 0 0, L 0 1, L 0 2) (L 1 0, L 1 1, L 1 2)
      (L 2 0, L 2 1, L 2 2) (L 3 0, L 3 1, L 3 2)
  have hzero : ∀ j, j < 4 →
      c0 * bitPairEqMat 0 j + c1 * bitPairEqMat 1 j +
      c2 * bitPairEqMat 2 j + c3 * bitPairEqMat 3 j = 0 := by
    intro j hj
    rw [hfac 0 (by decide) j hj, hfac 1 (by decide) j hj,
        hfac 2 (by decide) j hj, hfac 3 (by decide) j hj]
    have hrearr :
        c0 * (L 0 0 * R 0 j + L 0 1 * R 1 j + L 0 2 * R 2 j) +
        c1 * (L 1 0 * R 0 j + L 1 1 * R 1 j + L 1 2 * R 2 j) +
        c2 * (L 2 0 * R 0 j + L 2 1 * R 1 j + L 2 2 * R 2 j) +
        c3 * (L 3 0 * R 0 j + L 3 1 * R 1 j + L 3 2 * R 2 j) =
        (c0 * L 0 0 + c1 * L 1 0 + c2 * L 2 0 + c3 * L 3 0) * R 0 j +
        (c0 * L 0 1 + c1 * L 1 1 + c2 * L 2 1 + c3 * L 3 1) * R 1 j +
        (c0 * L 0 2 + c1 * L 1 2 + c2 * L 2 2 + c3 * L 3 2) * R 2 j := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      omega
    rw [hrearr, h0, h1, h2]
    simp
  have hc0 : c0 = 0 := by
    have := hzero 0 (by decide)
    simp [bitPairEqMat] at this
    exact this
  have hc1 : c1 = 0 := by
    have := hzero 1 (by decide)
    simp [bitPairEqMat] at this
    exact this
  have hc2 : c2 = 0 := by
    have := hzero 2 (by decide)
    simp [bitPairEqMat] at this
    exact this
  have hc3 : c3 = 0 := by
    have := hzero 3 (by decide)
    simp [bitPairEqMat] at this
    exact this
  rcases hne with h | h | h | h
  · exact h hc0
  · exact h hc1
  · exact h hc2
  · exact h hc3

/-! ### §2. 3-Stage Trivalent XOR/Pass Switch Gadget (6 Trivalent Vertices, Exact `ℤ`-Tensor) -/

/-- Arity-3 copy vertex `δ(x, y, z) ∈ {0, 1} ⊆ ℤ`. -/
def trivalentCopy (x y z : Bool) : Int :=
  if x == y && y == z then 1 else 0

/-- Arity-3 active vertex table: XOR when `sw = true`, pass-first-input when `sw = false`. -/
def trivalentActive (sw : Bool) (a b out : Bool) : Int :=
  let target := if sw then xor a b else a
  if out == target then 1 else 0

/-- Single stage of the 3-stage trivalent switch gadget (`2` trivalent vertices:
    one copy vertex on the untouched wire and one XOR/pass vertex updating the other wire).
    Updates the first wire from `(a, b)` to `(out1, b)`. -/
def trivalentStageWeight (sw : Bool) (a b out1 out2 : Bool) : Int :=
  -- Copy vertex takes `b`, outputs `(out2, bCopy)` summed over `bCopy : Bool`,
  -- active vertex takes `(a, bCopy)` and outputs `out1`.
  trivalentCopy b out2 false * trivalentActive sw a false out1 +
  trivalentCopy b out2 true  * trivalentActive sw a true  out1

/-- Exact integer tensor contraction of the 3-stage trivalent switch gadget
    (`6` trivalent vertices: stage 1 updates `u`, stage 2 updates `v`, stage 3 updates `u`).
    All entries are in `{0, 1} ⊆ ℤ`, so this exact contraction holds over every field. -/
def trivalentSwitchTensor (sw : Bool) (u v u' v' : Bool) : Int :=
  -- Sum over the 2-bit intermediate state `(u1, v1)` after stage 1,
  -- and `(u2, v2)` after stage 2 (stage 2 updates the second wire, so arguments swap).
  let s1 := fun u1 v1 => trivalentStageWeight sw u v u1 v1
  let s2 := fun u1 v1 u2 v2 => trivalentStageWeight sw v1 u1 v2 u2
  let s3 := fun u2 v2 => trivalentStageWeight sw u2 v2 u' v'
  -- Explicit sum over all 16 intermediate states `(u1, v1, u2, v2) ∈ Bool^4`:
  (s1 false false * (s2 false false false false * s3 false false +
                     s2 false false false true  * s3 false true  +
                     s2 false false true  false * s3 true  false +
                     s2 false false true  true  * s3 true  true) +
   s1 false true  * (s2 false true  false false * s3 false false +
                     s2 false true  false true  * s3 false true  +
                     s2 false true  true  false * s3 true  false +
                     s2 false true  true  true  * s3 true  true) +
   s1 true  false * (s2 true  false false false * s3 false false +
                     s2 true  false false true  * s3 false true  +
                     s2 true  false true  false * s3 true  false +
                     s2 true  false true  true  * s3 true  true) +
   s1 true  true  * (s2 true  true  false false * s3 false false +
                     s2 true  true  false true  * s3 false true  +
                     s2 true  true  true  false * s3 true  false +
                     s2 true  true  true  true  * s3 true  true))

/-- Functional evaluation of the 3-stage trivalent switch gadget (`6` trivalent vertices). -/
def switchGadget (sw : Bool) (p : Bool × Bool) : Bool × Bool :=
  let u1 := if sw then xor p.1 p.2 else p.1
  let v1 := if sw then xor p.2 u1 else p.2
  let u2 := if sw then xor u1 v1 else u1
  (u2, v1)

theorem trivalentSwitchTensor_pass (u v u' v' : Bool) :
    trivalentSwitchTensor false u v u' v' = if u' == u && v' == v then 1 else 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> decide

theorem trivalentSwitchTensor_swap (u v u' v' : Bool) :
    trivalentSwitchTensor true u v u' v' = if u' == v && v' == u then 1 else 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> decide

theorem switchGadget_pass (u v : Bool) :
    switchGadget false (u, v) = (u, v) := by
  cases u <;> cases v <;> rfl

theorem switchGadget_swap (u v : Bool) :
    switchGadget true (u, v) = (v, u) := by
  cases u <;> cases v <;> rfl

theorem trivalentSwitchTensor_eq_switchGadget (sw u v u' v' : Bool) :
    trivalentSwitchTensor sw u v u' v' =
      if switchGadget sw (u, v) == (u', v') then 1 else 0 := by
  cases sw <;> cases u <;> cases v <;> cases u' <;> cases v' <;> decide

/-- Number of trivalent vertices in one switch gadget: 3 stages × 2 vertices/stage = 6. -/
def switchTrivalentVertices : Nat := 6

/-! ### §3. Lemma 2: Constructive Beneš Rearrangeability for ALL `r = 2^m` & `3r(2m-1)` Ceiling -/

/-- Elementary finite pigeonhole principle on `Nat`:
    any function `f : {0, ..., N} → {0, ..., N - 1}` has a collision `a < b ≤ N`. -/
theorem pigeonhole_lt_nat (N : Nat) :
    ∀ (f : Nat → Nat), (∀ i, i ≤ N → f i < N) →
      ∃ a b, a < b ∧ b ≤ N ∧ f a = f b := by
  induction N with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    intro f hf
    -- Check whether any `i ≤ N` maps to `N`.
    -- Actually, find if there are two indices `≤ N + 1` mapping to `N`, or remove `N`.
    -- We decide existence of `j ≤ N` with `f j = N` by scanning a finite `List.range (N + 1)`.
    by_cases hhit : ∃ j, j ≤ N ∧ f j = N
    · obtain ⟨j, hjLe, hjEq⟩ := hhit
      by_cases hlast : f (N + 1) = N
      · exact ⟨j, N + 1, by omega, Nat.le_refl _, by rw [hjEq, hlast]⟩
      · -- Define `g` on `{0, ..., N}` by replacing slot `j` with `f (N + 1)` (which is `< N`).
        let g : Nat → Nat := fun i => if i == j then f (N + 1) else f i
        by_cases hsecond : ∃ i, i ≤ N ∧ i ≠ j ∧ f i = N
        · obtain ⟨i, hiLe, hij, hiEq⟩ := hsecond
          by_cases hlt : i < j
          · exact ⟨i, j, hlt, by omega, by rw [hiEq, hjEq]⟩
          · exact ⟨j, i, by omega, by omega, by rw [hjEq, hiEq]⟩
        · have hgLt : ∀ i, i ≤ N → g i < N := by
            intro i hi
            dsimp only [g]
            by_cases hij : i = j
            · subst hij
              have h1 : f (N + 1) < N + 1 := hf (N + 1) (Nat.le_refl _)
              simp
              omega
            · have hne : (i == j) = false := beq_false_of_ne hij
              simp [hne]
              have h1 : f i < N + 1 := hf i (by omega)
              have h2 : f i ≠ N := fun heq => hsecond ⟨i, hi, hij, heq⟩
              omega
          obtain ⟨a, b, hab, hbLe, hgab⟩ := ih g hgLt
          by_cases haj : a = j
          · subst haj
            have hbj : (b == a) = false := beq_false_of_ne (by omega)
            dsimp only [g] at hgab
            simp [hbj] at hgab
            exact ⟨b, N + 1, by omega, Nat.le_refl _, hgab.symm⟩
          · by_cases hbj : b = j
            · subst hbj
              have haj' : (a == b) = false := beq_false_of_ne (by omega)
              dsimp only [g] at hgab
              simp [haj'] at hgab
              exact ⟨a, N + 1, by omega, Nat.le_refl _, hgab⟩
            · have ha' : (a == j) = false := beq_false_of_ne haj
              have hb' : (b == j) = false := beq_false_of_ne hbj
              dsimp only [g] at hgab
              simp [ha', hb'] at hgab
              exact ⟨a, b, hab, by omega, hgab⟩
    · -- No `i ≤ N` has `f i = N`, so `f` restricts to `{0, ..., N} → {0, ..., N - 1}`!
      have hfLt : ∀ i, i ≤ N → f i < N := by
        intro i hi
        have h1 : f i < N + 1 := hf i (by omega)
        have h2 : f i ≠ N := fun heq => hhit ⟨i, hi, heq⟩
        omega
      obtain ⟨a, b, hab, hbLe, hfab⟩ := ih f hfLt
      exact ⟨a, b, hab, by omega, hfab⟩

/-- Composition `γ := β ∘ α` of two fixed-point-free involutions is a bijection with inverse `α ∘ β`. -/
theorem gamma_is_bijection {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β) :
    IsBijection N (fun x => β (α x)) (fun x => α (β x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; exact hβ.map_lt _ (hα.map_lt x hx)
  · intro y hy; exact hα.map_lt _ (hβ.map_lt y hy)
  · intro x hx; rw [hβ.invol _ (hα.map_lt x hx), hα.invol x hx]
  · intro y hy; rw [hα.invol _ (hβ.map_lt y hy), hβ.invol y hy]

/-- Key algebraic conjugation identity: `α (γ^[t] x) = γInv^[t] (α x)`. -/
theorem alpha_iter_gamma {N : Nat} {α β : Nat → Nat}
    (_hα : IsFpfInvolution N α) (_hβ : IsFpfInvolution N β) (t x : Nat) (_hx : x < N) :
    α (iterN (fun y => β (α y)) t x) = iterN (fun y => α (β y)) t (α x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterN, iterN, ← ih]

/-- **6-line alternating-involution parity obstruction:**
    For ANY two fixed-point-free involutions `α, β` on `{0, ..., N - 1}` and any `s < N`,
    `γ^[k] s ≠ α s` for EVERY `k : Nat` (where `γ = β ∘ α`).
    - If `k = 2j`, then `y = γ^[j] s` would be a fixed point of `α`.
    - If `k = 2j + 1`, then `y = α (γ^[j] s)` would be a fixed point of `β`. -/
theorem involution_no_cross_hit {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β)
    (s k : Nat) (hs : s < N) :
    iterN (fun y => β (α y)) k s ≠ α s := by
  intro heq
  let γ := fun y => β (α y)
  let γInv := fun y => α (β y)
  have hγ : IsBijection N γ γInv := gamma_is_bijection hα hβ
  have hhalf : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hhalf with heven | hodd
  · let j := k / 2
    have h2j : iterN γ (j + j) s = α s := by
      have : j + j = k := by omega
      rw [this]; exact heq
    have hlt : iterN γ j s < N := iterN_lt hγ.map_lt j s hs
    have hfix : α (iterN γ j s) = iterN γ j s := by
      rw [alpha_iter_gamma hα hβ j s hs, ← h2j, iterN_add]
      exact iterN_inv_cancel hγ j (iterN γ j s) hlt
    exact hα.no_fixed _ hlt hfix
  · let j := k / 2
    have h2j1 : iterN γ (j + (j + 1)) s = α s := by
      have : j + (j + 1) = k := by omega
      rw [this]; exact heq
    have hlt : iterN γ j s < N := iterN_lt hγ.map_lt j s hs
    have hlt1 : iterN γ (j + 1) s < N := iterN_lt hγ.map_lt (j + 1) s hs
    have hαeq : α (iterN γ j s) = iterN γ (j + 1) s := by
      rw [alpha_iter_gamma hα hβ j s hs, ← h2j1, iterN_add]
      exact iterN_inv_cancel hγ j (iterN γ (j + 1) s) hlt1
    have hfix : β (α (iterN γ j s)) = α (iterN γ j s) := by
      have h1 : β (α (iterN γ j s)) = iterN γ (j + 1) s := rfl
      rw [h1, ← hαeq]
    exact hβ.no_fixed _ (hα.map_lt _ hlt) hfix

/-- Disjointness of even and odd alternating orbits: `γ^[u] s ≠ α (γ^[t] s)` for all `t, u`. -/
theorem involution_orbit_disjoint {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β)
    (s t u : Nat) (hs : s < N) :
    iterN (fun y => β (α y)) u s ≠ α (iterN (fun y => β (α y)) t s) := by
  intro heq
  let γ := fun y => β (α y)
  let γInv := fun y => α (β y)
  have hγ : IsBijection N γ γInv := gamma_is_bijection hα hβ
  rw [alpha_iter_gamma hα hβ t s hs] at heq
  have hαs : α s < N := hα.map_lt s hs
  have hhit : iterN γ (t + u) s = α s := by
    rw [iterN_add, heq, iterN_cancel_inv hγ t (α s) hαs]
  exact involution_no_cross_hit hα hβ s (t + u) hs hhit

/-- Every bijection `γ` on `{0, ..., N - 1}` has period `p` (`1 ≤ p ≤ N`) at any `s < N`. -/
theorem bijection_orbit_period {N : Nat} {γ γInv : Nat → Nat}
    (hγ : IsBijection N γ γInv) (s : Nat) (hs : s < N) :
    ∃ p, 1 ≤ p ∧ p ≤ N ∧ iterN γ p s = s := by
  have hlt : ∀ i, i ≤ N → iterN γ i s < N :=
    fun i _ => iterN_lt hγ.map_lt i s hs
  obtain ⟨a, b, hab, hbLe, heq⟩ := pigeonhole_lt_nat N (fun i => iterN γ i s) hlt
  refine ⟨b - a, by omega, by omega, ?_⟩
  have hba : a + (b - a) = b := by omega
  have h1 : iterN γ a (iterN γ (b - a) s) = iterN γ a s := by
    rw [← iterN_add, hba, heq.symm]
  have h2 := congrArg (iterN γInv a) h1
  rw [iterN_inv_cancel hγ a (iterN γ (b - a) s) (iterN_lt hγ.map_lt (b - a) s hs),
      iterN_inv_cancel hγ a s hs] at h2
  exact h2

/-- Period reduction: if `iterN γ p s = s`, then `iterN γ (q * p + r) s = iterN γ r s`. -/
theorem iterN_period_mul_add (γ : Nat → Nat) (p s : Nat) (hp : iterN γ p s = s) :
    ∀ q r, iterN γ (q * p + r) s = iterN γ r s := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have hsplit : (q + 1) * p + r = (q * p + r) + p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsplit, iterN_add, hp, ih r]

/-- Finite-range orbit closure under `γ`: any `iterN γ t s` equals `iterN γ t' s` for some `t' < N`. -/
theorem orbit_hit_within_N {N : Nat} {γ γInv : Nat → Nat}
    (hγ : IsBijection N γ γInv) (s t : Nat) (hs : s < N) :
    ∃ t', t' < N ∧ iterN γ t' s = iterN γ t s := by
  obtain ⟨p, hp1, hpN, hper⟩ := bijection_orbit_period hγ s hs
  refine ⟨t % p, by
    have : t % p < p := Nat.mod_lt t (by omega)
    omega, ?_⟩
  have hdiv : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
  have hdiv' : t = (t / p) * p + t % p := by rw [Nat.mul_comm]; exact hdiv
  conv => rhs; rw [hdiv']
  exact (iterN_period_mul_add γ p s hper (t / p) (t % p)).symm

/-- Finite-range orbit closure under `γInv`: `γInv (iterN γ t s)` also lies in `{γ^[t'] s | t' < N}`. -/
theorem orbit_inv_hit_within_N {N : Nat} {γ γInv : Nat → Nat}
    (hγ : IsBijection N γ γInv) (s t : Nat) (hs : s < N) :
    ∃ t', t' < N ∧ iterN γ t' s = γInv (iterN γ t s) := by
  obtain ⟨p, hp1, hpN, hper⟩ := bijection_orbit_period hγ s hs
  have hstep : γInv (iterN γ t s) = iterN γ (t + (p - 1)) s := by
    have h1 : γ (iterN γ (t + (p - 1)) s) = iterN γ (t + p) s := by
      have : t + (p - 1) + 1 = t + p := by omega
      change iterN γ (t + (p - 1) + 1) s = iterN γ (t + p) s
      rw [this]
    have h2 : iterN γ (t + p) s = iterN γ t s := by
      rw [iterN_add, hper]
    rw [← h2, ← h1]
    exact hγ.left_inv _ (iterN_lt hγ.map_lt (t + (p - 1)) s hs)
  rw [hstep]
  exact orbit_hit_within_N hγ s (t + (p - 1)) hs

/-- Decidable check whether `x` is in `{γ^[t] s | t < n}`. -/
def inOrbitUpTo (γ : Nat → Nat) (s x : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => (iterN γ k s == x) || inOrbitUpTo γ s x k

theorem inOrbitUpTo_true_iff (γ : Nat → Nat) (s x n : Nat) :
    inOrbitUpTo γ s x n = true ↔ ∃ t, t < n ∧ iterN γ t s = x := by
  induction n with
  | zero =>
    simp [inOrbitUpTo]
  | succ k ih =>
    simp only [inOrbitUpTo, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (heq | ⟨t, ht, h⟩)
      · exact ⟨k, by omega, heq⟩
      · exact ⟨t, by omega, h⟩
    · rintro ⟨t, ht, h⟩
      by_cases htk : t = k
      · subst htk; exact Or.inl h
      · exact Or.inr ⟨t, by omega, h⟩

/-- Decidable check whether `x` is in the even orbit `O_even(s)` or odd orbit `O_odd(s)`. -/
def inEvenOrbit (N : Nat) (γ : Nat → Nat) (s x : Nat) : Bool :=
  inOrbitUpTo γ s x N

def inOddOrbit (N : Nat) (α γ : Nat → Nat) (s x : Nat) : Bool :=
  inOrbitUpTo γ s (α x) N

theorem inEvenOrbit_iff {N : Nat} (γ : Nat → Nat) (s x : Nat) :
    inEvenOrbit N γ s x = true ↔ ∃ t, t < N ∧ iterN γ t s = x :=
  inOrbitUpTo_true_iff γ s x N

/-- Clean version with `hs : s < N` and `hγ : ∀ y < N, γ y < N`. -/
theorem inOddOrbit_iff_lt {N : Nat} {α γ : Nat → Nat}
    (hα : IsFpfInvolution N α) (hγlt : ∀ y, y < N → γ y < N)
    (s x : Nat) (hs : s < N) (hx : x < N) :
    inOddOrbit N α γ s x = true ↔ ∃ t, t < N ∧ α (iterN γ t s) = x := by
  unfold inOddOrbit
  rw [inOrbitUpTo_true_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [h, hα.invol x hx]
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    have hlt : iterN γ t s < N := iterN_lt hγlt t s hs
    rw [← h, hα.invol _ hlt]

/-- Color one alternating `(α, β)`-component starting from seed `s`:
    `O_even(s) ↦ false`, `O_odd(s) ↦ true`. -/
def colorComponent (N : Nat) (α γ : Nat → Nat) (s : Nat) (c : Nat → Option Bool) :
    Nat → Option Bool :=
  fun x =>
    match c x with
    | some b => some b
    | none =>
      if inEvenOrbit N γ s x then some false
      else if inOddOrbit N α γ s x then some true
      else none

/-- Iteratively color all components intersecting `{0, ..., k - 1}`. -/
def colorUpTo (N : Nat) (α γ : Nat → Nat) : Nat → (Nat → Option Bool)
  | 0 => fun _ => none
  | k + 1 =>
    let prev := colorUpTo N α γ k
    match prev k with
    | some _ => prev
    | none => colorComponent N α γ k prev

/-- Proper partial alternating 2-coloring invariant. -/
def ProperPartialColoring (N : Nat) (α β : Nat → Nat) (c : Nat → Option Bool) : Prop :=
  (∀ x, x < N → (c x = none ↔ c (α x) = none) ∧
                (∀ b, c x = some b → c (α x) = some (!b))) ∧
  (∀ x, x < N → (c x = none ↔ c (β x) = none) ∧
                (∀ b, c x = some b → c (β x) = some (!b)))

theorem colorComponent_preserves_proper {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β)
    (s : Nat) (hs : s < N) (c : Nat → Option Bool)
    (hprop : ProperPartialColoring N α β c) :
    ProperPartialColoring N α β (colorComponent N α (fun y => β (α y)) s c) := by
  let γ := fun y => β (α y)
  let γInv := fun y => α (β y)
  have hγ : IsBijection N γ γInv := gamma_is_bijection hα hβ
  have hdisj : ∀ x, x < N →
      ¬ (inEvenOrbit N γ s x = true ∧ inOddOrbit N α γ s x = true) := by
    intro x hx ⟨he, ho⟩
    rw [inEvenOrbit_iff] at he
    rw [inOddOrbit_iff_lt hα hγ.map_lt s x hs hx] at ho
    obtain ⟨u, _, hu⟩ := he
    obtain ⟨t, _, ht⟩ := ho
    exact involution_orbit_disjoint hα hβ s t u hs (hu.trans ht.symm)
  -- `α` swaps `inEvenOrbit` and `inOddOrbit`:
  have hα_even_odd : ∀ x, x < N →
      (inEvenOrbit N γ s (α x) = inOddOrbit N α γ s x) ∧
      (inOddOrbit N α γ s (α x) = inEvenOrbit N γ s x) := by
    intro x hx
    constructor
    · rfl
    · unfold inOddOrbit inEvenOrbit
      rw [hα.invol x hx]
  -- `β` swaps `inEvenOrbit` and `inOddOrbit`:
  have hβ_even_odd : ∀ x, x < N →
      (inEvenOrbit N γ s (β x) = inOddOrbit N α γ s x) ∧
      (inOddOrbit N α γ s (β x) = inEvenOrbit N γ s x) := by
    intro x hx
    have hβx : β x < N := hβ.map_lt x hx
    constructor
    · apply Bool.eq_iff_iff.mpr
      rw [inEvenOrbit_iff, inOddOrbit_iff_lt hα hγ.map_lt s x hs hx]
      constructor
      · rintro ⟨t, _, ht⟩
        obtain ⟨t', ht', ht'eq⟩ := orbit_inv_hit_within_N hγ s t hs
        refine ⟨t', ht', ?_⟩
        rw [ht'eq, ht]
        dsimp only [γInv]
        rw [hα.invol _ (hβ.map_lt _ hβx), hβ.invol x hx]
      · rintro ⟨t, _, ht⟩
        obtain ⟨t', ht', ht'eq⟩ := orbit_hit_within_N hγ s (t + 1) hs
        refine ⟨t', ht', ?_⟩
        rw [ht'eq, iterN]
        dsimp only [γ]
        rw [ht]
    · apply Bool.eq_iff_iff.mpr
      rw [inOddOrbit_iff_lt hα hγ.map_lt s (β x) hs hβx, inEvenOrbit_iff]
      constructor
      · rintro ⟨t, _, ht⟩
        obtain ⟨t', ht', ht'eq⟩ := orbit_hit_within_N hγ s (t + 1) hs
        refine ⟨t', ht', ?_⟩
        rw [ht'eq, iterN]
        dsimp only [γ]
        rw [ht, hβ.invol x hx]
      · rintro ⟨t, _, ht⟩
        obtain ⟨t', ht', ht'eq⟩ := orbit_inv_hit_within_N hγ s t hs
        refine ⟨t', ht', ?_⟩
        rw [ht'eq, ht]
        dsimp only [γInv]
        rw [hα.invol _ hβx]
  -- Helper proving the invariant for any involution `f` swapping `inEvenOrbit` and `inOddOrbit`:
  have hstep : ∀ (f : Nat → Nat),
      (∀ x, x < N → f x < N) →
      (∀ x, x < N → (c x = none ↔ c (f x) = none) ∧ (∀ b, c x = some b → c (f x) = some (!b))) →
      (∀ x, x < N →
        inEvenOrbit N γ s (f x) = inOddOrbit N α γ s x ∧
        inOddOrbit N α γ s (f x) = inEvenOrbit N γ s x) →
      ∀ x, x < N →
        (colorComponent N α γ s c x = none ↔ colorComponent N α γ s c (f x) = none) ∧
        (∀ b, colorComponent N α γ s c x = some b → colorComponent N α γ s c (f x) = some (!b)) := by
    intro f hflt hfprop hfswap x hx
    unfold colorComponent
    cases hcx : c x with
    | some b =>
      have hcfx : c (f x) = some (!b) := (hfprop x hx).2 b hcx
      rw [hcfx]
      refine ⟨by simp, fun b' hb' => ?_⟩
      cases hb'
      rfl
    | none =>
      have hcfx : c (f x) = none := (hfprop x hx).1.mp hcx
      rw [hcfx]
      have ⟨hfe, hfo⟩ := hfswap x hx
      rw [hfe, hfo]
      cases he : inEvenOrbit N γ s x <;> cases ho : inOddOrbit N α γ s x
      · simp
      · simp
      · simp
      · exfalso; exact hdisj x hx ⟨he, ho⟩
  exact ⟨hstep α hα.map_lt hprop.1 hα_even_odd, hstep β hβ.map_lt hprop.2 hβ_even_odd⟩

theorem colorUpTo_spec {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β) :
    ∀ k, k ≤ N →
      ProperPartialColoring N α β (colorUpTo N α (fun y => β (α y)) k) ∧
      (∀ x, x < k → (colorUpTo N α (fun y => β (α y)) k x).isSome = true) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨?_, ?_⟩, fun x hx => by omega⟩
    · intro x _; exact ⟨Iff.rfl, fun _ h => by cases h⟩
    · intro x _; exact ⟨Iff.rfl, fun _ h => by cases h⟩
  | succ k ih =>
    intro hk
    have ⟨hprop, hcov⟩ := ih (by omega)
    let γ := fun y => β (α y)
    have hstep : colorUpTo N α γ (k + 1) =
        match colorUpTo N α γ k k with
        | some _ => colorUpTo N α γ k
        | none => colorComponent N α γ k (colorUpTo N α γ k) := rfl
    change ProperPartialColoring N α β (colorUpTo N α γ (k + 1)) ∧
           (∀ x, x < k + 1 → (colorUpTo N α γ (k + 1) x).isSome = true)
    rw [hstep]
    cases hpk : colorUpTo N α γ k k with
    | some b =>
      refine ⟨hprop, fun x hx => ?_⟩
      by_cases hxk : x = k
      · subst hxk; simp [hpk]
      · exact hcov x (by omega)
    | none =>
      refine ⟨colorComponent_preserves_proper hα hβ k (by omega) _ hprop, fun x hx => ?_⟩
      dsimp only
      unfold colorComponent
      dsimp only
      by_cases hxk : x = k
      · subst hxk
        rw [hpk]
        have hself : inEvenOrbit N γ x x = true := by
          rw [inEvenOrbit_iff]
          exact ⟨0, by omega, rfl⟩
        simp [hself]
      · have hsome : (colorUpTo N α γ k x).isSome = true := hcov x (by omega)
        cases hpx : colorUpTo N α γ k x with
        | some b => rfl
        | none => simp [hpx] at hsome

/-- Explicit constructive alternating 2-coloring of any two fixed-point-free involutions on `{0, ..., N - 1}`. -/
def twoColorInvolutions (N : Nat) (α β : Nat → Nat) (x : Nat) : Bool :=
  (colorUpTo N α (fun y => β (α y)) N x).getD false

/-- **Constructive 2-Coloring Theorem for Fixed-Point-Free Involutions:**
    For ANY two fixed-point-free involutions `α, β` on `{0, ..., N - 1}`,
    `col := twoColorInvolutions N α β` satisfies `col (α x) = !col x` and `col (β x) = !col x`
    for EVERY `x < N`. -/
theorem twoColorInvolutions_spec {N : Nat} {α β : Nat → Nat}
    (hα : IsFpfInvolution N α) (hβ : IsFpfInvolution N β) :
    ∀ x, x < N →
      twoColorInvolutions N α β (α x) = !(twoColorInvolutions N α β x) ∧
      twoColorInvolutions N α β (β x) = !(twoColorInvolutions N α β x) := by
  have ⟨hprop, hcov⟩ := colorUpTo_spec hα hβ N (Nat.le_refl N)
  intro x hx
  unfold twoColorInvolutions
  have hsome := hcov x hx
  cases hcx : colorUpTo N α (fun y => β (α y)) N x with
  | none => simp [hcx] at hsome
  | some b =>
    have hαx := (hprop.1 x hx).2 b hcx
    have hβx := (hprop.2 x hx).2 b hcx
    simp [hαx, hβx]

/-- Bit-flip partner `x ⊕ 1` (pairs `2k` with `2k + 1`). -/
def pairPartner (x : Nat) : Nat :=
  if x % 2 == 0 then x + 1 else x - 1

theorem pairPartner_is_fpf_involution (half : Nat) :
    IsFpfInvolution (2 * half) pairPartner := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold pairPartner
    by_cases h : x % 2 = 0
    · simp [h]; omega
    · have h1 : (x % 2 == 0) = false := beq_false_of_ne h
      simp [h1]; omega
  · intro x _
    unfold pairPartner
    by_cases h : x % 2 = 0
    · have h1 : ((x + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      simp [h, h1]
    · have h1 : (x % 2 == 0) = false := beq_false_of_ne h
      have h2 : ((x - 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      simp [h1, h2]; omega
  · intro x _
    unfold pairPartner
    by_cases h : x % 2 = 0
    · simp [h]
    · have h1 : (x % 2 == 0) = false := beq_false_of_ne h
      simp [h1]; omega

theorem outputPartner_is_fpf_involution (half : Nat) (π πInv : Nat → Nat)
    (hπ : IsBijection (2 * half) π πInv) :
    IsFpfInvolution (2 * half) (fun x => πInv (pairPartner (π x))) := by
  have hp := pairPartner_is_fpf_involution half
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hπ.inv_lt _ (hp.map_lt _ (hπ.map_lt x hx))
  · intro x hx
    rw [hπ.right_inv _ (hp.map_lt _ (hπ.map_lt x hx)),
        hp.invol _ (hπ.map_lt x hx), hπ.left_inv x hx]
  · intro x hx heq
    have := congrArg π heq
    rw [hπ.right_inv _ (hp.map_lt _ (hπ.map_lt x hx))] at this
    exact hp.no_fixed _ (hπ.map_lt x hx) this

/-- Fixed Beneš network topology configuration on `r = 2^m` wires, where every switch is the
    6-vertex trivalent gadget `switchGadget`.
    - `m = 0`: `1` wire, `0` stages, `0` switches.
    - `m = 1`: `2` wires, `1` stage, `1` switch (`6` trivalent vertices).
    - `m + 2`: `2^{m+2}` wires, outer input switch layer (`2^{m+1}` switches), unshuffle into
      two `2^{m+1}`-wire Beneš subnetworks, shuffle, outer output switch layer (`2^{m+1}` switches). -/
inductive BenesConfig : Nat → Type
  | wire : BenesConfig 0
  | single (sw : Bool) : BenesConfig 1
  | layer {m : Nat} (inSw : Nat → Bool)
      (top bot : BenesConfig (m + 1)) (outSw : Nat → Bool) : BenesConfig (m + 2)

/-- Number of switch stages of the Beneš topology on `r = 2^m` wires. -/
def benesStages : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => 1 + benesStages (m + 1) + 1

/-- Number of 2×2 switches in the Beneš topology on `r = 2^m` wires. -/
def benesSwitches : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 ^ (m + 1) + 2 * benesSwitches (m + 1) + 2 ^ (m + 1)

/-- Total trivalent vertices in the Beneš topology (`6` trivalent vertices per switch). -/
def benesTrivalentVertices (m : Nat) : Nat :=
  switchTrivalentVertices * benesSwitches m

/-- Exact closed-form formulas for Beneš stages, switches, and trivalent vertices for ALL `m ≥ 1`:
    - `stages = 2m - 1`
    - `switches = 2^{m - 1} · (2m - 1)`
    - `trivalent vertices = 3 · 2^m · (2m - 1)`. -/
theorem benes_counts_closed_form (m : Nat) (hm : 1 ≤ m) :
    benesStages m = 2 * m - 1 ∧
    benesSwitches m = 2 ^ (m - 1) * (2 * m - 1) ∧
    benesTrivalentVertices m = 3 * 2 ^ m * (2 * m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, rfl, rfl⟩
    | succ j =>
      have ⟨hSt, hSw, _⟩ := ih (by omega)
      have hSt' : benesStages (j + 2) = 2 * (j + 2) - 1 := by
        simp only [benesStages, hSt]; omega
      have hSw' : benesSwitches (j + 2) = 2 ^ (j + 1) * (2 * (j + 2) - 1) := by
        simp only [benesSwitches, hSw]
        have hsub : j + 1 - 1 = j := by omega
        have hsub2 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
        have hsub1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [hsub, hsub2, hsub1]
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
        rw [hpow]
        have h1 : 2 * (2 ^ j * (2 * j + 1)) = (2 * 2 ^ j) * (2 * j + 1) := by
          rw [Nat.mul_assoc]
        rw [h1]
        have h2 : 2 * 2 ^ j + 2 * 2 ^ j * (2 * j + 1) + 2 * 2 ^ j =
            2 * 2 ^ j * (1 + (2 * j + 1) + 1) := by
          simp only [Nat.mul_add, Nat.mul_one]
        have h3 : 1 + (2 * j + 1) + 1 = 2 * j + 3 := by omega
        rw [h2, h3]
      have hVert' : benesTrivalentVertices (j + 2) = 3 * 2 ^ (j + 2) * (2 * (j + 2) - 1) := by
        unfold benesTrivalentVertices switchTrivalentVertices
        rw [hSw']
        have hpow : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
        rw [hpow]
        have h6 : 6 * 2 ^ (j + 1) = 3 * (2 * 2 ^ (j + 1)) := by omega
        rw [← Nat.mul_assoc, h6]
      exact ⟨hSt', hSw', hVert'⟩

/-- Concrete benchmark check from the note: `r = 4` (`m = 2`) and `r = 8` (`m = 3`). -/
theorem benes_r4_r8_benchmarks :
    (benesStages 2 = 3 ∧ benesSwitches 2 = 6 ∧ benesTrivalentVertices 2 = 36) ∧
    (benesStages 3 = 5 ∧ benesSwitches 3 = 20 ∧ benesTrivalentVertices 3 = 120) := by
  decide

/-- Apply one layer of parallel 2×2 `switchGadget` switches to pairs `(2k, 2k + 1)`. -/
def applySwitchLayer (sw : Nat → Bool) (v : Nat → Bool) (y : Nat) : Bool :=
  let k := y / 2
  let out := switchGadget (sw k) (v (2 * k), v (2 * k + 1))
  if y % 2 == 0 then out.1 else out.2

theorem applySwitchLayer_even (sw : Nat → Bool) (v : Nat → Bool) (k : Nat) :
    applySwitchLayer sw v (2 * k) =
      if sw k then v (2 * k + 1) else v (2 * k) := by
  unfold applySwitchLayer
  have hd : 2 * k / 2 = k := by omega
  have hm : 2 * k % 2 = 0 := by omega
  rw [hd, hm]
  cases hsw : sw k
  · simp [hsw, switchGadget_pass]
  · simp [hsw, switchGadget_swap]

theorem applySwitchLayer_odd (sw : Nat → Bool) (v : Nat → Bool) (k : Nat) :
    applySwitchLayer sw v (2 * k + 1) =
      if sw k then v (2 * k) else v (2 * k + 1) := by
  unfold applySwitchLayer
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  rw [hd, hm]
  cases hsw : sw k
  · simp [hsw, switchGadget_pass]
  · simp [hsw, switchGadget_swap]

/-- Evaluate the fixed Beneš network on input bit vector `v : Nat → Bool`. -/
def evalBenes : {m : Nat} → BenesConfig m → (Nat → Bool) → (Nat → Bool)
  | 0, .wire, v => v
  | 1, .single sw, v => applySwitchLayer (fun _ => sw) v
  | _ + 2, .layer inSw top bot outSw, v =>
    let afterIn := applySwitchLayer inSw v
    let topIn := fun k => afterIn (2 * k)
    let botIn := fun k => afterIn (2 * k + 1)
    let topOut := evalBenes top topIn
    let botOut := evalBenes bot botIn
    let beforeOut := fun y => if y % 2 == 0 then topOut (y / 2) else botOut (y / 2)
    applySwitchLayer outSw beforeOut

/-- Helper: given a proper 2-coloring `col` of `pairPartner` and `outputPartner`, select the
    unique wire in pair `{2k, 2k + 1}` having color `target`. -/
def pickColoredInPair (col : Nat → Bool) (target : Bool) (k : Nat) : Nat :=
  if col (2 * k) == target then 2 * k else 2 * k + 1

theorem pickColoredInPair_spec (col : Nat → Bool) (half : Nat)
    (hcol : ∀ x, x < 2 * half → col (pairPartner x) = !col x)
    (target : Bool) (k : Nat) (hk : k < half) :
    pickColoredInPair col target k < 2 * half ∧
    pickColoredInPair col target k / 2 = k ∧
    col (pickColoredInPair col target k) = target := by
  unfold pickColoredInPair
  have hpartner : pairPartner (2 * k) = 2 * k + 1 := by
    unfold pairPartner
    have : (2 * k) % 2 = 0 := by omega
    simp [this]
  have hdiff : col (2 * k + 1) = !col (2 * k) := by
    rw [← hpartner]
    exact hcol (2 * k) (by omega)
  cases h : col (2 * k) <;> cases target <;> simp [h, hdiff] <;> omega

/-- Uniqueness of the wire in `{2k, 2k + 1}` with color `target`. -/
theorem pickColoredInPair_unique (col : Nat → Bool) (half : Nat)
    (hcol : ∀ x, x < 2 * half → col (pairPartner x) = !col x)
    (x : Nat) (hx : x < 2 * half) :
    pickColoredInPair col (col x) (x / 2) = x := by
  unfold pickColoredInPair
  let k := x / 2
  have hpartner : pairPartner (2 * k) = 2 * k + 1 := by
    unfold pairPartner
    have : (2 * k) % 2 = 0 := by omega
    simp [this]
  have hdiff : col (2 * k + 1) = !col (2 * k) := by
    rw [← hpartner]
    exact hcol (2 * k) (by omega)
  have hcase : x = 2 * k ∨ x = 2 * k + 1 := by omega
  rcases hcase with h0 | h1
  · have hd : x / 2 = k := rfl
    rw [hd, h0]
    simp
  · have hd : x / 2 = k := rfl
    rw [hd, h1, hdiff]
    cases h : col (2 * k) <;> simp [h]

/-- Build the Top (`target = false`) or Bottom (`target = true`) sub-permutation on `{0, ..., half - 1}`
    and prove it is a bijection. -/
theorem benes_sub_bijection (half : Nat) (π πInv : Nat → Nat)
    (hπ : IsBijection (2 * half) π πInv)
    (col : Nat → Bool)
    (hα : ∀ x, x < 2 * half → col (pairPartner x) = !col x)
    (hβ : ∀ x, x < 2 * half → col (πInv (pairPartner (π x))) = !col x)
    (target : Bool) :
    let outCol := fun y => col (πInv y)
    let subπ := fun k => π (pickColoredInPair col target k) / 2
    let subπInv := fun l => πInv (pickColoredInPair outCol target l) / 2
    IsBijection half subπ subπInv := by
  intro outCol subπ subπInv
  have houtCol : ∀ y, y < 2 * half → outCol (pairPartner y) = !outCol y := by
    intro y hy
    dsimp only [outCol]
    have hx := hβ (πInv y) (hπ.inv_lt y hy)
    rw [hπ.right_inv y hy] at hx
    exact hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    dsimp only [subπ]
    have ⟨hlt, _, _⟩ := pickColoredInPair_spec col half hα target k hk
    have hπlt := hπ.map_lt _ hlt
    omega
  · intro l hl
    dsimp only [subπInv]
    have ⟨hlt, _, _⟩ := pickColoredInPair_spec outCol half houtCol target l hl
    have hπlt := hπ.inv_lt _ hlt
    omega
  · intro k hk
    dsimp only [subπ, subπInv]
    let x := pickColoredInPair col target k
    have ⟨hxlt, hxdiv, hxcol⟩ := pickColoredInPair_spec col half hα target k hk
    have hylt : π x < 2 * half := hπ.map_lt x hxlt
    have hout : outCol (π x) = target := by
      dsimp only [outCol]
      rw [hπ.left_inv x hxlt]
      exact hxcol
    have huniq := pickColoredInPair_unique outCol half houtCol (π x) hylt
    rw [hout] at huniq
    change πInv (pickColoredInPair outCol target (π x / 2)) / 2 = k
    rw [huniq, hπ.left_inv x hxlt, hxdiv]
  · intro l hl
    dsimp only [subπ, subπInv]
    let y := pickColoredInPair outCol target l
    have ⟨hylt, hydiv, hycol⟩ := pickColoredInPair_spec outCol half houtCol target l hl
    have hxlt : πInv y < 2 * half := hπ.inv_lt y hylt
    have hcolx : col (πInv y) = target := hycol
    have huniq := pickColoredInPair_unique col half hα (πInv y) hxlt
    rw [hcolx] at huniq
    change π (pickColoredInPair col target (πInv y / 2)) / 2 = l
    rw [huniq, hπ.right_inv y hylt, hydiv]

/-- **Lemma 2 (Constructive Beneš Rearrangeability for ALL `r = 2^m`).**
    For EVERY `m : Nat` and EVERY permutation `π` of `r = 2^m` wires, there exists a
    switch-table assignment `cfg : BenesConfig m` of the fixed Beneš topology (using
    `3 · 2^m · (2m - 1)` trivalent vertices for `m ≥ 1`) whose evaluation routes every
    input wire `x` to output wire `π x` (equivalently `out[y] = in[π^{-1}(y)]`). -/
theorem benes_rearrangeable_all_pow2 :
    ∀ (m : Nat) (π πInv : Nat → Nat),
      IsBijection (2 ^ m) π πInv →
      ∃ cfg : BenesConfig m,
        ∀ (v : Nat → Bool) (y : Nat), y < 2 ^ m →
          evalBenes cfg v y = v (πInv y) := by
  intro m
  induction m with
  | zero =>
    intro π πInv hπ
    refine ⟨.wire, fun v y hy => ?_⟩
    have hy0 : y = 0 := by omega
    have hinv0 : πInv 0 = 0 := by
      have := hπ.inv_lt 0 (by decide)
      omega
    subst hy0
    simp [evalBenes, hinv0]
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case `m = 1` (`r = 2` wires, 1 switch = 6 trivalent vertices):
      intro π πInv hπ
      have h0lt : πInv 0 < 2 := hπ.inv_lt 0 (by decide)
      have h1lt : πInv 1 < 2 := hπ.inv_lt 1 (by decide)
      by_cases h0 : πInv 0 = 0
      · have h1 : πInv 1 = 1 := by
          have hne : πInv 1 ≠ 0 := by
            intro h
            have h1 := congrArg π h
            have h0' := congrArg π h0
            rw [hπ.right_inv 1 (by decide)] at h1
            rw [hπ.right_inv 0 (by decide)] at h0'
            omega
          omega
        refine ⟨.single false, fun v y hy => ?_⟩
        have hyc : y = 0 ∨ y = 1 := by omega
        rcases hyc with rfl | rfl
        · change applySwitchLayer (fun _ => false) v (2 * 0) = v (πInv 0)
          rw [applySwitchLayer_even, h0]; rfl
        · change applySwitchLayer (fun _ => false) v (2 * 0 + 1) = v (πInv 1)
          rw [applySwitchLayer_odd, h1]; rfl
      · have h01 : πInv 0 = 1 := by omega
        have h10 : πInv 1 = 0 := by
          have hne : πInv 1 ≠ 1 := by
            intro h
            have h1 := congrArg π h
            have h0' := congrArg π h01
            rw [hπ.right_inv 1 (by decide)] at h1
            rw [hπ.right_inv 0 (by decide)] at h0'
            omega
          omega
        refine ⟨.single true, fun v y hy => ?_⟩
        have hyc : y = 0 ∨ y = 1 := by omega
        rcases hyc with rfl | rfl
        · change applySwitchLayer (fun _ => true) v (2 * 0) = v (πInv 0)
          rw [applySwitchLayer_even, h01]; rfl
        · change applySwitchLayer (fun _ => true) v (2 * 0 + 1) = v (πInv 1)
          rw [applySwitchLayer_odd, h10]; rfl
    | succ j =>
      -- Recursive step `r = 2^{j + 2} = 2 * 2^{j + 1}`:
      intro π πInv hπ
      let half := 2 ^ (j + 1)
      have h2half : 2 * half = 2 ^ (j + 2) := by
        dsimp only [half]
        change 2 * 2 ^ (j + 1) = 2 ^ (j + 1 + 1)
        rw [Nat.pow_succ]; omega
      have hπ' : IsBijection (2 * half) π πInv := by
        rw [h2half]; exact hπ
      let α := pairPartner
      let β := fun x => πInv (pairPartner (π x))
      have hαInv : IsFpfInvolution (2 * half) α := pairPartner_is_fpf_involution half
      have hβInv : IsFpfInvolution (2 * half) β := outputPartner_is_fpf_involution half π πInv hπ'
      let col := twoColorInvolutions (2 * half) α β
      have hcolSpec := twoColorInvolutions_spec hαInv hβInv
      have hαCol : ∀ x, x < 2 * half → col (pairPartner x) = !col x :=
        fun x hx => (hcolSpec x hx).1
      have hβCol : ∀ x, x < 2 * half → col (πInv (pairPartner (π x))) = !col x :=
        fun x hx => (hcolSpec x hx).2
      let outCol := fun y => col (πInv y)
      have houtCol : ∀ y, y < 2 * half → outCol (pairPartner y) = !outCol y := by
        intro y hy
        dsimp only [outCol]
        have hx := hβCol (πInv y) (hπ'.inv_lt y hy)
        rw [hπ'.right_inv y hy] at hx
        exact hx
      -- Top (`false`) and Bottom (`true`) sub-permutations on `half = 2^{j+1}`:
      let topπ := fun k => π (pickColoredInPair col false k) / 2
      let topπInv := fun l => πInv (pickColoredInPair outCol false l) / 2
      let botπ := fun k => π (pickColoredInPair col true k) / 2
      let botπInv := fun l => πInv (pickColoredInPair outCol true l) / 2
      have hTopBij : IsBijection half topπ topπInv :=
        benes_sub_bijection half π πInv hπ' col hαCol hβCol false
      have hBotBij : IsBijection half botπ botπInv :=
        benes_sub_bijection half π πInv hπ' col hαCol hβCol true
      obtain ⟨topCfg, hTopEval⟩ := ih topπ topπInv hTopBij
      obtain ⟨botCfg, hBotEval⟩ := ih botπ botπInv hBotBij
      let inSw := fun k => col (2 * k)
      let outSw := fun l => outCol (2 * l)
      refine ⟨.layer inSw topCfg botCfg outSw, fun v y hy => ?_⟩
      have hy2 : y < 2 * half := by rw [h2half]; exact hy
      change applySwitchLayer outSw
        (fun z => if z % 2 == 0 then
          evalBenes topCfg (fun k => applySwitchLayer inSw v (2 * k)) (z / 2)
        else
          evalBenes botCfg (fun k => applySwitchLayer inSw v (2 * k + 1)) (z / 2)) y = v (πInv y)
      -- Show what `topIn` and `botIn` receive after `inSw`:
      have hTopIn : ∀ k, k < half →
          applySwitchLayer inSw v (2 * k) = v (pickColoredInPair col false k) := by
        intro k _
        rw [applySwitchLayer_even]
        dsimp only [inSw, pickColoredInPair]
        cases col (2 * k) <;> rfl
      have hBotIn : ∀ k, k < half →
          applySwitchLayer inSw v (2 * k + 1) = v (pickColoredInPair col true k) := by
        intro k _
        rw [applySwitchLayer_odd]
        dsimp only [inSw, pickColoredInPair]
        cases col (2 * k) <;> rfl
      -- Compute `topOut l` and `botOut l`:
      have hTopOut : ∀ l, l < half →
          evalBenes topCfg (fun k => applySwitchLayer inSw v (2 * k)) l =
            v (πInv (pickColoredInPair outCol false l)) := by
        intro l hl
        rw [hTopEval _ l hl]
        have hlt : topπInv l < half := hTopBij.inv_lt l hl
        rw [hTopIn (topπInv l) hlt]
        let yT := pickColoredInPair outCol false l
        have ⟨hyTlt, _, hyTcol⟩ := pickColoredInPair_spec outCol half houtCol false l hl
        have hxTlt : πInv yT < 2 * half := hπ'.inv_lt yT hyTlt
        have huniq := pickColoredInPair_unique col half hαCol (πInv yT) hxTlt
        have hcolx : col (πInv yT) = false := hyTcol
        rw [hcolx] at huniq
        change v (pickColoredInPair col false (πInv yT / 2)) = v (πInv yT)
        rw [huniq]
      have hBotOut : ∀ l, l < half →
          evalBenes botCfg (fun k => applySwitchLayer inSw v (2 * k + 1)) l =
            v (πInv (pickColoredInPair outCol true l)) := by
        intro l hl
        rw [hBotEval _ l hl]
        have hlt : botπInv l < half := hBotBij.inv_lt l hl
        rw [hBotIn (botπInv l) hlt]
        let yB := pickColoredInPair outCol true l
        have ⟨hyBlt, _, hyBcol⟩ := pickColoredInPair_spec outCol half houtCol true l hl
        have hxBlt : πInv yB < 2 * half := hπ'.inv_lt yB hyBlt
        have huniq := pickColoredInPair_unique col half hαCol (πInv yB) hxBlt
        have hcolx : col (πInv yB) = true := hyBcol
        rw [hcolx] at huniq
        change v (pickColoredInPair col true (πInv yB / 2)) = v (πInv yB)
        rw [huniq]
      -- Finally, apply `outSw` at `y = 2l` or `y = 2l + 1`:
      let l := y / 2
      have hl : l < half := by omega
      have hycase : y = 2 * l ∨ y = 2 * l + 1 := by omega
      rcases hycase with hy0 | hy1
      · rw [hy0, applySwitchLayer_even]
        have hme : (2 * l) % 2 = 0 := by omega
        have hmo : (2 * l + 1) % 2 = 1 := by omega
        have hde : (2 * l) / 2 = l := by omega
        have hdo : (2 * l + 1) / 2 = l := by omega
        simp only [hme, hmo, hde, hdo, beq_self_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]
        rw [hTopOut l hl, hBotOut l hl]
        dsimp only [outSw, pickColoredInPair]
        cases hcol2l : outCol (2 * l) <;> simp
      · rw [hy1, applySwitchLayer_odd]
        have hme : (2 * l) % 2 = 0 := by omega
        have hmo : (2 * l + 1) % 2 = 1 := by omega
        have hde : (2 * l) / 2 = l := by omega
        have hdo : (2 * l + 1) / 2 = l := by omega
        simp only [hme, hmo, hde, hdo, beq_self_eq_true, ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]
        rw [hTopOut l hl, hBotOut l hl]
        dsimp only [outSw, pickColoredInPair]
        cases hcol2l : outCol (2 * l) <;> simp

/-- **No-Ports Technique `O(r log r)` Ceiling Corollary:**
    Any lower bound `B` that applies to every fixed trivalent topology of size `sz` meeting
    `(H-np)` for all permutations of `r = 2^m` bits (`m ≥ 1`) satisfies
    `B ≤ 3 · r · (2m - 1) < 6 · r · m`. -/
theorem no_ports_technique_ceiling (m B : Nat) (hm : 1 ≤ m)
    (hLB : ∀ (sz : Nat),
      (sz = benesTrivalentVertices m ∧
        ∀ π πInv, IsBijection (2 ^ m) π πInv →
          ∃ cfg : BenesConfig m, ∀ (v : Nat → Bool) (y : Nat),
            y < 2 ^ m → evalBenes cfg v y = v (πInv y)) →
      B ≤ sz) :
    B ≤ 3 * 2 ^ m * (2 * m - 1) ∧ B < 6 * 2 ^ m * m := by
  have hB : B ≤ benesTrivalentVertices m :=
    hLB (benesTrivalentVertices m) ⟨rfl, fun π πInv hπ => benes_rearrangeable_all_pow2 m π πInv hπ⟩
  have ⟨_, _, hVert⟩ := benes_counts_closed_form m hm
  rw [hVert] at hB
  refine ⟨hB, ?_⟩
  have hpos : 0 < 2 ^ m := pow2_pos m
  have hlt : 3 * 2 ^ m * (2 * m - 1) < 3 * 2 ^ m * (2 * m) := by
    apply Nat.mul_lt_mul_of_pos_left
    · omega
    · omega
  have heq : 3 * 2 ^ m * (2 * m) = 6 * 2 ^ m * m := by
    have h1 : 3 * 2 ^ m * (2 * m) = (3 * 2 ^ m * 2) * m := (Nat.mul_assoc (3 * 2 ^ m) 2 m).symm
    have h2 : 3 * 2 ^ m * 2 = 6 * 2 ^ m := by omega
    rw [h1, h2]
  rw [heq] at hlt
  exact Nat.lt_of_le_of_lt hB hlt

/-! ### §4. Characteristic-3 Cell Indicator Identity & `1 + (d + 1)²` Selector Expansion -/

/-- Over `𝔽_3`, `1 - x² ≡ 1 + 2 x²` is the exact `[x = 0]` indicator! -/
theorem char3_sq_indicator (x : Nat) :
    (1 + 2 * (x * x)) % 3 = if x % 3 == 0 then 1 else 0 := by
  have hxm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have h1 : (1 + 2 * (x * x)) % 3 = (1 + 2 * ((x % 3) * (x % 3))) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod x x]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod (x % 3) (x % 3)]
    simp [Nat.mod_mod]
  rw [h1]
  rcases hxm with h | h | h <;> simp [h]

/-- Exact characteristic-3 cell indicator identity for `G_d = [AB = C over 𝔽_3]`:
    Let `t_h = a_h · b_h` for `h < d` and `t_d = 2 · c` (so `∑_{h < d + 1} t_h ≡ a · b - c (mod 3)`).
    Then `[a · b ≡ c (mod 3)] = (1 + 2 · (∑_{h < d + 1} t_h)²) mod 3`. -/
def cellTerm (d : Nat) (a b : Nat → Nat) (c : Nat) (h : Nat) : Nat :=
  if h < d then a h * b h else 2 * c

theorem cellTerm_sum_mod3 (d : Nat) (a b : Nat → Nat) (c : Nat) :
    natSum (d + 1) (cellTerm d a b c) % 3 =
      (dotF3 d a b + 2 * c) % 3 := by
  rw [natSum]
  have hlast : cellTerm d a b c d = 2 * c := by
    unfold cellTerm
    have hlt : ¬ (d < d) := Nat.lt_irrefl d
    simp [hlt]
  rw [hlast]
  have hcongr : natSum d (cellTerm d a b c) =
      natSum d (fun h => a h * b h) := by
    apply natSum_congr
    intro h hh
    unfold cellTerm
    simp [hh]
  rw [hcongr]
  unfold dotF3
  rw [Nat.add_mod]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod]

/-- **Characteristic-3 Cell Indicator Theorem:**
    `[dotF3 d a b = c % 3] = (1 + 2 · (∑_{h < d + 1} cellTerm_h)²) % 3`. -/
theorem char3_cell_indicator_exact (d : Nat) (a b : Nat → Nat) (c : Nat) :
    (1 + 2 * (natSum (d + 1) (cellTerm d a b c) * natSum (d + 1) (cellTerm d a b c))) % 3 =
      if dotF3 d a b == c % 3 then 1 else 0 := by
  rw [char3_sq_indicator, cellTerm_sum_mod3]
  have hd : dotF3 d a b < 3 := Nat.mod_lt _ (by decide)
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmod : (dotF3 d a b + 2 * c) % 3 = (dotF3 d a b + 2 * (c % 3)) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod 2 c]
    conv => rhs; rw [Nat.add_mod, Nat.mul_mod 2 (c % 3)]
    simp [Nat.mod_mod]
  rw [hmod]
  have hdCases : dotF3 d a b = 0 ∨ dotF3 d a b = 1 ∨ dotF3 d a b = 2 := by omega
  have hcCases : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hdCases with h1 | h1 | h1 <;> rcases hcCases with h2 | h2 | h2 <;> simp [h1, h2]

/-- Bilinear double-sum expansion of `(∑_{h < n} f h)²`. -/
theorem natSum_sq_expand (n : Nat) (f : Nat → Nat) :
    natSum n f * natSum n f = natSum n (fun h => natSum n (fun k => f h * f k)) := by
  have h1 : natSum n (fun h => natSum n (fun k => f h * f k)) =
      natSum n (fun h => f h * natSum n f) := by
    apply natSum_congr
    intro h _
    exact natSum_mul_left n (f h) f
  rw [h1, natSum_mul_right]

/-- Number of selector choices per cell in the characteristic-3 network: `1 + (d + 1)²`. -/
def char3ChoicesPerCell (d : Nat) : Nat :=
  1 + (d + 1) * (d + 1)

/-- **Characteristic-3 Bilinear Selector Expansion:**
    `[dotF3 d a b = c % 3]` expands into `1 + (d + 1)²` bilinear selector terms over `𝔽_3`,
    where the constant term is `1` and each `(h, k) ∈ {0, ..., d}²` term is
    `2 · cellTerm(h) · cellTerm(k)` touching at most 2 entries of `A` and 2 entries of `B`. -/
theorem char3_cell_selector_expansion (d : Nat) (a b : Nat → Nat) (c : Nat) :
    (1 + natSum (d + 1) (fun h =>
      natSum (d + 1) (fun k => 2 * (cellTerm d a b c h * cellTerm d a b c k)))) % 3 =
    if dotF3 d a b == c % 3 then 1 else 0 := by
  have hmul :
      natSum (d + 1) (fun h =>
        natSum (d + 1) (fun k => 2 * (cellTerm d a b c h * cellTerm d a b c k))) =
      2 * (natSum (d + 1) (cellTerm d a b c) * natSum (d + 1) (cellTerm d a b c)) := by
    have hinner :
        natSum (d + 1) (fun h =>
          natSum (d + 1) (fun k => 2 * (cellTerm d a b c h * cellTerm d a b c k))) =
        natSum (d + 1) (fun h =>
          2 * natSum (d + 1) (fun k => cellTerm d a b c h * cellTerm d a b c k)) := by
      apply natSum_congr
      intro h _
      exact natSum_mul_left (d + 1) 2 (fun k => cellTerm d a b c h * cellTerm d a b c k)
    rw [hinner, natSum_mul_left, ← natSum_sq_expand]
  rw [hmul]
  exact char3_cell_indicator_exact d a b c

/-- Exact benchmark selector counts from the note: `d = 1, 2, 3 ⇒ 5, 10, 17`. -/
theorem char3_cell_choices_benchmarks :
    char3ChoicesPerCell 1 = 5 ∧
    char3ChoicesPerCell 2 = 10 ∧
    char3ChoicesPerCell 3 = 17 := by
  decide

/-! ### §5. Ports-Branch Cap, Lemma 3 One-Hot Wire Obstruction, & Route A Thresholds -/

/-- **Ports-Branch `O(n log n)` Ceiling:**
    If an embedding of `Tag(h, h)^{⊗ t}` (`N = 2^h` records, total bit-length `n = 2 t N h`)
    into `F` uses linear overhead `vol(Tag(h, h)^{⊗ t}) ≤ C_ov · vol(F)`, and `Tag(h, h)^{⊗ t}`
    has sorting-network upper bound `vol(Tag(h, h)^{⊗ t}) ≤ C_aks · t · N · h²`, then any
    certified lower bound `B ≤ vol(F)` inferred via `vol(Tag)` satisfies
    `2 · C_ov · B ≤ C_aks · n · h` (i.e. `B = O(n log n)`). -/
theorem ports_branch_tag_ceiling (t N h C_ov C_aks volTag volF B : Nat)
    (hTagUB : volTag ≤ C_aks * t * N * (h * h))
    (_hRed : volTag ≤ C_ov * volF)
    (hFromTag : C_ov * B ≤ volTag) :
    2 * C_ov * B ≤ C_aks * (2 * t * N * h) * h := by
  have h1 : C_ov * B ≤ C_aks * t * N * (h * h) := Nat.le_trans hFromTag hTagUB
  have h2 : 2 * (C_ov * B) ≤ 2 * (C_aks * t * N * (h * h)) :=
    Nat.mul_le_mul_left 2 h1
  have hlhs : 2 * (C_ov * B) = 2 * C_ov * B := by rw [Nat.mul_assoc]
  have hrhs : 2 * (C_aks * t * N * (h * h)) = C_aks * (2 * t * N * h) * h := by
    have h1 : 2 * (C_aks * t * N * (h * h)) = (2 * C_aks) * (t * N * (h * h)) := by
      simp only [Nat.mul_assoc]
    have h2 : (2 * C_aks) * (t * N * (h * h)) = C_aks * (2 * (t * N * (h * h))) := by
      rw [Nat.mul_comm 2 C_aks, Nat.mul_assoc]
    have h3 : C_aks * (2 * (t * N * (h * h))) = C_aks * (2 * t * N * h) * h := by
      simp only [Nat.mul_assoc]
    rw [h1, h2, h3]
  rw [← hlhs, ← hrhs]
  exact h2

/-- Exponential beats quadratic for `h ≥ 5`: `h² < 2^h`. -/
theorem sq_lt_pow2 (h : Nat) (hh : 5 ≤ h) : h * h < 2 ^ h := by
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      rw [Nat.pow_succ]
      have hlin : 2 * k + 1 < k * k := by
        have : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk5
        omega
      have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega

/-- **Lemma 3 (One-Hot Exterior-Wire Obstruction for `G_d` under `(H-p)`):**
    In `G_d = [A B = C over 𝔽_3]`, feeding `N = 2^h` record tags as one-hot rows of `A`
    forces `d ≥ N` columns and thus `d² ≥ N²` exterior wires of `A`.
    For every `h ≥ 5`, `d² ≥ N² > N · h²` strictly exceeds the `N · h²` exterior-wire budget
    by a factor `N / h² = 2^h / h² > 1` (and for any constant factor `C` once `C · h² < 2^h`). -/
theorem one_hot_tag_wire_obstruction (h d C : Nat) (hd : 2 ^ h ≤ d)
    (hgap : C * (h * h) < 2 ^ h) :
    C * (2 ^ h * (h * h)) < d * d := by
  have hpos : 0 < 2 ^ h := pow2_pos h
  have h1 : C * (2 ^ h * (h * h)) = 2 ^ h * (C * (h * h)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm C (2 ^ h), Nat.mul_assoc]
  have h2 : 2 ^ h * (C * (h * h)) < 2 ^ h * 2 ^ h :=
    Nat.mul_lt_mul_of_pos_left hgap hpos
  have h3 : 2 ^ h * 2 ^ h ≤ d * d := Nat.mul_le_mul hd hd
  rw [h1]
  exact Nat.lt_of_lt_of_le h2 h3

/-- Concrete Corollary for `C = 1` and all `h ≥ 5`: `2^h · h² < d²`. -/
theorem one_hot_tag_wire_obstruction_unit (h d : Nat) (hh : 5 ≤ h) (hd : 2 ^ h ≤ d) :
    2 ^ h * (h * h) < d * d := by
  have h1 := one_hot_tag_wire_obstruction h d 1 hd (by simpa using sq_lt_pow2 h hh)
  simpa using h1

/-- **Route A Threshold Separation and Characteristic-Sensitive Design Constraint:**
    Let `m = ⌈log₂ d⌉ ≥ 2` and `n = d²` (`d ≥ 1`).
    1. With the journal's `Θ(d² log d)` projection (`N_SAT = d² · m`), the `O(n log n)`
       list-distinctness ceiling `d² · m` is `≤ N_SAT · m^{c_lin}` for ALL `c_lin : Nat`, and
       strictly below it for EVERY `c_lin ≥ 1`.
    2. With a linear-length `Θ(d²)` projection (`N_SAT = d²`), the `O(n log n)` ceiling
       `d² · m` is `≤ N_SAT · m^{c_lin}` whenever `c_lin ≥ 1`.
    3. Over characteristic 3, the matching-characteristic `O(d² log² d)` network (`d² · m²`)
       is at or below the threshold `d² · m^{c_lin + 1}` whenever `c_lin ≥ 1` (journal projection)
       and at or below `d² · m^{c_lin}` whenever `c_lin ≥ 2` (linear projection, including the
       known simulation exponent `c_lin = 2`).
    4. Therefore, clearing the known exponent-2 threshold requires a characteristic-sensitive
       lower bound `d² · m^K` with `K ≥ 4` (journal projection) or `K ≥ 3` (linear projection). -/
theorem route_a_threshold_comparison (d m c_lin : Nat) (hd : 1 ≤ d) (hm : 2 ≤ m) :
    -- (1) Journal projection: O(d² m) ceiling < d² m^{c_lin + 1} whenever c_lin ≥ 1
    (1 ≤ c_lin → d * d * m < d * d * m ^ (c_lin + 1)) ∧
    -- (2) Linear projection: O(d² m) ceiling ≤ d² m^{c_lin} whenever c_lin ≥ 1
    (1 ≤ c_lin → d * d * m ≤ d * d * m ^ c_lin) ∧
    -- (3) Char-3 O(d² m²) upper bound ≤ journal threshold whenever c_lin ≥ 1
    (1 ≤ c_lin → d * d * m ^ 2 ≤ d * d * m ^ (c_lin + 1)) ∧
    -- (4) Char-3 O(d² m²) upper bound ≤ linear threshold whenever c_lin ≥ 2
    (2 ≤ c_lin → d * d * m ^ 2 ≤ d * d * m ^ c_lin) ∧
    -- (5) Crossing the known c_lin = 2 threshold requires K ≥ 4 (journal) or K ≥ 3 (linear)
    (∀ K, 4 ≤ K → d * d * m ^ 3 < d * d * m ^ K) ∧
    (∀ K, 3 ≤ K → d * d * m ^ 2 < d * d * m ^ K) := by
  have hd2 : 0 < d * d := Nat.mul_pos (by omega) (by omega)
  have hpow_mono : ∀ a b, a ≤ b → m ^ a ≤ m ^ b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step k _ ih =>
      rw [Nat.pow_succ]
      have h1 : m ^ k * 1 ≤ m ^ k * m := Nat.mul_le_mul_left (m ^ k) (by omega)
      omega
  have hpow_strict : ∀ a b, a < b → m ^ a < m ^ b := by
    intro a b hab
    have hle : m ^ (a + 1) ≤ m ^ b := hpow_mono (a + 1) b hab
    have hpos : 0 < m ^ a := Nat.pow_pos (by omega)
    have hstep : m ^ a < m ^ (a + 1) := by
      rw [Nat.pow_succ]
      have h2 : m ^ a * 2 ≤ m ^ a * m := Nat.mul_le_mul_left (m ^ a) hm
      omega
    exact Nat.lt_of_lt_of_le hstep hle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hlt : m ^ 1 < m ^ (c_lin + 1) := hpow_strict 1 (c_lin + 1) (by omega)
    rw [Nat.pow_one] at hlt
    exact Nat.mul_lt_mul_of_pos_left hlt hd2
  · intro hc
    have hle : m ^ 1 ≤ m ^ c_lin := hpow_mono 1 c_lin hc
    rw [Nat.pow_one] at hle
    exact Nat.mul_le_mul_left (d * d) hle
  · intro hc
    exact Nat.mul_le_mul_left (d * d) (hpow_mono 2 (c_lin + 1) (by omega))
  · intro hc
    exact Nat.mul_le_mul_left (d * d) (hpow_mono 2 c_lin hc)
  · intro K hK
    exact Nat.mul_lt_mul_of_pos_left (hpow_strict 3 K (by omega)) hd2
  · intro K hK
    exact Nat.mul_lt_mul_of_pos_left (hpow_strict 2 K (by omega)) hd2

/-! ### §6. Master Packaging Theorem -/

/-- **Unified List-Distinctness Ceiling & Constructive Beneš Package:**
    Combines:
    1. Lemma 1 (`G_d` permutation restriction = `d²` bit wires + rank-3 vs rank-4 obstruction);
    2. 3-stage trivalent switch gadget exact `ℤ`-tensor contraction (6 trivalent vertices);
    3. Lemma 2 (constructive Beneš rearrangeability for ALL `r = 2^m` + `3r(2m-1)` ceiling +
       `r = 4, 8` benchmarks);
    4. Char-3 `1 + (d + 1)²` cell indicator expansion (`d = 1, 2, 3 ⇒ 5, 10, 17`);
    5. Lemma 3 one-hot exterior-wire obstruction for `h ≥ 5`;
    6. Route A characteristic-sensitive design constraint (`K ≥ 4` / `K ≥ 3` against `c_lin = 2`). -/
theorem list_distinctness_ceiling_package :
    -- (1) Rank-3 vs Rank-4 obstruction on 2-bit codes
    (∀ L R : Nat → Nat → Int,
      ¬ (∀ i, i < 4 → ∀ j, j < 4 →
          bitPairEqMat i j = L i 0 * R 0 j + L i 1 * R 1 j + L i 2 * R 2 j)) ∧
    -- (2) Exact ℤ-tensor contraction of the 6-vertex trivalent switch gadget
    (∀ sw u v u' v' : Bool,
      trivalentSwitchTensor sw u v u' v' =
        if switchGadget sw (u, v) == (u', v') then 1 else 0) ∧
    -- (3) Constructive Beneš rearrangeability for ALL r = 2^m
    (∀ (m : Nat) (π πInv : Nat → Nat),
      IsBijection (2 ^ m) π πInv →
      ∃ cfg : BenesConfig m,
        ∀ (v : Nat → Bool) (y : Nat), y < 2 ^ m →
          evalBenes cfg v y = v (πInv y)) ∧
    -- (4) Exact Beneš vertex counts at r = 4 (36) and r = 8 (120)
    ((benesStages 2 = 3 ∧ benesSwitches 2 = 6 ∧ benesTrivalentVertices 2 = 36) ∧
     (benesStages 3 = 5 ∧ benesSwitches 3 = 20 ∧ benesTrivalentVertices 3 = 120)) ∧
    -- (5) Characteristic-3 selector counts at d = 1, 2, 3 (5, 10, 17)
    (char3ChoicesPerCell 1 = 5 ∧ char3ChoicesPerCell 2 = 10 ∧ char3ChoicesPerCell 3 = 17) ∧
    -- (6) Lemma 3 one-hot exterior-wire obstruction for all h ≥ 5
    (∀ h d, 5 ≤ h → 2 ^ h ≤ d → 2 ^ h * (h * h) < d * d) :=
  ⟨bitPairEqMat_no_rank3_factorization,
   trivalentSwitchTensor_eq_switchGadget,
   benes_rearrangeable_all_pow2,
   benes_r4_r8_benchmarks,
   char3_cell_choices_benchmarks,
   one_hot_tag_wire_obstruction_unit⟩

end ListDistinctnessTechniqueCeilingAndBenesRouting
