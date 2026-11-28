import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AffineCheckpointRank

/-- The queries ask for a word of the checkpoint's old memory. Writes to the
suffix overlay and arithmetic on known values can be evaluated between queries. -/
inductive ProbeTree (Addr Word : Type*) where
  | answer (b : Bool)
  | read (address : Addr) (next : Word → ProbeTree Addr Word)

namespace ProbeTree
variable {Addr Word : Type*}

def run (mem : Addr → Word) : ProbeTree Addr Word → Bool
  | .answer b => b
  | .read a next => run mem (next (mem a))

def touched (mem : Addr → Word) : ProbeTree Addr Word → List Addr
  | .answer _ => []
  | .read a next => a :: touched mem (next (mem a))

/-- Equality on just the addresses visited by the first run suffices. -/
theorem replay (t : ProbeTree Addr Word) (m m' : Addr → Word)
    (same : ∀ a ∈ t.touched m, m' a = m a) : t.run m' = t.run m := by
  induction t with
  | answer b => rfl
  | read a next ih =>
    have head := same a (by simp [touched])
    simp only [run, head]
    apply ih
    intro i hi
    exact same i (by simp [touched, hi])
end ProbeTree

section Linear
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- Rank on a slice is a lower bound for the codimension of any subspace of
slice directions that preserves the matching run's consumed state. Zero is the
origin in the translated slice. -/
theorem checkpoint_rank {Addr Word Control : Type*} (A : V →ₗ[K] W)
    (control : V → Control) (memory : V → Addr → Word)
    (program : Control → ProbeTree Addr Word)
    (correct : ∀ h, (program (control h)).run (memory h) = true ↔ A h = 0)
    (H : Submodule K V)
    (stableControl : ∀ h ∈ H, control h = control 0)
    (stableMemory : ∀ h ∈ H, ∀ a ∈ (program (control 0)).touched (memory 0),
      memory h a = memory 0 a) :
    Module.finrank K (LinearMap.range A) ≤ Module.finrank K (V ⧸ H) := by
  have accepts := (correct 0).2 (map_zero A)
  have inc : H ≤ LinearMap.ker A := by
    intro h hh
    apply (correct h).1
    rw [stableControl h hh]
    exact ((program (control 0)).replay (memory 0) (memory h) (stableMemory h hh)).trans accepts
  have dims := Submodule.finrank_mono inc
  have hs := H.finrank_quotient_add_finrank
  have ha := A.finrank_range_add_finrank_ker
  omega

/-- If all data dependence factors through linear measurements on the
slice, the syndrome rank cannot exceed their rank. -/
theorem rank_le_survey {S : Type*} [AddCommGroup S] [Module K S]
    (A : V →ₗ[K] W) (L : V →ₗ[K] S) (enough : LinearMap.ker L ≤ LinearMap.ker A) :
    Module.finrank K (LinearMap.range A) ≤ Module.finrank K (LinearMap.range L) := by
  have dims := Submodule.finrank_mono enough
  have hs := L.finrank_range_add_finrank_ker
  have ha := A.finrank_range_add_finrank_ker
  omega
end Linear

section Code
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Project a codeword onto the coordinates the raw probes leave hidden. -/
def restrictCode (C : Submodule K (ι → K)) (I : Set ι) :
    C →ₗ[K] ({i // i ∉ I} → K) where
  toFun c i := c.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem restricted_kernel (C : Submodule K (ι → K)) (I : Set ι) (c : C) :
    c ∈ LinearMap.ker (restrictCode C I) ↔ ∀ i ∉ I, c.1 i = 0 := by
  constructor
  · intro h i hi
    exact congrFun (LinearMap.mem_ker.mp h) ⟨i, hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h i.1 i.2

/-- The rank budget is exactly the dimension threshold in the definition of
Wei's generalized Hamming weights for support in I. -/
theorem shortenable_iff (C : Submodule K (ι → K)) (I : Set ι) (s : ℕ) :
    Module.finrank K (LinearMap.range (restrictCode C I)) ≤ s ↔
    Module.finrank K C - s ≤ Module.finrank K (LinearMap.ker (restrictCode C I)) := by
  have h := (restrictCode C I).finrank_range_add_finrank_ker
  omega
end Code

#print axioms checkpoint_rank
#print axioms shortenable_iff
end AffineCheckpointRank
