import RankTwo
import UnreadModularPins

/-! Build the pinned upstream Proof.lean as module RankTwo before checking this file. -/

namespace PinCertificates
open Finset

variable {m : ℕ}

def total (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) (j : Fin 2) : ℤ :=
  ∑ i, if x i then a i j else 0

def accepted (q : ℕ) (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) : Prop :=
  ∀ j, (q : ℤ)^2 ∣ total a x j

def side (q : ℕ) (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) (j : Fin 2) : ℤ :=
  total a x j % (q : ℤ)

/-- An accepting input with enough unread pins has another input with the
same two low residues and the same values at all observed pins, which fails. -/
theorem opposite_completion {p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (he : 1 ≤ e)
    (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) (seen : Finset (Fin m))
    (admiss : ∀ i, ∃ j, ¬((p^e : ℕ) : ℤ) ∣ a i j)
    (old : accepted (p^e) a x) (many : 4*p^e-3 ≤ seenᶜ.card) :
    ∃ y, (∀ i ∈ seen, x i = y i) ∧ side (p^e) a y = side (p^e) a x ∧
      ¬accepted (p^e) a y := by
  classical
  obtain ⟨pool, inside, count⟩ := Finset.exists_subset_card_eq many
  let index := (pool.orderEmbOfFin count).toEmbedding
  let change (i : Fin m) (j : Fin 2) : ℤ := if x i then -a i j else a i j
  have valid (i : Fin (4*p^e-3)) : ∃ j, ¬((p^e : ℕ) : ℤ) ∣ change (index i) j := by
    obtain ⟨j,h⟩ := admiss (index i)
    exact ⟨j, by cases hx : x (index i) <;> simpa [change, hx] using h⟩
  obtain ⟨chosen,lo,hi⟩ := (result p e prime hp he).1.2
    (fun i => change (index i)) valid
  let edit := chosen.map index
  let y (i : Fin m) := if i ∈ edit then !(x i) else x i
  have diff (j : Fin 2) : total a y j =
      total a x j + ∑ i ∈ chosen, change (index i) j := by
    have point (i : Fin m) : (if y i then a i j else 0) =
        (if x i then a i j else 0) + (if i ∈ edit then change i j else 0) := by
      by_cases h : i ∈ edit <;> cases hx : x i <;> simp [y, change, h, hx]
    simp only [total, point, Finset.sum_add_distrib, Finset.sum_ite_mem_eq]
    rw [Finset.sum_map]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i h
    have absent : i ∉ edit := by
      intro hmem
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hmem
      exact (Finset.mem_compl.mp (inside (pool.orderEmbOfFin_mem count k))) h
    simp [y,absent]
  · funext j
    unfold side
    rw [diff, Int.add_emod, Int.emod_eq_zero_of_dvd (lo j)]
    simp
  · intro yes
    obtain ⟨j,bad⟩ := hi
    have h := dvd_sub (yes j) (old j)
    rw [diff] at h
    exact bad (by simpa using h)

/-- The two free residues and the seen coordinates may certify a passing
input only if there are at most 4q−4 unseen coordinates. -/
theorem certificate_size {p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (he : 1 ≤ e)
    (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) (seen : Finset (Fin m))
    (admiss : ∀ i, ∃ j, ¬((p^e : ℕ) : ℤ) ∣ a i j)
    (old : accepted (p^e) a x)
    (certifies : ∀ y, (∀ i ∈ seen, x i = y i) →
      side (p^e) a y = side (p^e) a x → accepted (p^e) a y) :
    m - (4*p^e-4) ≤ seen.card := by
  by_contra small
  have four : 4 ≤ 4*p^e := by
    have h : 0 < p^e := Nat.pow_pos prime.pos
    omega
  have many : 4*p^e-3 ≤ seenᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨y,agree,residues,fails⟩ := opposite_completion prime hp he a x seen admiss old many
  exact fails (certifies y agree residues)

/-- The exact lower bound for every accepting execution of a deterministic
adaptive decision tree, even when both residues select its initial tree. -/
theorem adaptive_probes {p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (he : 1 ≤ e)
    (a : Fin m → Fin 2 → ℤ) (admiss : ∀ i, ∃ j, ¬((p^e : ℕ) : ℤ) ∣ a i j)
    (trees : (Fin 2 → ℤ) → UnreadModularPins.Tree (Fin m))
    (correct : ∀ x, (trees (side (p^e) a x)).run x = true ↔ accepted (p^e) a x)
    (x : Fin m → Bool) (old : accepted (p^e) a x) :
    m - (4*p^e-4) ≤ ((trees (side (p^e) a x)).path x).toFinset.card := by
  apply certificate_size prime hp he a x _ admiss old
  intro y agree same
  apply UnreadModularPins.transcript_certifies (side (p^e) a) trees (accepted (p^e) a)
    correct x old y _ same
  intro i hi
  exact agree i (List.mem_toFinset.mpr hi)

#print axioms adaptive_probes
end PinCertificates
