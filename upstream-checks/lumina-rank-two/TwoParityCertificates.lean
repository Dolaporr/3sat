import PinCertificates
import ParityPacketInduction
import LocalParityPackets

namespace TwoParityCertificates
open Finset PinCertificates ParityPacketInduction

abbrev Residues (q : ℕ) := Fin 2 → ZMod q

def parity {m : ℕ} (tag : Fin m → Color) (x : Fin m → Bool) :=
  ∑ i, if x i then tag i else 0

private theorem double_nonzero {p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) :
    ∀ a : Residues (p^e), a ≠ 0 → a+a ≠ 0 := by
  intro a ha sumZero
  apply ha
  have cop := (Nat.coprime_two_left.mpr (prime.odd_of_ne_two (by omega))).pow_right e
  have unit : IsUnit (2 : ZMod (p^e)) := (ZMod.isUnit_iff_coprime 2 (p^e)).mpr cop
  funext j
  apply unit.mul_right_inj.mp
  have h := congrFun sumZero j
  change a j + a j = 0 at h
  simpa [two_mul] using h

/-- The two local packet facts are supplied by the five- and seven-index
theorems. Encoding all queries made on a fixed accepting path uses two binary
linear forms, chosen with arbitrary knowledge of the path. -/
theorem opposite_with_parities {m p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (he : 1 ≤ e)
    (a : Fin m → Fin 2 → ℤ) (x : Fin m → Bool) (tag : Fin m → Color)
    (seen : Finset (Fin m)) (admiss : ∀ i, ∃ j, ¬((p^e : ℕ) : ℤ) ∣ a i j)
    (yes : accepted (p^e) a x) (many : 2*(4*p^e-3)+3 ≤ seenᶜ.card) :
    ∃ y, (∀ i ∈ seen, x i = y i) ∧ side (p^e) a y = side (p^e) a x ∧
      parity tag y = parity tag x ∧ ¬accepted (p^e) a y := by
  classical
  let signed (i : Fin m) (j : Fin 2) : ℤ := if x i then -a i j else a i j
  let w (i : Fin m) : Residues (p^e) := fun j => (signed i j : ZMod (p^e))
  have valid (i : Fin m) : w i ≠ 0 := by
    obtain ⟨j,bad⟩ := admiss i
    intro zero
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd (signed i j) (p^e)).mp (congrFun zero j)
    cases hx : x i <;> exact bad (by simpa [signed,hx] using v)
  obtain ⟨parts,sub,pair,good⟩ := pack tag w valid (double_nonzero prime hp)
      LocalParityPackets.five LocalParityPackets.seven (4*p^e-3) seenᶜ many
  let weight (k : Fin (4*p^e-3)) (j : Fin 2) := ∑ i ∈ parts k, signed i j
  have admissible (k) : ∃ j, ¬((p^e : ℕ) : ℤ) ∣ weight k j := by
    by_contra! h
    apply (good k).2
    funext j
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (weight k j) (p^e)).mpr (h j)
    simpa [weight,w,Finset.sum_apply] using z
  obtain ⟨chosen,lo,hi⟩ := (result p e prime hp he).1.2 weight admissible
  let edit := chosen.biUnion parts
  have disj : (chosen : Set (Fin (4*p^e-3))).PairwiseDisjoint parts :=
    fun i _ j _ h => pair i j h
  have neutral : (∑ i ∈ edit, tag i) = 0 := by
    rw [Finset.sum_biUnion disj]
    exact Finset.sum_eq_zero (fun k _ => (good k).1)
  have regroup (j : Fin 2) : (∑ i ∈ edit, signed i j) = ∑ k ∈ chosen, weight k j :=
    Finset.sum_biUnion disj
  let y (i : Fin m) := if i ∈ edit then !(x i) else x i
  have diff (j : Fin 2) : total a y j = total a x j + ∑ k ∈ chosen, weight k j := by
    have point (i : Fin m) : (if y i then a i j else 0) =
        (if x i then a i j else 0) + (if i ∈ edit then signed i j else 0) := by
      by_cases h : i ∈ edit <;> cases hx : x i <;> simp [y,signed,h,hx]
    simp only [total,point,Finset.sum_add_distrib,Finset.sum_ite_mem_eq,regroup]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro i obs
    have outside : i ∉ edit := by
      intro inside
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp inside
      exact Finset.mem_compl.mp (sub k hk) obs
    simp [y,outside]
  · funext j
    unfold side
    rw [diff, Int.add_emod, Int.emod_eq_zero_of_dvd (lo j)]
    simp
  · have twice : ∀ c : Color, c+c=0 := by decide
    have point (i : Fin m) : (if y i then tag i else 0) =
        (if x i then tag i else 0) + (if i ∈ edit then tag i else 0) := by
      by_cases h : i ∈ edit <;> cases hx : x i <;> simp [y,h,hx,twice]
    simp only [parity,point,Finset.sum_add_distrib,Finset.sum_ite_mem_eq,neutral,add_zero]
  · intro ok
    obtain ⟨j,bad⟩ := hi
    have h := dvd_sub (ok j) (yes j)
    rw [diff] at h
    exact bad (by simpa using h)

abbrev Row (m : ℕ) := Fin m → ZMod 2
abbrev Query (m : ℕ) := Sum (Fin m) (Row m)

def linearAnswer {m : ℕ} (r : Row m) (x : Fin m → Bool) : ZMod 2 :=
  ∑ i, if x i then r i else 0

def observe {m : ℕ} (x : Fin m → Bool) : Query m → Bool
  | .inl i => x i
  | .inr r => decide (linearAnswer r x ≠ 0)

private def raw {m : ℕ} : Query m → Option (Fin m)
  | .inl i => some i
  | .inr _ => none

private def linear {m : ℕ} : Query m → Option (Row m)
  | .inl _ => none
  | .inr r => some r

private theorem two_values {α : Type*} [Inhabited α] (xs : List α) (h : xs.length ≤ 2) :
    ∃ a b : α, ∀ r ∈ xs, r = a ∨ r = b := by
  cases xs with
  | nil => exact ⟨default,default,by simp⟩
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,a,by simp⟩
    | cons b xs =>
      cases xs with
      | nil => exact ⟨a,b,by simp⟩
      | cons c cs => simp at h

/-- On each accepting execution the parity rows can be chosen adaptively.
Only their number on this particular execution is bounded. All other
queries are single raw selector bits; the two low residues choose the tree. -/
theorem adaptive_two_parities {m p e : ℕ} (prime : p.Prime) (hp : 5 ≤ p) (he : 1 ≤ e)
    (a : Fin m → Fin 2 → ℤ) (admiss : ∀ i, ∃ j, ¬((p^e : ℕ) : ℤ) ∣ a i j)
    (trees : (Fin 2 → ℤ) → UnreadModularPins.Tree (Query m))
    (correct : ∀ x, (trees (side (p^e) a x)).run (observe x) = true ↔ accepted (p^e) a x)
    (x : Fin m → Bool) (yes : accepted (p^e) a x) :
    let history := (trees (side (p^e) a x)).path (observe x)
    (history.filterMap linear).length ≤ 2 →
    m - (8*p^e-4) ≤ (history.filterMap raw).toFinset.card := by
  classical
  intro history h
  obtain ⟨r1,r2,listed⟩ := two_values _ h
  let tag (i : Fin m) : Color := (r1 i,r2 i)
  let seen := (history.filterMap raw).toFinset
  have four : 4 ≤ 4*p^e := by have v := Nat.pow_pos (n := e) prime.pos; omega
  by_contra small
  have many : 2*(4*p^e-3)+3 ≤ seenᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    change ¬m - (8*p^e-4) ≤ seen.card at small
    omega
  obtain ⟨y,agree,lo,par,fail⟩ := opposite_with_parities prime hp he a x tag seen admiss yes many
  have agreeObs (q : Query m) (mem : q ∈ history) : observe x q = observe y q := by
    cases q with
    | inl i => exact agree i (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩))
    | inr r =>
      have inRows : r ∈ history.filterMap linear := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
      obtain rfl | rfl := listed r inRows
      · have eq := congrArg Prod.fst par
        simp only [parity, Prod.fst_sum, apply_ite Prod.fst] at eq
        change linearAnswer r y = linearAnswer r x at eq
        simp [observe,eq]
      · have eq := congrArg Prod.snd par
        simp only [parity, Prod.snd_sum, apply_ite Prod.snd] at eq
        change linearAnswer r y = linearAnswer r x at eq
        simp [observe,eq]
  apply fail
  apply (correct y).mp
  rw [lo, ← UnreadModularPins.replay _ (observe x) (observe y) agreeObs]
  exact (correct x).mpr yes

#print axioms adaptive_two_parities
end TwoParityCertificates
