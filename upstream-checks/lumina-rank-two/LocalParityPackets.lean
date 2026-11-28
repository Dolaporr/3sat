import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-! Small parity-neutral sets among nonzero odd-order weights. -/

namespace LocalParityPackets
open Finset

abbrev Color := ZMod 2 × ZMod 2
variable {A : Type*} [AddCommGroup A] {n : ℕ}

abbrev Packet (tags : Fin n → Color) (w : Fin n → A) (k : ℕ) :=
  ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ k ∧
    (∑ i ∈ s, tags i) = 0 ∧ (∑ i ∈ s, w i) ≠ 0

private def ca : Color := (1, 0)
private def cb : Color := (0, 1)
private def cc : Color := (1, 1)

private theorem color_double : ∀ c : Color, c + c = 0 := by decide

private def fiber (tags : Fin n → Color) (t : Color) :=
  univ.filter (fun i => tags i = t)

private theorem mem_fiber (tags : Fin n → Color) (t : Color) (i : Fin n) :
    i ∈ fiber tags t ↔ tags i = t := by simp [fiber]

private theorem obstruction (tags : Fin n → Color) (w : Fin n → A)
    (hw : ∀ i, w i ≠ 0) (hd : ∀ a : A, a ≠ 0 → a + a ≠ 0)
    (h : ¬Packet tags w 2) :
    (fiber tags 0).card = 0 ∧ (∀ t, (fiber tags t).card ≤ 2) ∧
    (∀ i j, i ≠ j → tags i = tags j → w i + w j = 0) := by
  have nz (i : Fin n) : tags i ≠ 0 := by
    intro hi
    apply h
    exact ⟨{i}, by simp, by simp, by simpa using hi, by simpa using hw i⟩
  have cancel (i j : Fin n) (ij : i ≠ j) (eq : tags i = tags j) : w i + w j = 0 := by
    by_contra hs
    apply h
    refine ⟨{i,j}, by simp, by simp [ij], ?_, ?_⟩
    · simpa [ij, eq] using color_double (tags j)
    · simpa [ij] using hs
  refine ⟨?_, ?_, cancel⟩
  · simp [fiber, nz]
  · intro t
    by_contra! many
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp many
    have ti := (mem_fiber tags t i).mp hi
    have tj := (mem_fiber tags t j).mp hj
    have tk := (mem_fiber tags t k).mp hk
    have cij := cancel i j ij (ti.trans tj.symm)
    have cik := cancel i k ik (ti.trans tk.symm)
    have cjk := cancel j k jk (tj.trans tk.symm)
    have same : w j = w k := add_left_cancel (cij.trans cik.symm)
    exact hd (w k) (hw k) (same ▸ cjk)

private theorem fiber_count (tags : Fin n → Color) :
    n = (fiber tags 0).card + (fiber tags ca).card +
        (fiber tags cb).card + (fiber tags cc).card := by
  have allc : (univ : Finset Color) = {0, ca, cb, cc} := by decide
  have total := Finset.card_eq_sum_card_fiberwise (f := tags)
    (s := (univ : Finset (Fin n))) (t := (univ : Finset Color))
    (fun i _ => mem_univ (tags i))
  have a : (0 : Color) ∉ ({ca, cb, cc} : Finset Color) := by decide
  have b : ca ∉ ({cb, cc} : Finset Color) := by decide
  have c : cb ∉ ({cc} : Finset Color) := by decide
  rw [allc, sum_insert a, sum_insert b, sum_insert c, sum_singleton] at total
  simpa [fiber, Nat.add_assoc] using total

theorem seven (tags : Fin 7 → Color) (w : Fin 7 → A)
    (hw : ∀ i, w i ≠ 0) (hd : ∀ a : A, a ≠ 0 → a + a ≠ 0) : Packet tags w 2 := by
  by_contra fail
  obtain ⟨hz,bound,_⟩ := obstruction tags w hw hd fail
  have ha := bound ca
  have hb := bound cb
  have hc := bound cc
  have count := fiber_count tags
  omega

private theorem three_from_pair (tags : Fin n → Color) (w : Fin n → A)
    (hw : ∀ i, w i ≠ 0) (hd : ∀ a : A, a ≠ 0 → a + a ≠ 0)
    (cancel : ∀ i j, i ≠ j → tags i = tags j → w i + w j = 0)
    (a b c : Color) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sum_zero : a + (b+c) = 0) (many : 1 < (fiber tags a).card)
    (present_b : 0 < (fiber tags b).card) (present_c : 0 < (fiber tags c).card) :
    Packet tags w 3 := by
  obtain ⟨i,j,hi,hj,ij⟩ := Finset.one_lt_card_iff.mp many
  obtain ⟨k,hk⟩ := Finset.card_pos.mp present_b
  obtain ⟨l,hl⟩ := Finset.card_pos.mp present_c
  have ti := (mem_fiber tags a i).mp hi
  have tj := (mem_fiber tags a j).mp hj
  have tk := (mem_fiber tags b k).mp hk
  have tl := (mem_fiber tags c l).mp hl
  have kl : k ≠ l := fun e => bc (tk.symm.trans (e ▸ tl))
  have build (u : Fin n) (tu : tags u = a) (good : w u + (w k + w l) ≠ 0) :
      Packet tags w 3 := by
    have uk : u ≠ k := fun e => ab (tu.symm.trans (e ▸ tk))
    have ul : u ≠ l := fun e => ac (tu.symm.trans (e ▸ tl))
    refine ⟨{u,k,l}, by simp, by simp [uk,ul,kl], ?_, ?_⟩
    · simpa [uk,ul,kl,tu,tk,tl] using sum_zero
    · simpa [uk,ul,kl] using good
  by_cases first : w i + (w k + w l) = 0
  · apply build j tj
    intro second
    have same : w i = w j := add_right_cancel (first.trans second.symm)
    exact hd (w j) (hw j) (same ▸ cancel i j ij (ti.trans tj.symm))
  · exact build i ti first

theorem five (tags : Fin 5 → Color) (w : Fin 5 → A)
    (hw : ∀ i, w i ≠ 0) (hd : ∀ a : A, a ≠ 0 → a + a ≠ 0) : Packet tags w 3 := by
  by_cases small : Packet tags w 2
  · obtain ⟨s,hs,sz,hc,hw⟩ := small
    exact ⟨s,hs,by omega,hc,hw⟩
  obtain ⟨hz,bound,cancel⟩ := obstruction tags w hw hd small
  have ha := bound ca
  have hb := bound cb
  have hc := bound cc
  have count := fiber_count tags
  have pa : 0 < (fiber tags ca).card := by omega
  have pb : 0 < (fiber tags cb).card := by omega
  have pc : 0 < (fiber tags cc).card := by omega
  have dup : 1 < (fiber tags ca).card ∨ 1 < (fiber tags cb).card ∨ 1 < (fiber tags cc).card := by omega
  rcases dup with d|d|d
  · exact three_from_pair tags w hw hd cancel ca cb cc (by decide) (by decide) (by decide) (by decide) d pb pc
  · exact three_from_pair tags w hw hd cancel cb ca cc (by decide) (by decide) (by decide) (by decide) d pa pc
  · exact three_from_pair tags w hw hd cancel cc ca cb (by decide) (by decide) (by decide) (by decide) d pa pb

#print axioms five
#print axioms seven

end LocalParityPackets
