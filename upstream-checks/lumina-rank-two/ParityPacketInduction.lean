import RankTwo

namespace ParityPacketInduction
open Finset

abbrev Color := ZMod 2 × ZMod 2
variable {A : Type*} [AddCommGroup A]

def Local (A : Type*) [AddCommGroup A] (n bound : ℕ) : Prop :=
  ∀ (tags : Fin n → Color) (w : Fin n → A), (∀ i, w i ≠ 0) →
    (∀ a : A, a ≠ 0 → a+a ≠ 0) →
    ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ bound ∧
      (∑ i ∈ s, tags i) = 0 ∧ (∑ i ∈ s, w i) ≠ 0

variable {m n bound : ℕ} (tag : Fin m → Color) (w : Fin m → A)
    (admiss : ∀ i, w i ≠ 0) (odd : ∀ a : A, a ≠ 0 → a+a ≠ 0)

include admiss odd

private theorem extract (src : Finset (Fin m)) (many : n ≤ src.card)
    (atSize : Local A n bound) :
    ∃ s ⊆ src, s.card ≤ bound ∧ (∑ i ∈ s, tag i) = 0 ∧ (∑ i ∈ s, w i) ≠ 0 := by
  classical
  obtain ⟨pool,sub,count⟩ := exists_subset_card_eq many
  let index := (pool.orderEmbOfFin count).toEmbedding
  obtain ⟨s,_,small,h0,h1⟩ :=
    atSize (fun i => tag (index i)) (fun i => w (index i)) (fun i => admiss _) odd
  refine ⟨s.map index, ?_, by simpa using small, ?_, ?_⟩
  · intro i h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact sub (pool.orderEmbOfFin_mem count j)
  · rwa [Finset.sum_map]
  · rwa [Finset.sum_map]

/-- Extract k disjoint packets, each neutral on both parity rows and
nonzero in the odd-order residue group, from any 2k+3 positions. -/
theorem pack (five : Local A 5 3) (seven : Local A 7 2) (k : ℕ)
    (src : Finset (Fin m)) (many : 2*k+3 ≤ src.card) :
    ∃ parts : Fin k → Finset (Fin m),
      (∀ i, parts i ⊆ src) ∧
      (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
      (∀ i, (∑ a ∈ parts i, tag a) = 0 ∧ (∑ a ∈ parts i, w a) ≠ 0) := by
  classical
  induction k generalizing src with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨s,sub,_,h0,h1⟩ := extract tag w admiss odd src (by omega) five
      exact ⟨fun _ => s, fun _ => sub, fun i j h => (h (Fin.ext (by omega))).elim,
        fun _ => ⟨h0,h1⟩⟩
    | succ k =>
      obtain ⟨s,sub,small,h0,h1⟩ := extract tag w admiss odd src (by omega) seven
      have enough : 2*(k+1)+3 ≤ (src \ s).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr sub]
        omega
      obtain ⟨parts,inside,disjoint,good⟩ := ih _ enough
      refine ⟨Fin.cases s parts, ?_, ?_, ?_⟩
      · refine Fin.forall_fin_succ.mpr ⟨sub, fun j => ?_⟩
        exact (inside j).trans Finset.sdiff_subset
      · intro i j
        refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
        · simp
        · intro _
          exact Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp (inside _ b)).2 a)
        · intro _
          exact Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp (inside _ a)).2 b)
        · intro ne
          exact disjoint u v (fun eq => ne (congrArg Fin.succ eq))
      · exact Fin.forall_fin_succ.mpr ⟨⟨h0,h1⟩,good⟩

end ParityPacketInduction
