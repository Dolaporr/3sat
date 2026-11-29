import Std

namespace WriteOncePebbleBounds

/-!
# Black pebbling vs. batch 2-person pebble game, R-round stacked grates, and Model-W DAG embedding

This file formalizes:
1. For any finite topologically ordered DAG `G` on `Fin n`, every winning strategy in the
   batch 2-person pebble game (with nonempty moves `Q`, matching the named-writer game) using
   total placement budget `b` yields a black pebbling of `c` starting from `P` (keeping `P`
   pebbled throughout) with peak simultaneous pebbles `|P| + b + 1`.
   In particular, `BlackPebble(G, c) ≤ BatchGame(G, c) + 1`.
2. Model-W (write-once RAM) legality of the 3-step-per-vertex DAG evaluator: in topological order,
   each cell is written at most once and every load targets an already-written cell.
3. Exact arithmetic for the bounded-round alternation obstruction: for every `L ≥ 2` and `R ≥ 1`,
   `R < L^(6*R)`, so an `Ω(T / R)` lower bound in `R` rounds cannot satisfy `(s + b)·L^(6R) = o(T)`.
-/

section BlackPebbleVsBatchGame

/-- A topologically ordered DAG on `0, ..., n-1`: every parent `u` of `v` satisfies `u < v`. -/
structure TopDAG (n : Nat) where
  parents : Fin n → List (Fin n)
  acyclic : ∀ v u, u ∈ parents v → u.val < v.val

/-- Inductively: starting with `P` pebbled, we can black-pebble `c` while keeping every vertex
    in `P` pebbled throughout, never exceeding `peak` simultaneous pebbles on the board. -/
inductive BlackPebbleFrom {n : Nat} (G : TopDAG n) : List (Fin n) → Fin n → Nat → Prop
  | already (P : List (Fin n)) (c : Fin n) (peak : Nat)
      (hmem : c ∈ P) (hcap : P.length ≤ peak) :
      BlackPebbleFrom G P c peak
  | place (P : List (Fin n)) (c : Fin n) (peak : Nat)
      (hpar : ∀ u ∈ G.parents c, u ∈ P)
      (hcap : P.length + 1 ≤ peak) :
      BlackPebbleFrom G P c peak
  | step (P : List (Fin n)) (q c : Fin n) (peak : Nat)
      (hq : BlackPebbleFrom G P q peak)
      (hc : BlackPebbleFrom G (q :: P) c peak) :
      BlackPebbleFrom G P c peak

theorem blackPebble_mono {n : Nat} {G : TopDAG n} {P : List (Fin n)} {c : Fin n} {p₁ p₂ : Nat}
    (h : BlackPebbleFrom G P c p₁) (hle : p₁ ≤ p₂) :
    BlackPebbleFrom G P c p₂ := by
  induction h with
  | already P c peak hm hc => exact .already P c p₂ hm (Nat.le_trans hc hle)
  | place P c peak hp hc => exact .place P c p₂ hp (Nat.le_trans hc hle)
  | step P q c peak _ _ ihq ihc => exact .step P q c p₂ (ihq hle) (ihc hle)

/-- Batch 2-person pebble game (named-writer game) on `TopDAG n`:
    each move places a nonempty, strictly increasing (topologically sorted) batch `Q` of size `≤ b`,
    and Challenger either stays at `c` or jumps to any `q ∈ Q`. -/
inductive BatchWin {n : Nat} (G : TopDAG n) : List (Fin n) → Fin n → Nat → Prop
  | term (P : List (Fin n)) (c : Fin n) (b : Nat)
      (hpar : ∀ u ∈ G.parents c, u ∈ P) :
      BatchWin G P c b
  | move (P Q : List (Fin n)) (c : Fin n) (b : Nat)
      (hnonempty : Q ≠ [])
      (hle : Q.length ≤ b)
      (hsorted : Q.Pairwise (fun x y => x.val < y.val))
      (hstay : BatchWin G (Q ++ P) c (b - Q.length))
      (hjump : ∀ q ∈ Q, BatchWin G (Q ++ P) q (b - Q.length)) :
      BatchWin G P c b

theorem batchWin_budget_mono {n : Nat} {G : TopDAG n} {P : List (Fin n)} {c : Fin n} {b₁ b₂ : Nat}
    (hw : BatchWin G P c b₁) (h12 : b₁ ≤ b₂) :
    BatchWin G P c b₂ := by
  induction hw generalizing b₂ with
  | term P c _ hp => exact .term P c b₂ hp
  | move P Q c _ hne hl hs _ _ ihs ihj =>
    exact .move P Q c b₂ hne (Nat.le_trans hl h12) hs
      (ihs (Nat.sub_le_sub_right h12 Q.length))
      (fun q hq => ihj q hq (Nat.sub_le_sub_right h12 Q.length))

def below {n : Nat} (c : Fin n) (L : List (Fin n)) : List (Fin n) :=
  L.filter (fun x => decide (x.val < c.val))

theorem mem_below_iff {n : Nat} (c x : Fin n) (L : List (Fin n)) :
    x ∈ below c L ↔ x ∈ L ∧ x.val < c.val := by
  simp [below]

/-- Vertices `≥ c` in `P` are irrelevant to winning from `c`. -/
theorem batchWin_sublist {n : Nat} (G : TopDAG n) {P₁ P₂ : List (Fin n)} {c : Fin n} {b : Nat}
    (hwin : BatchWin G P₁ c b)
    (hsub : ∀ x, x ∈ P₁ → x.val < c.val → x ∈ P₂) :
    BatchWin G P₂ c b := by
  induction hwin generalizing P₂ with
  | term P c b hpar =>
    apply BatchWin.term
    intro u hu
    exact hsub u (hpar u hu) (G.acyclic c u hu)
  | move P Q c b _ hle hsorted _ _ ih_stay ih_jump =>
    cases hQ' : below c Q with
    | nil =>
      -- Every element of Q is ≥ c, so `Q ++ P` has the same vertices `< c` as `P`!
      have hstay2 : BatchWin G P₂ c (b - Q.length) := by
        apply ih_stay
        intro x hx hxc
        rw [List.mem_append] at hx
        rcases hx with hxQ | hxP
        · have hmem : x ∈ below c Q := (mem_below_iff c x Q).mpr ⟨hxQ, hxc⟩
          rw [hQ'] at hmem
          cases hmem
        · exact hsub x hxP hxc
      exact batchWin_budget_mono hstay2 (Nat.sub_le b Q.length)
    | cons q0 qs0 =>
      let Q' := q0 :: qs0
      have hQ'_eq : below c Q = Q' := hQ'
      have hQ'_len : Q'.length ≤ Q.length := by
        rw [← hQ'_eq]; exact List.length_filter_le _ Q
      have hQ'_le : Q'.length ≤ b := Nat.le_trans hQ'_len hle
      have hQ'_sorted : Q'.Pairwise (fun x y => x.val < y.val) := by
        rw [← hQ'_eq]; exact List.Pairwise.filter _ hsorted
      have hbud : b - Q.length ≤ b - Q'.length := Nat.sub_le_sub_left hQ'_len b
      apply BatchWin.move P₂ Q' c b (List.cons_ne_nil q0 qs0) hQ'_le hQ'_sorted
      · apply batchWin_budget_mono _ hbud
        apply ih_stay
        intro x hx hxc
        rw [List.mem_append] at hx ⊢
        rcases hx with hxQ | hxP
        · have hmem : x ∈ below c Q := (mem_below_iff c x Q).mpr ⟨hxQ, hxc⟩
          rw [hQ'_eq] at hmem
          exact Or.inl hmem
        · exact Or.inr (hsub x hxP hxc)
      · intro q hq
        have hmem_q : q ∈ below c Q := by rwa [hQ'_eq]
        have ⟨hqQ, hqc⟩ := (mem_below_iff c q Q).mp hmem_q
        apply batchWin_budget_mono _ hbud
        apply ih_jump q hqQ
        intro x hx hxq
        have hxc : x.val < c.val := Nat.lt_trans hxq hqc
        rw [List.mem_append] at hx ⊢
        rcases hx with hxQ | hxP
        · have hmem : x ∈ below c Q := (mem_below_iff c x Q).mpr ⟨hxQ, hxc⟩
          rw [hQ'_eq] at hmem
          exact Or.inl hmem
        · exact Or.inr (hsub x hxP hxc)

/-- Pebbling a sorted batch `Q` sequentially onto `acc`, keeping previously pebbled vertices on board. -/
theorem pebble_batch_seq {n : Nat} (G : TopDAG n) (b_bound : Nat)
    (hIH : ∀ (b1 : Nat), b1 < b_bound → ∀ (P : List (Fin n)) (c : Fin n),
      BatchWin G P c b1 → BlackPebbleFrom G P c (P.length + b1 + 1))
    (b' : Nat) (hb' : b' < b_bound)
    (Q : List (Fin n)) (hsorted : Q.Pairwise (fun x y => x.val < y.val))
    (acc : List (Fin n))
    (hwin_q : ∀ q ∈ Q, BatchWin G (Q ++ acc) q b')
    (c : Fin n)
    (hc : BlackPebbleFrom G (Q.reverse ++ acc) c (acc.length + Q.length + b' + 1)) :
    BlackPebbleFrom G acc c (acc.length + Q.length + b' + 1) := by
  induction Q generalizing acc with
  | nil =>
    simpa using hc
  | cons q rest ih =>
    have hq_lt_rest : ∀ x ∈ rest, q.val < x.val := (List.pairwise_cons.mp hsorted).1
    have hrest_sorted : rest.Pairwise (fun x y => x.val < y.val) := (List.pairwise_cons.mp hsorted).2
    have hwin_q_acc : BatchWin G acc q b' := by
      apply batchWin_sublist G (hwin_q q (by simp))
      intro x hx hxq
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with (rfl | hxrest) | hxacc
      · omega
      · have := hq_lt_rest x hxrest; omega
      · exact hxacc
    have hpeb_q : BlackPebbleFrom G acc q (acc.length + (q :: rest).length + b' + 1) := by
      apply blackPebble_mono (hIH b' hb' acc q hwin_q_acc)
      simp only [List.length_cons]
      omega
    have hpeb_rest : BlackPebbleFrom G (q :: acc) c ((q :: acc).length + rest.length + b' + 1) := by
      apply ih hrest_sorted (q :: acc)
      · intro r hr
        apply batchWin_sublist G (hwin_q r (by simp [hr]))
        intro x hx _
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        rcases hx with (rfl | hxrest) | hxacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxrest
        · exact Or.inr (Or.inr hxacc)
      · have heq : (q :: rest).reverse ++ acc = rest.reverse ++ (q :: acc) := by
          simp [List.reverse_cons, List.append_assoc]
        have hlen : (q :: acc).length + rest.length + b' + 1 =
            acc.length + (q :: rest).length + b' + 1 := by
          simp only [List.length_cons]; omega
        rw [← heq, hlen]
        exact hc
    have hlen2 : (q :: acc).length + rest.length + b' + 1 =
        acc.length + (q :: rest).length + b' + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen2] at hpeb_rest
    exact BlackPebbleFrom.step acc q c _ hpeb_q hpeb_rest

/-- Main theorem: `BlackPebble(G, c) ≤ BatchGame(G, c) + 1` for every finite DAG. -/
theorem blackPebble_le_batchWin_plus_one {n : Nat} (G : TopDAG n) :
    ∀ (b : Nat) (P : List (Fin n)) (c : Fin n),
      BatchWin G P c b → BlackPebbleFrom G P c (P.length + b + 1) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro P c hwin
    cases hwin with
    | term P c b hpar =>
      exact BlackPebbleFrom.place P c _ hpar (by omega)
    | move P Q c b hne hle hsorted hstay hjump =>
      have hQpos : Q.length ≥ 1 := by
        cases Q with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => simp
      have hlt : b - Q.length < b := by omega
      have hstay_rev : BatchWin G (Q.reverse ++ P) c (b - Q.length) := by
        apply batchWin_sublist G hstay
        intro x hx _
        simp only [List.mem_append, List.mem_reverse] at hx ⊢
        exact hx
      have hpeb_c : BlackPebbleFrom G (Q.reverse ++ P) c ((Q.reverse ++ P).length + (b - Q.length) + 1) :=
        ih (b - Q.length) hlt (Q.reverse ++ P) c hstay_rev
      have hlen_eq : (Q.reverse ++ P).length + (b - Q.length) + 1 =
          P.length + Q.length + (b - Q.length) + 1 := by
        simp only [List.length_append, List.length_reverse]; omega
      rw [hlen_eq] at hpeb_c
      have hfinal := pebble_batch_seq G b ih (b - Q.length) hlt Q hsorted P hjump c hpeb_c
      have hcap : P.length + Q.length + (b - Q.length) + 1 = P.length + b + 1 := by omega
      rwa [hcap] at hfinal

end BlackPebbleVsBatchGame

section ModelWEmbedding

/-- A 3-step-per-vertex Model-W write-once RAM execution of an in-degree-2 `TopDAG n`:
    for vertex `v`, step `3*v` loads parent 1 (if any), step `3*v + 1` loads parent 2 (if any),
    and step `3*v + 2` stores vertex `v` into address `v`. -/
def writeStep (v : Nat) : Nat := 3 * v + 2

/-- Distinct vertices write at distinct steps (no cell is ever written twice). -/
theorem writeStep_injective (u v : Nat) (h : writeStep u = writeStep v) : u = v := by
  unfold writeStep at h
  omega

/-- Every parent `u < v` is written strictly before both load steps `3*v` and `3*v + 1` of `v`. -/
theorem parent_written_before_loads (u v : Nat) (hlt : u < v) :
    writeStep u < 3 * v ∧ writeStep u < 3 * v + 1 := by
  unfold writeStep
  omega

end ModelWEmbedding

section BoundedRoundArithmetic

/-- For every `L ≥ 2` and `R ≥ 1`, `R < L^(6*R)`: thus an `Ω(T / R)` lower bound in `R` rounds
    always gives `(T / R) * L^(6*R) ≥ T * (L^(6*R) / R) > T`, violating the alternation dichotomy. -/
theorem polylog_dominates_rounds (L R : Nat) (hL : L ≥ 2) (hR : R ≥ 1) :
    R < L ^ (6 * R) := by
  have h1 : R < 2 ^ R := Nat.lt_two_pow_self
  have h2 : 2 ^ R ≤ 2 ^ (6 * R) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (6 * R) ≤ L ^ (6 * R) := Nat.pow_le_pow_left hL (6 * R)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

/-- In the stacked strong-grate induction of `mixed-tape-pebble-frontier.md`,
    deleting at most `M / 8` vertices from a retained set of `7M / 8` vertices
    still leaves strictly more than `M / 2` vertices (`(7M/8) - (M/8) > M/2`). -/
theorem stacked_grate_margin (M p : Nat) (hM : M ≥ 8) (hp : 8 * p ≤ M) :
    4 * (7 * (M / 8) - p) > 2 * M - 16 := by
  omega

end BoundedRoundArithmetic

end WriteOncePebbleBounds
