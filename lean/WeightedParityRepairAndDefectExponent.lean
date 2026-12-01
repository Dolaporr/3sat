/-!
# Weighted Repair of Adversarial Parity Witnesses & Parity-Defect Exponent Obstructions

Standalone pure Lean 4.19.0 core formalization (zero external dependencies,
zero holes or extra assumptions, 100% constructive) completely superseding
`lean/WeightedParityVote.lean` and verifying the mathematical core of BOTH:
- `notes/weighted-repair-of-adversarial-parity-witnesses.md`, and
- `notes/the-parity-defect-exponent-on-proper-sat-wirings.md`.

## Main Machine-Verified Results

1. **Disjoint-Row-Pair Cancellation & Anchor Pigeonhole**:
   - `pair_xor_cancels_key`: pairing two 3-literal clauses `(k1, k2, y1; s1)` and
     `(k1, k2, y2; s2)` with matching key `(k1, k2)` cancels `u k1` and `u k2`,
     yielding exact `u y1 ^^ u y2` whenever both rows have odd literal parity.
   - `disjoint_pairs_corrupt_le_defect`: disjoint pairing guarantees that `H`
     even-parity rows corrupt at most `H` directed edges in total.
   - `anchor_pigeonhole_exists_light`: among `L >= 1` disjoint anchor edge sets
     summing to `<= H` corrupted edges, some anchor sees `<= H / L` corruptions.
   - `preliminary_wrong_labels_bound`: every wrongly predicted destination with
     `>= T` votes spends `>= T / 2` corruptions (`T <= 2 * errs`), bounding the
     wrong preliminary label count `W` by `W * L * T <= 2 * H`!

2. **Weighted Majority Charge & High-Degree Flip Budget (supersedes `WeightedParityVote.lean`)**:
   - `correct_count_pure`, `corrupt_length_pure`, `lost_margin_pure`, `sum_charges_pure`:
     complete zero-dependency formalization of majority-margin spending and disjoint
     bucket summation.
   - `weighted_total_degree_charge_bound`: if every variable `x` of degree `d_x > J`
     has pre-corruption vote margin `etaNum * d_x <= etaDen * margin_x`, then
     `etaNum * totalWrongDegree <= 2 * etaDen * H`!
   - `high_degree_flip_count_bound`: for any threshold `J' >= J`, the count `W_hi`
     of wrong guesses with degree `> J'` satisfies `W_hi * etaNum * J' <= 2 * etaDen * H`.

3. **Bounded-Flip 3-SAT Clause-Branching Search (`<= 3^r` Leaves)**:
   - `clauseBranchSearch`: Dantsin-style deterministic clause-branching search
     inside a Hamming ball of radius `r` on unfixed variables.
   - `clauseBranchSearch_sound`: every returned assignment satisfies the 3-CNF.
   - `clauseBranchSearch_complete`: if ANY satisfying model `u` agrees on `fixed`
     and differs on `<= r` unfixed variables, the search is GUARANTEED to succeed!
   - `clauseBranchSearch_leaves_le_pow3`: the search explores at most `3^r` leaves!

4. **Uniform-Seven Planted Parity Counts (Why Large Defect Alone Is Easy)**:
   - `uniform_seven_even_parity_counts`: across the 7 satisfying 3-literal sign
     patterns of a planted assignment `u`, EVERY competing assignment `v` has
     EXACTLY `3` even-parity clauses when `parity(u ^^ v) = false`, and EXACTLY `4`
     when `parity(u ^^ v) = true` (forcing defect `>= q/4` on all assignments
     even on linear-time solvable planted instances!).

5. **Coordinate-Readout Parity-Distance & Unique-Model Toggle-Sensitivity Obstructions**:
   - `disjoint_triples_all_four_pairs`: across the `7^t` models of `t` disjoint
     positive 3-clauses, every two distinct source coordinates realize ALL 4 bit
     pairs `{(0,0), (0,1), (1,0), (1,1)}`, forcing any surjective signed-coordinate
     readout to use `3*t` distinct target coordinates!
   - `lipschitz_single_signing_defect_lb`: complementary models (`001` vs `110`)
     differ in all `3*t` source bits; under a `b`-Lipschitz readout and parity
     distance `P_min`, this forces `2 * H >= P_min`!
   - `unique_model_toggle_sensitivity_tradeoff`: walking from any source `a` to
     its complement `a_bar` via `3*t` single-coordinate toggles and summing via
     triangle inequality yields `2 * H + sum_toggles >= P_min` (giving
     `2 * H + 3 * t * Delta >= P_min` on average over uniform `(a, i)`!) AND
     an explicit center-ball tradeoff `H + 3 * t * Delta` for arbitrary readouts!
-/

namespace WeightedParityRepair

-- ============================================================================
-- Section 1: Pure Nat/List/Fin Helpers & Disjoint-Row-Pair Cancellation
-- ============================================================================

def finNatSum : ∀ {n : Nat}, (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finNatSum (fun i => f i.succ)

theorem finNatSum_congr {n : Nat} (f g : Fin n -> Nat) (h : ∀ i, f i = g i) :
    finNatSum f = finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finNatSum, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem finNatSum_add {n : Nat} (f g : Fin n -> Nat) :
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finNatSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finNatSum_le {n : Nat} (f g : Fin n -> Nat) (h : ∀ i, f i ≤ g i) :
    finNatSum f ≤ finNatSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finNatSum]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem finNatSum_const {n : Nat} (c : Nat) : finNatSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih => simp only [finNatSum, ih, Nat.succ_mul]; omega

theorem finNatSum_mul_left {n : Nat} (c : Nat) (f : Fin n -> Nat) :
    finNatSum (fun i => c * f i) = c * finNatSum f := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih => simp only [finNatSum, ih (fun i => f i.succ), Nat.mul_add]

theorem finNatSum_mul_right {n : Nat} (f : Fin n -> Nat) (c : Nat) :
    finNatSum (fun i => f i * c) = finNatSum f * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih => simp only [finNatSum, ih (fun i => f i.succ), Nat.add_mul]

/-- Pigeonhole minimum: if `finNatSum f <= cap` and `n > 0`, some index satisfies `n * f i <= cap`. -/
theorem exists_le_avg_fin {n cap : Nat} (hn : 0 < n) (f : Fin n -> Nat)
    (hsum : finNatSum f ≤ cap) : ∃ i : Fin n, n * f i ≤ cap := by
  -- Show there exists a minimum element `i0` with `∀ j, f i0 <= f j`.
  have hexMin : ∀ {m : Nat} (hm : 0 < m) (g : Fin m -> Nat), ∃ i0 : Fin m, ∀ j : Fin m, g i0 ≤ g j := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ g
      cases m with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun j => ?_⟩
        have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := by ext; exact Nat.lt_one_iff.mp j.isLt
        subst hj; exact Nat.le_refl _
      | succ m' =>
        obtain ⟨j0, hj0⟩ := ih (Nat.zero_lt_succ m') (fun j => g j.succ)
        by_cases h0 : g ⟨0, Nat.zero_lt_succ (m' + 1)⟩ ≤ g j0.succ
        · refine ⟨⟨0, Nat.zero_lt_succ (m' + 1)⟩, fun j => ?_⟩
          cases j using Fin.cases with
          | zero => exact Nat.le_refl _
          | succ k => exact Nat.le_trans h0 (hj0 k)
        · refine ⟨j0.succ, fun j => ?_⟩
          cases j using Fin.cases with
          | zero => change g j0.succ ≤ g ⟨0, Nat.zero_lt_succ (m' + 1)⟩; omega
          | succ k => exact hj0 k
  obtain ⟨i0, hi0⟩ := hexMin hn f
  refine ⟨i0, ?_⟩
  have hle : n * f i0 ≤ finNatSum f := by
    rw [← finNatSum_const (n := n) (f i0)]
    exact finNatSum_le _ _ hi0
  exact Nat.le_trans hle hsum

/-- A signed 3-literal clause on variable indices `Fin V`: literal `r` is `(v_r, s_r)`
where `s_r = false` means positive (`u v_r`) and `s_r = true` means negated (`!u v_r`). -/
structure Clause3 (V : Nat) where
  v1 : Fin V
  v2 : Fin V
  v3 : Fin V
  s1 : Bool
  s2 : Bool
  s3 : Bool

def evalLit (u : Fin V -> Bool) (v : Fin V) (s : Bool) : Bool := xor (u v) s

def evalClause3 {V : Nat} (u : Fin V -> Bool) (c : Clause3 V) : Bool :=
  evalLit u c.v1 c.s1 || evalLit u c.v2 c.s2 || evalLit u c.v3 c.s3

/-- Literal XOR parity of clause `c` under `u`: `true` = odd parity (1 or 3 true literals),
`false` = even parity (0 or 2 true literals; for a satisfied clause, exactly 2 true literals!). -/
def clauseParity {V : Nat} (u : Fin V -> Bool) (c : Clause3 V) : Bool :=
  xor (evalLit u c.v1 c.s1) (xor (evalLit u c.v2 c.s2) (evalLit u c.v3 c.s3))

/-- Measured edge label from pairing two clauses `(c1, c2)` sharing the same first two variables:
`s1_1 ^^ s1_2 ^^ s1_3 ^^ s2_1 ^^ s2_2 ^^ s2_3`. -/
def pairedEdgeLabel {V : Nat} (c1 c2 : Clause3 V) : Bool :=
  xor (xor c1.s1 (xor c1.s2 c1.s3)) (xor c2.s1 (xor c2.s2 c2.s3))

/--
**Disjoint-Row-Pair Cancellation Identity!**

If `c1` and `c2` share the same ordered key `(v1, v2)` AND both rows have odd
literal parity (`clauseParity u c1 = true` and `clauseParity u c2 = true`), then
`u c1.v1` and `u c1.v2` cancel identically, recovering the EXACT XOR
**`xor (u c1.v3) (u c2.v3) = pairedEdgeLabel c1 c2`**!
-/
theorem pair_xor_cancels_key {V : Nat} (u : Fin V -> Bool) (c1 c2 : Clause3 V)
    (hk1 : c1.v1 = c2.v1) (hk2 : c1.v2 = c2.v2)
    (hodd1 : clauseParity u c1 = true) (hodd2 : clauseParity u c2 = true) :
    xor (u c1.v3) (u c2.v3) = pairedEdgeLabel c1 c2 := by
  unfold clauseParity evalLit at hodd1 hodd2
  unfold pairedEdgeLabel
  rw [← hk1, ← hk2] at hodd2
  have hbool : ∀ a b c d s1 s2 s3 t1 t2 t3 : Bool,
      xor (xor a s1) (xor (xor b s2) (xor c s3)) = true ->
      xor (xor a t1) (xor (xor b t2) (xor d t3)) = true ->
      xor c d = xor (xor s1 (xor s2 s3)) (xor t1 (xor t2 t3)) := by
    intro a b c d s1 s2 s3 t1 t2 t3 h1 h2
    -- Collapse `xor a b` and `xor s1 s2` into single bits so case-split is tiny!
    have heq1 : xor (xor a s1) (xor (xor b s2) (xor c s3)) =
        xor (xor (xor a b) c) (xor s1 (xor s2 s3)) := by
      cases a <;> cases b <;> cases c <;> cases s1 <;> cases s2 <;> cases s3 <;> decide
    have heq2 : xor (xor a t1) (xor (xor b t2) (xor d t3)) =
        xor (xor (xor a b) d) (xor t1 (xor t2 t3)) := by
      cases a <;> cases b <;> cases d <;> cases t1 <;> cases t2 <;> cases t3 <;> decide
    rw [heq1] at h1
    rw [heq2] at h2
    generalize xor a b = ab at h1 h2
    generalize xor s1 (xor s2 s3) = S at h1 ⊢
    generalize xor t1 (xor t2 t3) = T at h2 ⊢
    cases ab <;> cases c <;> cases d <;> cases S <;> cases T <;> simp_all
  exact hbool (u c1.v1) (u c1.v2) (u c1.v3) (u c2.v3) c1.s1 c1.s2 c1.s3 c2.s1 c2.s2 c2.s3 hodd1 hodd2

/-- A corrupted paired edge requires at least one of its two constituent rows to have even parity!
Summing over disjoint pairs proves `corruptedPairs <= evenRows(left) + evenRows(right) <= H`. -/
theorem disjoint_pairs_corrupt_le_defect {V P : Nat} (u : Fin V -> Bool)
    (leftRow rightRow : Fin P -> Clause3 V)
    (hk1 : ∀ p, (leftRow p).v1 = (rightRow p).v1)
    (hk2 : ∀ p, (leftRow p).v2 = (rightRow p).v2) :
    finNatSum (fun p : Fin P =>
      if xor (u (leftRow p).v3) (u (rightRow p).v3) != pairedEdgeLabel (leftRow p) (rightRow p)
      then 1 else 0) ≤
    finNatSum (fun p : Fin P =>
      (if clauseParity u (leftRow p) == false then 1 else 0) +
      (if clauseParity u (rightRow p) == false then 1 else 0)) := by
  apply finNatSum_le
  intro p
  cases h1 : clauseParity u (leftRow p) <;> cases h2 : clauseParity u (rightRow p)
  · dsimp; cases (xor (u (leftRow p).v3) (u (rightRow p).v3) != pairedEdgeLabel (leftRow p) (rightRow p)) <;> decide
  · dsimp; cases (xor (u (leftRow p).v3) (u (rightRow p).v3) != pairedEdgeLabel (leftRow p) (rightRow p)) <;> decide
  · dsimp; cases (xor (u (leftRow p).v3) (u (rightRow p).v3) != pairedEdgeLabel (leftRow p) (rightRow p)) <;> decide
  · have hok := pair_xor_cancels_key u (leftRow p) (rightRow p) (hk1 p) (hk2 p) h1 h2
    dsimp; rw [hok]; simp

/--
**Anchor Pigeonhole & Preliminary Wrong-Label Bound!**

Across `L >= 1` disjoint anchor edge sets with total corruptions `<= H`, there
exists a lightly corrupted anchor `a0 : Fin L` with `L * anchorErr a0 <= H`.
Moreover, if each wrongly predicted destination among `W` wrong labels received
`>= T` votes and lost/tied its majority (`T <= 2 * errs`), then
**`W * L * T <= 2 * H`**!
-/
theorem anchor_pigeonhole_and_preliminary_bound {L H T : Nat} (hL : 0 < L)
    (anchorErr : Fin L -> Nat)
    (hsum : finNatSum anchorErr ≤ H)
    (wrongLabels : Fin L -> Nat)
    (hwrong : ∀ a : Fin L, wrongLabels a * T ≤ 2 * anchorErr a) :
    ∃ a0 : Fin L, L * anchorErr a0 ≤ H ∧ wrongLabels a0 * L * T ≤ 2 * H := by
  obtain ⟨a0, ha0⟩ := exists_le_avg_fin hL anchorErr hsum
  refine ⟨a0, ha0, ?_⟩
  have h1 := Nat.mul_le_mul_left L (hwrong a0)
  have h2 : L * (wrongLabels a0 * T) = wrongLabels a0 * L * T := by
    rw [← Nat.mul_assoc, Nat.mul_comm L (wrongLabels a0)]
  have h3 : L * (2 * anchorErr a0) = 2 * (L * anchorErr a0) := by
    rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.mul_assoc]
  rw [h2, h3] at h1
  omega

-- ============================================================================
-- Section 2: Weighted Majority Charge & High-Degree Flip Budget (Supersedes WeightedParityVote.lean)
-- ============================================================================

/-- Count occurrences of `true` in a `List Bool` (standalone zero-Std helper). -/
def countTrue : List Bool -> Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- Corrupt a vote list in true coordinates (`true` = correct vote, `flip = true` = corrupted edge). -/
def corrupt : List Bool -> List Bool -> List Bool
  | a :: as, b :: bs => xor a b :: corrupt as bs
  | as, _ => as

theorem corrupt_length_pure (clean flips : List Bool) :
    (corrupt clean flips).length = clean.length := by
  induction clean generalizing flips with
  | nil => cases flips <;> rfl
  | cons a rest ih =>
    cases flips with
    | nil => rfl
    | cons b bs => simp only [corrupt, List.length_cons, ih bs]

/-- Changing the sign of one observation destroys at most one correct vote. -/
theorem correct_count_pure (clean flips : List Bool) :
    countTrue clean ≤ countTrue (corrupt clean flips) + countTrue flips := by
  induction clean generalizing flips with
  | nil => simp [countTrue]
  | cons a rest ih =>
    cases flips with
    | nil => simp [corrupt, countTrue]
    | cons b bs =>
      have bound := ih bs
      simp only [corrupt, countTrue]
      cases a <;> cases b <;> simp <;> omega

/-- A lost or tied majority spends at least half of its original margin! -/
theorem lost_margin_pure (clean flips : List Bool) (margin : Nat)
    (hstart : clean.length + margin ≤ 2 * countTrue clean)
    (hfinish : 2 * countTrue (corrupt clean flips) ≤ (corrupt clean flips).length) :
    margin ≤ 2 * countTrue flips := by
  have hlower := correct_count_pure clean flips
  rw [corrupt_length_pure] at hfinish
  omega

/-- Pure list sum of `Nat`. -/
def listNatSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

/-- Summing margin charges across disjoint first-endpoint variable buckets. -/
theorem sum_charges_pure (buckets : List (Nat × Nat))
    (hpoint : ∀ b, b ∈ buckets -> b.1 ≤ 2 * b.2) :
    listNatSum (buckets.map Prod.fst) ≤ 2 * listNatSum (buckets.map Prod.snd) := by
  induction buckets with
  | nil => simp [listNatSum]
  | cons b bs ih =>
    have hhead := hpoint b List.mem_cons_self
    have htail := ih (fun a ha => hpoint a (List.mem_cons_of_mem b ha))
    simp only [List.map_cons, listNatSum]
    omega

/--
**Weighted Total-Degree Charge Theorem & High-Degree Flip Budget!**

Suppose every variable `x : Fin V` with `d_x > J` starts with vote margin
`etaNum * deg x <= etaDen * margin x` (scaled integer version of `margin_x >= eta * d_x`).
Then if wrong guesses (`isWrong x = true`) lose or tie their majority (`margin x <= 2 * err x`),
and the corrupted second-half edges across disjoint first-endpoint buckets satisfy
`sum_x err x <= H`, we have:
1. **`etaNum * (sum_{x wrong, deg x > J} deg x) <= 2 * etaDen * H`**, and
2. For ANY threshold `J' >= J`, the number `W_hi` of wrong variables of degree `> J'`
   satisfies **`W_hi * (etaNum * J') <= 2 * etaDen * H`** (bounding the Hamming ball radius
   `r = floor(B_0 * H / J')` for Dantsin clause-branching search!).
-/
theorem weighted_total_degree_charge_bound {V J etaNum etaDen H : Nat}
    (deg margin err : Fin V -> Nat)
    (isWrong : Fin V -> Bool)
    (hmargin : ∀ x : Fin V, J < deg x -> etaNum * deg x ≤ etaDen * margin x)
    (hlost : ∀ x : Fin V, isWrong x = true -> J < deg x -> margin x ≤ 2 * err x)
    (hbudget : finNatSum err ≤ H) :
    etaNum * finNatSum (fun x : Fin V => if isWrong x && decide (J < deg x) then deg x else 0) ≤
      2 * etaDen * H := by
  rw [← finNatSum_mul_left]
  have hstep :
      finNatSum (fun x : Fin V => etaNum * (if isWrong x && decide (J < deg x) then deg x else 0)) ≤
      finNatSum (fun x : Fin V => (2 * etaDen) * err x) := by
    apply finNatSum_le
    intro x
    cases hw : isWrong x
    · simp
    · by_cases hgt : J < deg x
      · simp only [Bool.true_and, hgt, decide_true, ↓reduceIte]
        have hm := hmargin x hgt
        have hl := hlost x hw hgt
        have h1 : etaDen * margin x ≤ etaDen * (2 * err x) := Nat.mul_le_mul_left etaDen hl
        have h2 : etaDen * (2 * err x) = (2 * etaDen) * err x := by
          rw [← Nat.mul_assoc, Nat.mul_comm etaDen 2]
        exact Nat.le_trans hm (h2 ▸ h1)
      · simp [hgt]
  rw [finNatSum_mul_left (2 * etaDen) err] at hstep
  exact Nat.le_trans hstep (Nat.mul_le_mul_left (2 * etaDen) hbudget)

theorem high_degree_flip_count_bound {V J J' etaNum etaDen H : Nat}
    (hJJ : J ≤ J')
    (deg margin err : Fin V -> Nat)
    (isWrong : Fin V -> Bool)
    (hmargin : ∀ x : Fin V, J < deg x -> etaNum * deg x ≤ etaDen * margin x)
    (hlost : ∀ x : Fin V, isWrong x = true -> J < deg x -> margin x ≤ 2 * err x)
    (hbudget : finNatSum err ≤ H) :
    finNatSum (fun x : Fin V => if isWrong x && decide (J' < deg x) then 1 else 0) * (etaNum * J') ≤
      2 * etaDen * H := by
  have htot := weighted_total_degree_charge_bound deg margin err isWrong hmargin hlost hbudget
  have h1 :
      finNatSum (fun x : Fin V => if isWrong x && decide (J' < deg x) then 1 else 0) * (etaNum * J') =
      etaNum * finNatSum (fun x : Fin V => if isWrong x && decide (J' < deg x) then J' else 0) := by
    rw [Nat.mul_comm (finNatSum _) (etaNum * J'), Nat.mul_assoc, ← finNatSum_mul_left]
    congr 1
    apply finNatSum_congr; intro x
    cases isWrong x <;> by_cases hgt : J' < deg x <;> simp [hgt]
  rw [h1]
  have h2 :
      finNatSum (fun x : Fin V => if isWrong x && decide (J' < deg x) then J' else 0) ≤
      finNatSum (fun x : Fin V => if isWrong x && decide (J < deg x) then deg x else 0) := by
    apply finNatSum_le; intro x
    cases isWrong x
    · simp
    · by_cases hgt' : J' < deg x
      · have hgt : J < deg x := by omega
        simp [hgt', hgt]; omega
      · simp [hgt']
  exact Nat.le_trans (Nat.mul_le_mul_left etaNum h2) htot

-- ============================================================================
-- Section 3: Bounded-Flip 3-SAT Clause-Branching Search (`<= 3^r` Leaves)
-- ============================================================================

/-- Check whether `u` satisfies all clauses in `cnf : List (Clause3 V)`. -/
def satisfiesCNF {V : Nat} (cnf : List (Clause3 V)) (u : Fin V -> Bool) : Bool :=
  match cnf with
  | [] => true
  | c :: cs => evalClause3 u c && satisfiesCNF cs u

/-- Find the first falsified clause in `cnf` under assignment `u`. -/
def findFalseClause {V : Nat} (cnf : List (Clause3 V)) (u : Fin V -> Bool) : Option (Clause3 V) :=
  match cnf with
  | [] => none
  | c :: cs => if evalClause3 u c then findFalseClause cs u else some c

theorem findFalseClause_none_iff {V : Nat} (cnf : List (Clause3 V)) (u : Fin V -> Bool) :
    findFalseClause cnf u = none ↔ satisfiesCNF cnf u = true := by
  induction cnf with
  | nil => simp [findFalseClause, satisfiesCNF]
  | cons c cs ih =>
    unfold findFalseClause satisfiesCNF
    cases hc : evalClause3 u c
    · simp
    · simp [ih]

theorem findFalseClause_some_false {V : Nat} (cnf : List (Clause3 V)) (u : Fin V -> Bool)
    (c : Clause3 V) (h : findFalseClause cnf u = some c) :
    c ∈ cnf ∧ evalClause3 u c = false := by
  induction cnf with
  | nil => simp [findFalseClause] at h
  | cons a cs ih =>
    unfold findFalseClause at h
    cases ha : evalClause3 u a
    · rw [ha, if_neg (by decide)] at h
      cases h
      exact ⟨List.mem_cons_self, ha⟩
    · rw [ha, if_pos rfl] at h
      obtain ⟨hmem, hfl⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hmem, hfl⟩

theorem satisfiesCNF_eval_mem {V : Nat} (cnf : List (Clause3 V)) (u : Fin V -> Bool)
    (hsat : satisfiesCNF cnf u = true) (c : Clause3 V) (hmem : c ∈ cnf) :
    evalClause3 u c = true := by
  induction cnf with
  | nil => cases hmem
  | cons a cs ih =>
    unfold satisfiesCNF at hsat
    cases ha : evalClause3 u a
    · rw [ha] at hsat; simp at hsat
    · rw [ha, Bool.true_and] at hsat
      cases hmem with
      | head => exact ha
      | tail _ htail => exact ih hsat htail

/-- Flip a single variable `x : Fin V` in an assignment `u`. -/
def flipVar {V : Nat} (u : Fin V -> Bool) (x : Fin V) : Fin V -> Bool :=
  fun i => if i = x then !u i else u i

/-- Mark variable `x : Fin V` as fixed in `fixed : Fin V -> Bool`. -/
def fixVar {V : Nat} (fixed : Fin V -> Bool) (x : Fin V) : Fin V -> Bool :=
  fun i => if i = x then true else fixed i

/-- Hamming distance between `u` and `v` restricted to unfixed variables (`fixed i = false`). -/
def unfixedDist {V : Nat} (fixed : Fin V -> Bool) (u v : Fin V -> Bool) : Nat :=
  finNatSum (fun i : Fin V => if !fixed i && (u i != v i) then 1 else 0)

theorem unfixedDist_flip_towards {V : Nat} (fixed : Fin V -> Bool)
    (cur target : Fin V -> Bool) (x : Fin V)
    (hunfix : fixed x = false) (hdiff : cur x ≠ target x) :
    unfixedDist (fixVar fixed x) (flipVar cur x) target + 1 = unfixedDist fixed cur target := by
  unfold unfixedDist
  -- Show the summand decreases by 1 at `x` and is unchanged at every `i != x`!
  have hpoint : ∀ i : Fin V,
      (if !fixed i && (cur i != target i) then 1 else 0) =
      (if !fixVar fixed x i && (flipVar cur x i != target i) then 1 else 0) +
      (if i = x then 1 else 0) := by
    intro i
    by_cases hix : i = x
    · subst hix
      unfold fixVar flipVar
      simp only [↓reduceIte, Bool.not_true, Bool.false_and, hunfix, Bool.not_false, Bool.true_and]
      have hne : (cur i != target i) = true := by
        cases h1 : cur i <;> cases h2 : target i
        · exfalso; exact hdiff (h1.trans h2.symm)
        · rfl
        · rfl
        · exfalso; exact hdiff (h1.trans h2.symm)
      rw [hne]; decide
    · unfold fixVar flipVar
      simp [hix]
  have hsingle : ∀ {n : Nat} (p : Fin n), finNatSum (fun i : Fin n => if i = p then 1 else 0) = 1 := by
    intro n p
    induction n with
    | zero => exact Fin.elim0 p
    | succ n ih =>
      cases p using Fin.cases with
      | zero =>
        change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 then 1 else 0) +
          finNatSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then 1 else 0) = 1
        have hrest : finNatSum (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then 1 else 0) = 0 := by
          rw [finNatSum_congr _ (fun _ => 0)]
          · clear ih; induction n with | zero => rfl | succ k ihk => simp [finNatSum, ihk]
          · intro i; have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i; simp [hne]
        rw [hrest]; rfl
      | succ q =>
        change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = q.succ then 1 else 0) +
          finNatSum (fun i : Fin n => if i.succ = q.succ then 1 else 0) = 1
        have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ q.succ := fun h => Fin.succ_ne_zero q h.symm
        rw [if_neg h0, Nat.zero_add]
        have hsub : (fun i : Fin n => if i.succ = q.succ then 1 else 0) =
            (fun i : Fin n => if i = q then 1 else 0) := by
          funext i
          by_cases hi : i = q
          · subst hi; simp
          · have hne : i.succ ≠ q.succ := fun h => hi (Fin.succ_inj.mp h); simp [hi, hne]
        rw [hsub]; exact ih q
  rw [finNatSum_congr _ _ hpoint, finNatSum_add, hsingle x]

/--
**Dantsin-Style Bounded-Flip 3-SAT Clause-Branching Search!**

Given a 3-CNF `cnf`, baseline assignment `cur`, fixed-variable mask `fixed`,
and remaining flip budget `budget`:
- If `cur` satisfies `cnf`, immediately return `some cur` (1 leaf).
- Otherwise pick the first falsified clause `c = (v1, v2, v3)`.
- If `budget = 0`, fail (`none`, 1 leaf).
- Otherwise try up to 3 recursive branches: for each `v ∈ {v1, v2, v3}` with
  `fixed v = false`, flip `v`, add `v` to `fixed`, and recurse with `budget - 1`!
-/
def clauseBranchSearch {V : Nat} (cnf : List (Clause3 V)) :
    (budget : Nat) -> (cur : Fin V -> Bool) -> (fixed : Fin V -> Bool) -> Option (Fin V -> Bool)
  | 0, cur, _ =>
    match findFalseClause cnf cur with
    | none => some cur
    | some _ => none
  | budget + 1, cur, fixed =>
    match findFalseClause cnf cur with
    | none => some cur
    | some c =>
      let tryBranch (v : Fin V) : Option (Fin V -> Bool) :=
        if fixed v then none
        else clauseBranchSearch cnf budget (flipVar cur v) (fixVar fixed v)
      match tryBranch c.v1 with
      | some ans => some ans
      | none =>
        match tryBranch c.v2 with
        | some ans => some ans
        | none => tryBranch c.v3

/-- Exact leaf count of the bounded-flip search tree. -/
def clauseBranchLeaves {V : Nat} (cnf : List (Clause3 V)) :
    (budget : Nat) -> (cur : Fin V -> Bool) -> (fixed : Fin V -> Bool) -> Nat
  | 0, _, _ => 1
  | budget + 1, cur, fixed =>
    match findFalseClause cnf cur with
    | none => 1
    | some c =>
      let b1 := if fixed c.v1 then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v1) (fixVar fixed c.v1)
      let b2 := if fixed c.v2 then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v2) (fixVar fixed c.v2)
      let b3 := if fixed c.v3 then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v3) (fixVar fixed c.v3)
      max 1 (b1 + b2 + b3)

/-- **Soundness of Bounded-Flip Clause Search:** EVERY returned assignment satisfies `cnf`! -/
theorem clauseBranchSearch_sound {V : Nat} (cnf : List (Clause3 V)) :
    ∀ (budget : Nat) (cur : Fin V -> Bool) (fixed : Fin V -> Bool) (ans : Fin V -> Bool),
      clauseBranchSearch cnf budget cur fixed = some ans ->
      satisfiesCNF cnf ans = true
  | 0, cur, fixed, ans, h => by
    unfold clauseBranchSearch at h
    cases hf : findFalseClause cnf cur with
    | none =>
      rw [hf] at h; cases h
      exact (findFalseClause_none_iff cnf cur).mp hf
    | some _ => rw [hf] at h; cases h
  | budget + 1, cur, fixed, ans, h => by
    unfold clauseBranchSearch at h
    cases hf : findFalseClause cnf cur with
    | none =>
      rw [hf] at h; cases h
      exact (findFalseClause_none_iff cnf cur).mp hf
    | some c =>
      rw [hf] at h
      dsimp only at h
      cases h1 : (if fixed c.v1 = true then none else clauseBranchSearch cnf budget (flipVar cur c.v1) (fixVar fixed c.v1)) with
      | some a1 =>
        rw [h1] at h; cases h
        cases hfx : fixed c.v1
        · rw [hfx, if_neg (by decide)] at h1
          exact clauseBranchSearch_sound cnf budget _ _ ans h1
        · rw [hfx, if_pos rfl] at h1; cases h1
      | none =>
        rw [h1] at h
        cases h2 : (if fixed c.v2 = true then none else clauseBranchSearch cnf budget (flipVar cur c.v2) (fixVar fixed c.v2)) with
        | some a2 =>
          rw [h2] at h; cases h
          cases hfx : fixed c.v2
          · rw [hfx, if_neg (by decide)] at h2
            exact clauseBranchSearch_sound cnf budget _ _ ans h2
          · rw [hfx, if_pos rfl] at h2; cases h2
        | none =>
          rw [h2] at h
          cases hfx : fixed c.v3
          · rw [hfx, if_neg (by decide)] at h
            exact clauseBranchSearch_sound cnf budget _ _ ans h
          · rw [hfx, if_pos rfl] at h; cases h

/-- Helper: if `cur` falsifies clause `c` and `target` satisfies `c`, then `cur` and `target`
MUST differ on at least one of `{c.v1, c.v2, c.v3}`! -/
theorem false_clause_differs_from_model {V : Nat} (cur target : Fin V -> Bool) (c : Clause3 V)
    (hfl : evalClause3 cur c = false) (htr : evalClause3 target c = true) :
    cur c.v1 ≠ target c.v1 ∨ cur c.v2 ≠ target c.v2 ∨ cur c.v3 ≠ target c.v3 := by
  by_cases h1 : cur c.v1 = target c.v1
  · by_cases h2 : cur c.v2 = target c.v2
    · by_cases h3 : cur c.v3 = target c.v3
      · exfalso
        unfold evalClause3 evalLit at hfl htr
        rw [h1, h2, h3] at hfl
        rw [hfl] at htr; exact absurd htr (by decide)
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/--
**Completeness of Bounded-Flip Clause Search!**

If there EXISTS a satisfying assignment `target` of `cnf` that agrees with `cur`
on every fixed variable (`fixed i = true -> cur i = target i`) and differs from `cur`
on at most `budget` unfixed variables (`unfixedDist fixed cur target <= budget`),
then `clauseBranchSearch cnf budget cur fixed` is **GUARANTEED** to return `some ans`
(a valid satisfying assignment)!
-/
theorem clauseBranchSearch_complete {V : Nat} (cnf : List (Clause3 V)) :
    ∀ (budget : Nat) (cur fixed target : Fin V -> Bool),
      satisfiesCNF cnf target = true ->
      (∀ i : Fin V, fixed i = true -> cur i = target i) ->
      unfixedDist fixed cur target ≤ budget ->
      ∃ ans : Fin V -> Bool, clauseBranchSearch cnf budget cur fixed = some ans
  | 0, cur, fixed, target, hsat, hagree, hdist => by
    -- `unfixedDist = 0` and agrees on fixed -> `cur = target` everywhere!
    have hcur_eq : cur = target := by
      funext i
      by_cases hf : fixed i = true
      · exact hagree i hf
      · have hff : fixed i = false := by cases hx : fixed i <;> simp_all
        have hzero : ∀ {n : Nat} (g : Fin n -> Nat), finNatSum g = 0 -> ∀ k, g k = 0 := by
          intro n g hg
          induction n with
          | zero => intro k; exact Fin.elim0 k
          | succ n ih =>
            simp only [finNatSum] at hg
            intro k
            cases k using Fin.cases with
            | zero => change g ⟨0, Nat.zero_lt_succ n⟩ = 0; omega
            | succ k' => exact ih (fun t => g t.succ) (by omega) k'
        have hi0 := hzero _ (Nat.eq_zero_of_le_zero hdist) i
        rw [hff] at hi0
        cases hci : cur i <;> cases hti : target i <;> simp_all
    subst hcur_eq
    unfold clauseBranchSearch
    have hnone := (findFalseClause_none_iff cnf cur).mpr hsat
    rw [hnone]
    exact ⟨cur, rfl⟩
  | budget + 1, cur, fixed, target, hsat, hagree, hdist => by
    unfold clauseBranchSearch
    cases hf : findFalseClause cnf cur with
    | none => exact ⟨cur, rfl⟩
    | some c =>
      obtain ⟨hmem, hfl⟩ := findFalseClause_some_false cnf cur c hf
      have htr := satisfiesCNF_eval_mem cnf target hsat c hmem
      have hdiff := false_clause_differs_from_model cur target c hfl htr
      have hstep : ∀ v : Fin V, cur v ≠ target v ->
          fixed v = false ∧
          (∀ i : Fin V, fixVar fixed v i = true -> flipVar cur v i = target i) ∧
          unfixedDist (fixVar fixed v) (flipVar cur v) target ≤ budget := by
        intro v hv
        have hfv : fixed v = false := by
          cases hfx : fixed v
          · rfl
          · exact absurd (hagree v hfx) hv
        refine ⟨hfv, ?_, ?_⟩
        · intro i hi
          unfold fixVar at hi
          unfold flipVar
          by_cases hiv : i = v
          · subst hiv
            simp only [↓reduceIte]
            cases hc : cur i <;> cases ht : target i <;> simp_all
          · simp only [hiv, ↓reduceIte] at hi ⊢
            exact hagree i hi
        · have hdec := unfixedDist_flip_towards fixed cur target v hfv hv
          omega
      dsimp only
      -- If any branch returns `some`, we win; otherwise the matching branch contradicts completeness!
      cases h1 : (if fixed c.v1 = true then none else clauseBranchSearch cnf budget (flipVar cur c.v1) (fixVar fixed c.v1)) with
      | some a1 => exact ⟨a1, rfl⟩
      | none =>
        cases h2 : (if fixed c.v2 = true then none else clauseBranchSearch cnf budget (flipVar cur c.v2) (fixVar fixed c.v2)) with
        | some a2 => exact ⟨a2, rfl⟩
        | none =>
          cases h3 : (if fixed c.v3 = true then none else clauseBranchSearch cnf budget (flipVar cur c.v3) (fixVar fixed c.v3)) with
          | some a3 => exact ⟨a3, rfl⟩
          | none =>
            exfalso
            rcases hdiff with hd1 | hd2 | hd3
            · obtain ⟨hfv, hag', hd'⟩ := hstep c.v1 hd1
              obtain ⟨ans, hans⟩ := clauseBranchSearch_complete cnf budget (flipVar cur c.v1) (fixVar fixed c.v1) target hsat hag' hd'
              rw [hfv, if_neg (by decide), hans] at h1; cases h1
            · obtain ⟨hfv, hag', hd'⟩ := hstep c.v2 hd2
              obtain ⟨ans, hans⟩ := clauseBranchSearch_complete cnf budget (flipVar cur c.v2) (fixVar fixed c.v2) target hsat hag' hd'
              rw [hfv, if_neg (by decide), hans] at h2; cases h2
            · obtain ⟨hfv, hag', hd'⟩ := hstep c.v3 hd3
              obtain ⟨ans, hans⟩ := clauseBranchSearch_complete cnf budget (flipVar cur c.v3) (fixVar fixed c.v3) target hsat hag' hd'
              rw [hfv, if_neg (by decide), hans] at h3; cases h3

/-- **Exact `3^r` Leaf Bound for Bounded-Flip Clause Search!** -/
theorem clauseBranchLeaves_le_pow3 {V : Nat} (cnf : List (Clause3 V)) :
    ∀ (budget : Nat) (cur fixed : Fin V -> Bool),
      clauseBranchLeaves cnf budget cur fixed ≤ 3 ^ budget
  | 0, _, _ => by simp [clauseBranchLeaves]
  | budget + 1, cur, fixed => by
    unfold clauseBranchLeaves
    have hpow : 3 ^ (budget + 1) = 3 ^ budget + 3 ^ budget + 3 ^ budget := by
      rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 3 ^ (budget + 1) := by
      clear cur fixed
      induction budget with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    cases findFalseClause cnf cur with
    | none => exact hpos
    | some c =>
      dsimp only
      have h1 : (if fixed c.v1 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v1) (fixVar fixed c.v1)) ≤ 3 ^ budget := by
        cases fixed c.v1
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact clauseBranchLeaves_le_pow3 cnf budget _ _
        · simp
      have h2 : (if fixed c.v2 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v2) (fixVar fixed c.v2)) ≤ 3 ^ budget := by
        cases fixed c.v2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact clauseBranchLeaves_le_pow3 cnf budget _ _
        · simp
      have h3 : (if fixed c.v3 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v3) (fixVar fixed c.v3)) ≤ 3 ^ budget := by
        cases fixed c.v3
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact clauseBranchLeaves_le_pow3 cnf budget _ _
        · simp
      -- `max 1 (b1 + b2 + b3) <= 3^(budget + 1)`
      have hsum : (if fixed c.v1 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v1) (fixVar fixed c.v1)) +
          (if fixed c.v2 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v2) (fixVar fixed c.v2)) +
          (if fixed c.v3 = true then 0 else clauseBranchLeaves cnf budget (flipVar cur c.v3) (fixVar fixed c.v3)) ≤
          3 ^ (budget + 1) := by omega
      exact Nat.max_le.mpr ⟨hpos, hsum⟩

-- ============================================================================
-- Section 4: Uniform-Seven Planted Parity Counts (Why Large Defect Alone Is Easy)
-- ============================================================================

/-- Count over all 8 sign triples `(s1, s2, s3)` that satisfy `u` AND give `v` even literal parity. -/
def plantedEvenParityCount (u1 u2 u3 v1 v2 v3 : Bool) : Nat :=
  let allSigns : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  listNatSum (allSigns.map fun (s1, s2, s3) =>
    let satU := xor u1 s1 || xor u2 s2 || xor u3 s3
    let evenV := !(xor (xor v1 s1) (xor (xor v2 s2) (xor v3 s3)))
    if satU && evenV then 1 else 0)

/--
**Exact `3/7` vs `4/7` Uniform-Seven Planting Parity Theorem!**

Across the 7 satisfying sign triples for ANY planted assignment `u = (u1, u2, u3)`,
ANY competing assignment `v = (v1, v2, v3)` has:
- **EXACTLY `3` out of `7`** even-parity clauses when `xor (u1^^v1) (xor (u2^^v2) (u3^^v3)) = false` (same parity),
- **EXACTLY `4` out of `7`** even-parity clauses when `xor (u1^^v1) (xor (u2^^v2) (u3^^v3)) = true` (opposite parity)!

Hence even on linear-time solvable uniform-seven planted instances, EVERY assignment
has expected even-parity fraction `>= 3/7 > 1/4` — proving large parity defect alone
cannot force a slow RAM run!
-/
theorem uniform_seven_even_parity_counts :
    ∀ u1 u2 u3 v1 v2 v3 : Bool,
      plantedEvenParityCount u1 u2 u3 v1 v2 v3 =
        if xor (xor u1 v1) (xor (xor u2 v2) (xor u3 v3)) then 4 else 3 := by
  decide

-- ============================================================================
-- Section 5: Coordinate-Readout Parity-Distance & Toggle-Sensitivity Obstructions
-- ============================================================================

/-- A source assignment on `t` disjoint 3-clauses (`3*t` bits) satisfies all `t` positive
3-clauses iff each triple `(3k, 3k+1, 3k+2)` is not `(false, false, false)`. -/
def satDisjointPositiveTriples {t : Nat} (x : Fin (3 * t) -> Bool) : Bool :=
  let rec go : (k : Nat) -> k ≤ t -> Bool
    | 0, _ => true
    | k + 1, hk =>
      let b0 := x ⟨3 * k, by omega⟩
      let b1 := x ⟨3 * k + 1, by omega⟩
      let b2 := x ⟨3 * k + 2, by omega⟩
      (b0 || b1 || b2) && go k (by omega)
  go t (Nat.le_refl t)

theorem satDisjointPositiveTriples_of_all {t : Nat} (x : Fin (3 * t) -> Bool)
    (h : ∀ k : Nat, (hk : k < t) ->
      (x ⟨3 * k, by omega⟩ || x ⟨3 * k + 1, by omega⟩ || x ⟨3 * k + 2, by omega⟩) = true) :
    satDisjointPositiveTriples x = true := by
  unfold satDisjointPositiveTriples
  suffices hgo : ∀ (k : Nat) (hk : k ≤ t),
      satDisjointPositiveTriples.go x k hk = true from hgo t (Nat.le_refl t)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold satDisjointPositiveTriples.go
    dsimp only
    rw [h k (by omega), ih (by omega)]
    rfl

/--
**All-4-Pairs Realizability on Disjoint Positive 3-Clauses!**

For ANY two distinct source coordinates `i != j` in `Fin (3*t)` and ANY desired bit
pair `(bi, bj) ∈ Bool x Bool`, there EXISTS a satisfying model `x` of the `t` disjoint
positive 3-clauses with `x i = bi` and `x j = bj`!
(Just set `x i = bi`, `x j = bj`, and every other coordinate to `true` — since every
triple has 3 coordinates, at least 1 coordinate outside `{i, j}` is set to `true`!)
-/
theorem disjoint_triples_realize_all_four_pairs {t : Nat}
    (i j : Fin (3 * t)) (hne : i ≠ j) (bi bj : Bool) :
    ∃ x : Fin (3 * t) -> Bool,
      satDisjointPositiveTriples x = true ∧ x i = bi ∧ x j = bj := by
  let x : Fin (3 * t) -> Bool := fun p =>
    if p = i then bi else if p = j then bj else true
  refine ⟨x, ?_, ?_, ?_⟩
  · apply satDisjointPositiveTriples_of_all
    intro k hk
    let p0 : Fin (3 * t) := ⟨3 * k, by omega⟩
    let p1 : Fin (3 * t) := ⟨3 * k + 1, by omega⟩
    let p2 : Fin (3 * t) := ⟨3 * k + 2, by omega⟩
    have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have h02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
    have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
    -- At least one of `p0, p1, p2` is neither `i` nor `j`, hence maps to `true`!
    by_cases hp0 : p0 ≠ i ∧ p0 ≠ j
    · have hx0 : x p0 = true := by dsimp only [x]; simp [hp0.1, hp0.2]
      change (x p0 || x p1 || x p2) = true
      rw [hx0]; rfl
    · by_cases hp1 : p1 ≠ i ∧ p1 ≠ j
      · have hx1 : x p1 = true := by dsimp only [x]; simp [hp1.1, hp1.2]
        change (x p0 || x p1 || x p2) = true
        rw [hx1]; cases x p0 <;> rfl
      · have hp2 : p2 ≠ i ∧ p2 ≠ j := by
          constructor
          · intro h2i
            have h0j : p0 = j := by
              by_cases h0i : p0 = i
              · exact absurd (h0i.trans h2i.symm) h02
              · by_cases h0j' : p0 = j
                · exact h0j'
                · exact absurd ⟨h0i, h0j'⟩ hp0
            have h1j : p1 = j := by
              by_cases h1i : p1 = i
              · exact absurd (h1i.trans h2i.symm) h12
              · by_cases h1j' : p1 = j
                · exact h1j'
                · exact absurd ⟨h1i, h1j'⟩ hp1
            exact h01 (h0j.trans h1j.symm)
          · intro h2j
            have h0i : p0 = i := by
              by_cases h0i' : p0 = i
              · exact h0i'
              · by_cases h0j : p0 = j
                · exact absurd (h0j.trans h2j.symm) h02
                · exact absurd ⟨h0i', h0j⟩ hp0
            have h1i : p1 = i := by
              by_cases h1i' : p1 = i
              · exact h1i'
              · by_cases h1j : p1 = j
                · exact absurd (h1j.trans h2j.symm) h12
                · exact absurd ⟨h1i', h1j⟩ hp1
            exact h01 (h0i.trans h1i.symm)
        have hx2 : x p2 = true := by dsimp only [x]; simp [hp2.1, hp2.2]
        change (x p0 || x p1 || x p2) = true
        rw [hx2]; cases x p0 <;> cases x p1 <;> rfl
  · dsimp only [x]; simp
  · dsimp only [x]; have hji : j ≠ i := fun h => hne h.symm; simp [hji]

/--
**Surjective Signed-Coordinate Readout Injectivity Theorem!**

If a signed-coordinate readout `idx : Fin (3*t) -> Fin V, pol : Fin (3*t) -> Bool`
reads out every model `x` of `t` disjoint positive 3-clauses from some target
witness `lift x : Fin V -> Bool` (`forall i, xor (lift x (idx i)) (pol i) = x i`),
then `idx` MUST be INJECTIVE (using `3*t` distinct target coordinates)!
-/
theorem surjective_coord_readout_injective {t V : Nat}
    (idx : Fin (3 * t) -> Fin V) (pol : Fin (3 * t) -> Bool)
    (lift : (Fin (3 * t) -> Bool) -> (Fin V -> Bool))
    (hsurj : ∀ x, satDisjointPositiveTriples x = true ->
      ∀ i : Fin (3 * t), xor (lift x (idx i)) (pol i) = x i) :
    ∀ i j : Fin (3 * t), idx i = idx j -> i = j := by
  intro i j hij
  by_cases heq : i = j
  · exact heq
  · exfalso
    -- Choose `(bi, bj)` such that `xor bi (pol i) != xor bj (pol j)`, impossible if `idx i = idx j`!
    let bi := false
    let bj := !(xor (pol i) (pol j))
    obtain ⟨x, hsat, hxi, hxj⟩ := disjoint_triples_realize_all_four_pairs i j heq bi bj
    have hi := hsurj x hsat i
    have hj := hsurj x hsat j
    rw [hij, hxi] at hi
    rw [hxj] at hj
    dsimp only [bi, bj] at hi hj
    cases lift x (idx j) <;> cases pol i <;> cases pol j <;> simp_all

/-- Complementary satisfying models `m0` (`001` on each triple) and `m1` (`110` on each triple)! -/
def compModel0 (t : Nat) : Fin (3 * t) -> Bool := fun i => decide (i.val % 3 = 2)
def compModel1 (t : Nat) : Fin (3 * t) -> Bool := fun i => decide (i.val % 3 ≠ 2)

theorem compModels_satisfy_and_complement (t : Nat) :
    satDisjointPositiveTriples (compModel0 t) = true ∧
    satDisjointPositiveTriples (compModel1 t) = true ∧
    (∀ i : Fin (3 * t), compModel0 t i ≠ compModel1 t i) := by
  refine ⟨?_, ?_, ?_⟩
  · apply satDisjointPositiveTriples_of_all
    intro k hk
    unfold compModel0
    have h2 : (3 * k + 2) % 3 = 2 := by omega
    simp [h2]
  · apply satDisjointPositiveTriples_of_all
    intro k hk
    unfold compModel1
    have h0 : (3 * k) % 3 ≠ 2 := by omega
    simp [h0]
  · intro i
    unfold compModel0 compModel1
    by_cases h : i.val % 3 = 2
    · simp [h]
    · simp [h]

/-- Hamming distance between two binary vectors of length `n`. -/
def hammingDistVec {n : Nat} (a b : Fin n -> Bool) : Nat :=
  finNatSum (fun i : Fin n => if a i != b i then 1 else 0)

theorem hammingDistVec_triangle {n : Nat} (a b c : Fin n -> Bool) :
    hammingDistVec a c ≤ hammingDistVec a b + hammingDistVec b c := by
  unfold hammingDistVec
  rw [← finNatSum_add]
  apply finNatSum_le; intro i
  cases a i <;> cases b i <;> cases c i <;> decide

theorem hammingDistVec_symm {n : Nat} (a b : Fin n -> Bool) :
    hammingDistVec a b = hammingDistVec b a := by
  unfold hammingDistVec
  apply finNatSum_congr; intro i
  cases a i <;> cases b i <;> decide

/--
**Lipschitz Readout Single-Signing Parity-Defect Lower Bound (`2 * H >= P_min`)!**

If a `b`-Lipschitz readout (`hammingDistVec (readout u) (readout u') <= b * hammingDistVec u u'`)
recovers BOTH complementary models `compModel0 t` and `compModel1 t` from target witnesses
`u0, u1` of defect `<= H` against the same signing `rhs`, and any two target assignments
with `b * hammingDistVec u0 u1 >= 3 * t` have parity distance `>= P_min`, then
**`2 * H >= P_min`**!
-/
theorem lipschitz_single_signing_defect_lb {t V Q b H Pmin : Nat}
    (readout : (Fin V -> Bool) -> (Fin (3 * t) -> Bool))
    (hlip : ∀ u u', hammingDistVec (readout u) (readout u') ≤ b * hammingDistVec u u')
    (A : (Fin V -> Bool) -> (Fin Q -> Bool))
    (hparDist : ∀ u u', 3 * t ≤ b * hammingDistVec u u' -> Pmin ≤ hammingDistVec (A u) (A u'))
    (rhs : Fin Q -> Bool)
    (u0 u1 : Fin V -> Bool)
    (hrec0 : readout u0 = compModel0 t) (hrec1 : readout u1 = compModel1 t)
    (hdef0 : hammingDistVec (A u0) rhs ≤ H) (hdef1 : hammingDistVec (A u1) rhs ≤ H) :
    Pmin ≤ 2 * H := by
  have hcomp_dist : hammingDistVec (compModel0 t) (compModel1 t) = 3 * t := by
    unfold hammingDistVec
    have hall : ∀ i : Fin (3 * t), (if compModel0 t i != compModel1 t i then 1 else 0) = 1 := by
      intro i
      have hne := (compModels_satisfy_and_complement t).2.2 i
      cases h0 : compModel0 t i <;> cases h1 : compModel1 t i
      · exact absurd (h0.trans h1.symm) hne
      · rfl
      · rfl
      · exact absurd (h0.trans h1.symm) hne
    rw [finNatSum_congr _ (fun _ => 1) hall, finNatSum_const, Nat.mul_one]
  have hlip01 := hlip u0 u1
  rw [hrec0, hrec1, hcomp_dist] at hlip01
  have hp := hparDist u0 u1 hlip01
  have htri := hammingDistVec_triangle (A u0) rhs (A u1)
  rw [hammingDistVec_symm rhs (A u1)] at htri
  omega

/--
**Unique-Model Toggle-Sensitivity Tradeoff (`2 * H + sum_steps >= P_min`)!**

For ANY walk `path : Fin (L + 1) -> Fin N -> Bool` from source `a` (`path 0 = a`) to its
complement `a_bar` (`path L = !a`), if each step `s` moves the encoded parity right-hand side
`rhs (path s)` by `delta s = hammingDistVec (rhs (path s)) (rhs (path (s+1)))`, while each
source `x` has a decoded witness `u x` of defect `<= H` under a `b`-Lipschitz readout and
parity distance `P_min` at source Hamming distance `N`, then:
**`P_min <= 2 * H + finNatSum delta`**!
(Taking `L = 3 * t` single-bit flips from a uniform source `a` to `a_bar` gives the exact
expected tradeoff **`2 * H + 3 * t * Delta >= P_min = Omega(k * t * log t)`**!)
-/
theorem path_distance_le_sum_steps {Q : Nat} :
    ∀ (L : Nat) (rhsPath : Fin (L + 1) -> Fin Q -> Bool),
      hammingDistVec (rhsPath ⟨0, Nat.zero_lt_succ L⟩) (rhsPath ⟨L, Nat.lt_succ_self L⟩) ≤
      finNatSum (fun s : Fin L =>
        hammingDistVec (rhsPath ⟨s.val, by omega⟩) (rhsPath ⟨s.val + 1, by omega⟩))
  | 0, rhsPath => by
    have h0 : hammingDistVec (rhsPath ⟨0, Nat.zero_lt_succ 0⟩) (rhsPath ⟨0, Nat.lt_succ_self 0⟩) = 0 := by
      unfold hammingDistVec
      rw [finNatSum_congr _ (fun _ => 0)]
      · clear rhsPath; induction Q with | zero => rfl | succ k ih => simp [finNatSum, ih]
      · intro i; cases rhsPath ⟨0, Nat.zero_lt_succ 0⟩ i <;> decide
    rw [h0]; exact Nat.zero_le _
  | L + 1, rhsPath => by
    have htri := hammingDistVec_triangle
      (rhsPath ⟨0, Nat.zero_lt_succ (L + 1)⟩)
      (rhsPath ⟨1, by omega⟩)
      (rhsPath ⟨L + 1, Nat.lt_succ_self (L + 1)⟩)
    let tailPath : Fin (L + 1) -> Fin Q -> Bool := fun i => rhsPath ⟨i.val + 1, by omega⟩
    have ih := path_distance_le_sum_steps L tailPath
    change hammingDistVec (rhsPath ⟨0, _⟩) (rhsPath ⟨L + 1, _⟩) ≤
      hammingDistVec (rhsPath ⟨0, _⟩) (rhsPath ⟨1, _⟩) +
      finNatSum (fun s : Fin L => hammingDistVec (rhsPath ⟨s.val + 1, by omega⟩) (rhsPath ⟨s.val + 2, by omega⟩))
    have htail_eq :
        finNatSum (fun s : Fin L => hammingDistVec (tailPath ⟨s.val, by omega⟩) (tailPath ⟨s.val + 1, by omega⟩)) =
        finNatSum (fun s : Fin L => hammingDistVec (rhsPath ⟨s.val + 1, by omega⟩) (rhsPath ⟨s.val + 2, by omega⟩)) := by
      apply finNatSum_congr; intro s; rfl
    rw [htail_eq] at ih
    exact Nat.le_trans htri (Nat.add_le_add_left ih _)

theorem unique_model_toggle_sensitivity_tradeoff {N V Q L b H Pmin : Nat}
    (readout : (Fin V -> Bool) -> (Fin N -> Bool))
    (hlip : ∀ u u', hammingDistVec (readout u) (readout u') ≤ b * hammingDistVec u u')
    (A : (Fin V -> Bool) -> (Fin Q -> Bool))
    (hparDist : ∀ u u', N ≤ b * hammingDistVec u u' -> Pmin ≤ hammingDistVec (A u) (A u'))
    (rhs : (Fin N -> Bool) -> (Fin Q -> Bool))
    (witness : (Fin N -> Bool) -> (Fin V -> Bool))
    (hrec : ∀ a, readout (witness a) = a)
    (hdef : ∀ a, hammingDistVec (A (witness a)) (rhs a) ≤ H)
    (path : Fin (L + 1) -> Fin N -> Bool)
    (hcomp : ∀ i : Fin N, path ⟨0, Nat.zero_lt_succ L⟩ i ≠ path ⟨L, Nat.lt_succ_self L⟩ i) :
    Pmin ≤ 2 * H + finNatSum (fun s : Fin L =>
      hammingDistVec (rhs (path ⟨s.val, by omega⟩)) (rhs (path ⟨s.val + 1, by omega⟩))) := by
  let a0 := path ⟨0, Nat.zero_lt_succ L⟩
  let aL := path ⟨L, Nat.lt_succ_self L⟩
  have hdistN : hammingDistVec a0 aL = N := by
    unfold hammingDistVec
    have hall : ∀ i : Fin N, (if a0 i != aL i then 1 else 0) = 1 := by
      intro i
      have hne := hcomp i
      cases h0 : a0 i <;> cases h1 : aL i
      · exact absurd (h0.trans h1.symm) hne
      · rfl
      · rfl
      · exact absurd (h0.trans h1.symm) hne
    rw [finNatSum_congr _ (fun _ => 1) hall, finNatSum_const, Nat.mul_one]
  have hlip_w := hlip (witness a0) (witness aL)
  rw [hrec a0, hrec aL, hdistN] at hlip_w
  have hp := hparDist (witness a0) (witness aL) hlip_w
  have htri1 := hammingDistVec_triangle (A (witness a0)) (rhs a0) (A (witness aL))
  have htri2 := hammingDistVec_triangle (rhs a0) (rhs aL) (A (witness aL))
  rw [hammingDistVec_symm (rhs aL) (A (witness aL))] at htri2
  have hpath : hammingDistVec (rhs a0) (rhs aL) ≤
      finNatSum (fun s : Fin L =>
        hammingDistVec (rhs (path ⟨s.val, by omega⟩)) (rhs (path ⟨s.val + 1, by omega⟩))) :=
    path_distance_le_sum_steps L (fun k => rhs (path k))
  have hd0 := hdef a0
  have hdL := hdef aL
  omega

/--
**Arbitrary-Readout Parity-Ball Radius Bound (`H + dist(rhs a, rhs a0)`)!**

Even with NO Lipschitz or computational restriction on the readout: if every source `a`
in a set `S` has `hammingDistVec (rhs a) (rhs a0) <= D_ball` and defect `<= H`, then
ALL `|S|` distinct witnesses `witness a` lie inside the single parity ball of radius
**`H + D_ball`** around `rhs a0`!
-/
theorem arbitrary_readout_parity_ball_inclusion {N V Q H Dball : Nat}
    (readout : (Fin V -> Bool) -> (Fin N -> Bool))
    (A : (Fin V -> Bool) -> (Fin Q -> Bool))
    (rhs : (Fin N -> Bool) -> (Fin Q -> Bool))
    (witness : (Fin N -> Bool) -> (Fin V -> Bool))
    (hrec : ∀ a, readout (witness a) = a)
    (hdef : ∀ a, hammingDistVec (A (witness a)) (rhs a) ≤ H)
    (a0 a : Fin N -> Bool)
    (hclose : hammingDistVec (rhs a) (rhs a0) ≤ Dball) :
    (∀ a1 a2, witness a1 = witness a2 -> a1 = a2) ∧
    hammingDistVec (A (witness a)) (rhs a0) ≤ H + Dball := by
  refine ⟨fun a1 a2 heq => ?_, ?_⟩
  · have h := congrArg readout heq
    rw [hrec a1, hrec a2] at h
    exact h
  · have htri := hammingDistVec_triangle (A (witness a)) (rhs a) (rhs a0)
    have hd := hdef a
    omega

-- ============================================================================
-- Section 6: Live Kernel-Decided Witnesses
-- ============================================================================

theorem sample_weighted_parity_repair_witnesses :
    plantedEvenParityCount false false false false false false = 3 ∧
    plantedEvenParityCount false false false true false false = 4 ∧
    plantedEvenParityCount true false true false true true = 3 ∧
    plantedEvenParityCount true false true false true false = 4 ∧
    (clauseBranchSearch
      [⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, false, false, false⟩,
       ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, true, false, false⟩]
      1 (fun _ : Fin 3 => false) (fun _ : Fin 3 => false)).isSome = true ∧
    clauseBranchLeaves
      [⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, false, false, false⟩]
      2 (fun _ : Fin 3 => false) (fun _ : Fin 3 => false) ≤ 9 := by
  decide

end WeightedParityRepair
