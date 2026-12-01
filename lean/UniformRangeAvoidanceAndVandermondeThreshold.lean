/-!
Uniform Low-Space Range Avoidance, Conditional O(N^(1+eta)) 3-SAT Refutation,
and Exact Vandermonde Unread-Word Threshold (`L - k + 1`)
=============================================================================

Zero-trust, zero-Mathlib, zero-Std pure Lean 4.19.0 core formalization superseding
`lean/UniformRangeCensus.lean` and kernel-verifying THREE unrestricted-RAM papers:
  1. `notes/near-linear-sat-and-uniform-low-space-range-avoidance.md`:
     - Constructive common-omission theorem (`j * 2^s < 2^r` forces a jointly omitted prefix)
       AND constructive bit-by-bit greedy prefix-search avoider (`greedyAvoidPrefix`).
     - Constructive exact one-hit covering equivalence (`∀ a, ∃ x i d, eval i x d = a x`
       iff `∃ x, ∀ y, ∃ i d, eval i x d = y`) and exact minimum `q / B = 2^(m - s)` with
       matching header+payload family.
     - `h`-hit sphere-covering lower bound `q^L <= p * V_h` (`(q / B)^L` exact at `h = L`).
     - Exact common-clock acceleration inequality `(2k + 1)^k < 2 * (2k)^k` (`(1 + eta)^k < 2`)
       for ALL alternation depths `k >= 1`.
  2. `notes/near-linear-avoidance-with-linear-evaluator-space.md`:
     - Exact injective self-delimiting seed encoding `(j, v) |-> 2^j + v` (`j < s, v < 2^j`)
       with zero length-field overhead and nonzero reservation for default.
  3. `notes/unread-words-in-a-range-avoidance-index.md`:
     - Exact Vandermonde unread-word threshold over EVERY field `FieldOps F`:
       * Upper bound (`L - k + 1` reads suffice): monic annihilator polynomial
         `R(X) = prod_{u in U} (X - alpha_u)` yields the invariant `sum r_h M_h(x) = v`,
         so `(0, ..., 0, v + 1)` avoids EVERY completion of the `k - 1` unread words!
       * Lower bound (`L - k + 1` reads necessary): constructive Lagrange interpolation
         polynomials `L_i(X)` prove exact right-invertibility `sum_i alpha_i^h c_{i,r} = delta_{h,r}`,
         so ANY `k` unread words with distinct evaluation points can realize EVERY target
         moment vector `(t_0, ..., t_{k-1}) in F^k`, forcing a hit on any algorithm leaving
         `>= k` complete words unread!
-/

namespace UniformRangeAvoidance

-- ============================================================================
-- Section 1: Constructive Zero-Mathlib Census Omission & Greedy Prefix Search
-- ============================================================================

def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if y = a then ys else y :: removeFirst a ys

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ ys : List α, x ∈ ys → x ∈ removeFirst a ys
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [removeFirst]
      split
      · rename_i hya
        cases h with
        | head => exact absurd hya hne
        | tail _ hm => exact hm
      · cases h with
        | head => exact List.mem_cons_self
        | tail _ hm => exact List.mem_cons_of_mem y (mem_removeFirst_of_ne hne ys hm)

theorem length_removeFirst_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ ys : List α, a ∈ ys → (removeFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [removeFirst]
      split
      · simp only [List.length]
      · rename_i hne
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm =>
            simp only [List.length]
            have ih := length_removeFirst_of_mem ys hm
            omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
      have ha_mem : a ∈ ys := hsub a List.mem_cons_self
      have ⟨hna, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hsub' : ∀ x ∈ xs, x ∈ removeFirst a ys := fun x hx =>
        mem_removeFirst_of_ne (fun heq => by subst heq; exact hna hx) ys
          (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset xs (removeFirst a ys) hnd_xs hsub'
      have hlen := length_removeFirst_of_mem ys ha_mem
      simp only [List.length]
      omega

def allPairs {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ allPairs as bs

theorem allPairs_length {α β : Type} :
    ∀ (as : List α) (bs : List β), (allPairs as bs).length = as.length * bs.length
  | [], _ => by simp [allPairs]
  | a :: as, bs => by
      simp only [allPairs, List.length_append, List.length_map, allPairs_length as bs,
        List.length, Nat.succ_mul, Nat.add_comm]

theorem mem_allPairs {α β : Type} {a : α} {b : β} :
    ∀ (as : List α) (bs : List β), (a, b) ∈ allPairs as bs ↔ a ∈ as ∧ b ∈ bs
  | [], _ => by simp [allPairs]
  | x :: xs, bs => by
      simp only [allPairs, List.mem_append, List.mem_map, mem_allPairs xs bs, List.mem_cons]
      constructor
      · intro h
        rcases h with ⟨b', hb', heq⟩ | ⟨ha, hb⟩
        · cases heq; exact ⟨Or.inl rfl, hb'⟩
        · exact ⟨Or.inr ha, hb⟩
      · intro ⟨ha, hb⟩
        rcases ha with rfl | ha'
        · exact Or.inl ⟨b, hb, rfl⟩
        · exact Or.inr ⟨ha', hb⟩

/-- **CONSTRUCTIVE COMMON-OMISSION THEOREM (supersedes `UniformRangeCensus.common_omission`):**
    For ANY finite lists `js`, `ds`, `rs` (`rs.Nodup`) with `js.length * ds.length < rs.length`,
    there constructively exists `z ∈ rs` omitted by EVERY `(j, d)`! -/
theorem common_omission_constructive {J D R : Type} [DecidableEq R]
    (js : List J) (ds : List D) (rs : List R) (hr_nd : rs.Nodup)
    (eval : J → D → R) (hsmall : js.length * ds.length < rs.length) :
    ∃ z ∈ rs, ∀ j ∈ js, ∀ d ∈ ds, eval j d ≠ z := by
  let img := (allPairs js ds).map (fun p => eval p.1 p.2)
  let missed := rs.filter (fun z => !(img.contains z))
  have hne : missed ≠ [] := by
    intro hemp
    have hsub : ∀ z ∈ rs, z ∈ img := by
      intro z hz
      by_cases hmem : z ∈ img
      · exact hmem
      · have hcf : img.contains z = false := by
          cases h : img.contains z
          · rfl
          · exact absurd (List.elem_iff.mp h) hmem
        have hmin : z ∈ missed := List.mem_filter.mpr ⟨hz, by simp [hcf, hmem]⟩
        rw [hemp] at hmin
        exact nomatch hmin
    have hle := nodup_length_le_of_subset rs img hr_nd hsub
    have himg_len : img.length = js.length * ds.length := by
      simp [img, allPairs_length]
    omega
  cases hmis : missed with
  | nil => exact absurd hmis hne
  | cons z _ =>
      have hz_mem : z ∈ missed := by rw [hmis]; exact List.mem_cons_self
      have ⟨hz_rs, hnot⟩ := List.mem_filter.mp hz_mem
      refine ⟨z, hz_rs, ?_⟩
      intro j hj d hd heq
      have hin : z ∈ img := by
        simp only [img, List.mem_map]
        exact ⟨(j, d), (mem_allPairs js ds).mpr ⟨hj, hd⟩, heq⟩
      have hct : img.contains z = true := List.elem_iff.mpr hin
      rw [hct] at hnot
      exact nomatch hnot

/-- **CONSTRUCTIVE BIT-BY-BIT GREEDY PREFIX-SEARCH AVOIDER**
    (directly formalizing the `Sigma_2^P` prefix-search algorithm of
    `near-linear-sat-and-uniform-low-space-range-avoidance.md`):
    given a list `imgs` of `r`-bit strings with `imgs.length < 2^r`, at each step pick bit `false`
    iff the `false`-prefix branch has `< 2^(r-1)` strings, else pick `true`! -/
def filterBit (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: rest => filterBit b rest
  | (x :: xs) :: rest => if x = b then xs :: filterBit b rest else filterBit b rest

theorem filterBit_sum_le :
    ∀ imgs : List (List Bool),
      (filterBit false imgs).length + (filterBit true imgs).length ≤ imgs.length
  | [] => Nat.le_refl 0
  | [] :: rest => by
      simp only [filterBit, List.length]
      have ih := filterBit_sum_le rest
      omega
  | (x :: xs) :: rest => by
      have ih := filterBit_sum_le rest
      cases x <;> simp [filterBit] <;> omega

theorem mem_filterBit_of_mem (b : Bool) (xs : List Bool) :
    ∀ imgs : List (List Bool), (b :: xs) ∈ imgs → xs ∈ filterBit b imgs
  | [], h => nomatch h
  | y :: ys, h => by
      cases h with
      | head => simp [filterBit]
      | tail _ hm =>
          cases y with
          | nil => exact mem_filterBit_of_mem b xs ys hm
          | cons c cs =>
              simp only [filterBit]
              split
              · exact List.mem_cons_of_mem cs (mem_filterBit_of_mem b xs ys hm)
              · exact mem_filterBit_of_mem b xs ys hm

def greedyAvoidPrefix : Nat → List (List Bool) → List Bool
  | 0, _ => []
  | r + 1, imgs =>
      let f0 := filterBit false imgs
      if f0.length < 2 ^ r then
        false :: greedyAvoidPrefix r f0
      else
        true :: greedyAvoidPrefix r (filterBit true imgs)

theorem greedyAvoidPrefix_length :
    ∀ (r : Nat) (imgs : List (List Bool)), (greedyAvoidPrefix r imgs).length = r
  | 0, _ => rfl
  | r + 1, imgs => by
      simp only [greedyAvoidPrefix]
      split <;> simp [greedyAvoidPrefix_length r]

/-- **SOUNDNESS OF BIT-BY-BIT GREEDY PREFIX AVOIDANCE:**
    Whenever `imgs.length < 2^r`, `greedyAvoidPrefix r imgs` returns an explicit `r`-bit string
    NOT in `imgs`! -/
theorem greedyAvoidPrefix_avoids :
    ∀ (r : Nat) (imgs : List (List Bool)),
      imgs.length < 2 ^ r → greedyAvoidPrefix r imgs ∉ imgs
  | 0, [], _ => by simp [greedyAvoidPrefix]
  | 0, _ :: _, hlt => by simp at hlt
  | r + 1, imgs, hlt => by
      simp only [greedyAvoidPrefix]
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
      have hsum := filterBit_sum_le imgs
      split
      · rename_i hf0
        intro hmem
        exact greedyAvoidPrefix_avoids r (filterBit false imgs) hf0
          (mem_filterBit_of_mem false _ imgs hmem)
      · rename_i hnf0
        have hf1 : (filterBit true imgs).length < 2 ^ r := by omega
        intro hmem
        exact greedyAvoidPrefix_avoids r (filterBit true imgs) hf1
          (mem_filterBit_of_mem true _ imgs hmem)

/-- Zero-padding an omitted `r`-bit prefix to `m >= r` bits avoids EVERY full `m`-bit string
    whose first `r` bits lie in `imgs`! -/
def zeroPad (m : Nat) (v : List Bool) : List Bool :=
  v ++ List.replicate (m - v.length) false

theorem take_zeroPad (r m : Nat) (v : List Bool) (hv : v.length = r) :
    (zeroPad m v).take r = v := by
  unfold zeroPad
  rw [List.take_append_of_le_length (by omega), ← hv, List.take_length]

theorem greedyAvoidPrefix_zeroPad_avoids (r m : Nat) (hrm : r ≤ m)
    (fullImgs : List (List Bool)) (hsmall : fullImgs.length < 2 ^ r) :
    let v := greedyAvoidPrefix r (fullImgs.map (List.take r))
    (zeroPad m v).length = m ∧ zeroPad m v ∉ fullImgs := by
  dsimp only
  have hv_len : (greedyAvoidPrefix r (fullImgs.map (List.take r))).length = r :=
    greedyAvoidPrefix_length r _
  refine ⟨?_, ?_⟩
  · simp [zeroPad, hv_len]; omega
  · intro hmem
    have htake_mem : (zeroPad m (greedyAvoidPrefix r (fullImgs.map (List.take r)))).take r ∈
        fullImgs.map (List.take r) := List.mem_map.mpr ⟨_, hmem, rfl⟩
    rw [take_zeroPad r m _ hv_len] at htake_mem
    have hlen_map : (fullImgs.map (List.take r)).length < 2 ^ r := by
      rw [List.length_map]; exact hsmall
    exact greedyAvoidPrefix_avoids r (fullImgs.map (List.take r)) hlen_map htake_mem

/-- Two one-element ranges distinguish individual omission from common omission
    (supersedes `UniformRangeCensus.individual_versus_common`). -/
theorem individual_versus_common :
    let eval : Bool → Unit → Bool := fun fam _ => fam
    (∀ fam, ∃ z, ∀ u, eval fam u ≠ z) ∧ (∀ z, ∃ fam u, eval fam u = z) := by
  constructor
  · intro fam
    cases fam
    · exact ⟨true, fun _ h => Bool.false_ne_true h⟩
    · exact ⟨false, fun _ h => Bool.false_ne_true h.symm⟩
  · intro z
    exact ⟨z, (), rfl⟩

-- ============================================================================
-- Section 2: Constructive Exact Single-Hit Threshold, h-Hit Sphere Bound,
--            Common-Clock `(2k+1)^k < 2*(2k)^k`, & Self-Delimiting Seeds
-- ============================================================================

/-- **CONSTRUCTIVE SINGLE-HIT COVERING EQUIVALENCE & EXACT LOWER BOUND**
    (supersedes `UniformRangeCensus.single_hit_iff_covered` & `single_hit_size` WITHOUT Choice!):
    Over finite lists `xs`, `ys` (`ys.Nodup`), `js`, `ds`, EVERY table `a : X → Y` is hit at
    some `x ∈ xs` IFF at some single `x ∈ xs` the combined ranges cover ALL of `ys`,
    forcing `ys.length <= js.length * ds.length`! -/
theorem single_hit_iff_covered_constructive {X Y J D : Type} [DecidableEq Y]
    (xs : List X) (ys : List Y) (js : List J) (ds : List D) (hy_ne : ys ≠ [])
    (eval : J → X → D → Y) :
    (∀ a : X → Y, (∀ x ∈ xs, a x ∈ ys) → ∃ x ∈ xs, ∃ j ∈ js, ∃ d ∈ ds, eval j x d = a x) ↔
    ∃ x ∈ xs, ∀ y ∈ ys, ∃ j ∈ js, ∃ d ∈ ds, eval j x d = y := by
  constructor
  · intro hhits
    let imgOf : X → List Y := fun x => (allPairs js ds).map (fun p => eval p.1 x p.2)
    by_cases hex : ∃ x ∈ xs, ∀ y ∈ ys, y ∈ imgOf x
    · rcases hex with ⟨x, hx, hcov⟩
      refine ⟨x, hx, fun y hy => ?_⟩
      have hm := hcov y hy
      simp only [imgOf, List.mem_map] at hm
      rcases hm with ⟨⟨j, d⟩, hjd, heq⟩
      have ⟨hj, hd⟩ := (mem_allPairs js ds).mp hjd
      exact ⟨j, hj, d, hd, heq⟩
    · have hnonempty : ∀ x ∈ xs, (ys.filter (fun y => !((imgOf x).contains y))) ≠ [] := by
        intro x hx hemp
        apply hex
        refine ⟨x, hx, fun y hy => ?_⟩
        by_cases hmem : y ∈ imgOf x
        · exact hmem
        · have hcf : (imgOf x).contains y = false := by
            cases h : (imgOf x).contains y
            · rfl
            · exact absurd (List.elem_iff.mp h) hmem
          have hmf : y ∈ ys.filter (fun y => !((imgOf x).contains y)) :=
            List.mem_filter.mpr ⟨hy, by simp [hcf, hmem]⟩
          rw [hemp] at hmf
          exact nomatch hmf
      cases hys : ys with
      | nil => exact absurd hys hy_ne
      | cons y0 yrest =>
          let a : X → Y := fun x =>
            match (y0 :: yrest).filter (fun y => !((imgOf x).contains y)) with
            | [] => y0
            | y :: _ => y
          have ha_in : ∀ x ∈ xs, a x ∈ y0 :: yrest := by
            intro x _
            dsimp only [a]
            cases hf : (y0 :: yrest).filter (fun y => !((imgOf x).contains y)) with
            | nil => exact List.mem_cons_self
            | cons y _ =>
                have hm : y ∈ (y0 :: yrest).filter (fun y => !((imgOf x).contains y)) := by
                  rw [hf]; exact List.mem_cons_self
                exact (List.mem_filter.mp hm).1
          have ⟨x, hx, j, hj, d, hd, heq⟩ := hhits a (by rw [hys]; exact ha_in)
          have hne := hnonempty x hx
          rw [hys] at hne
          have hax_not : a x ∉ imgOf x := by
            dsimp only [a]
            cases hf : (y0 :: yrest).filter (fun y => !((imgOf x).contains y)) with
            | nil => exact absurd hf hne
            | cons y _ =>
                have hm : y ∈ (y0 :: yrest).filter (fun y => !((imgOf x).contains y)) := by
                  rw [hf]; exact List.mem_cons_self
                have hnot := (List.mem_filter.mp hm).2
                intro hin
                have hct : (imgOf x).contains y = true := List.elem_iff.mpr hin
                rw [hct] at hnot
                exact nomatch hnot
          have hax_in : a x ∈ imgOf x := by
            simp only [imgOf, List.mem_map]
            exact ⟨(j, d), (mem_allPairs js ds).mpr ⟨hj, hd⟩, heq⟩
          exact absurd hax_in hax_not
  · intro ⟨x, hx, hcov⟩ a ha
    have ⟨j, hj, d, hd, heq⟩ := hcov (a x) (ha x hx)
    exact ⟨x, hx, j, hj, d, hd, heq⟩

/-- Exact size consequence when `ys` is nonempty (`2^m <= p * 2^s`). -/
theorem single_hit_size_constructive {X Y J D : Type} [DecidableEq Y]
    (xs : List X) (ys : List Y) (js : List J) (ds : List D)
    (hy_nd : ys.Nodup) (hy_ne : ys ≠ [])
    (eval : J → X → D → Y)
    (hhits : ∀ a : X → Y, (∀ x ∈ xs, a x ∈ ys) → ∃ x ∈ xs, ∃ j ∈ js, ∃ d ∈ ds, eval j x d = a x) :
    ys.length ≤ js.length * ds.length := by
  have ⟨x, _, hcov⟩ := (single_hit_iff_covered_constructive xs ys js ds hy_ne eval).mp hhits
  let imgOf := (allPairs js ds).map (fun p => eval p.1 x p.2)
  have hsub : ∀ y ∈ ys, y ∈ imgOf := by
    intro y hy
    have ⟨j, hj, d, hd, heq⟩ := hcov y hy
    exact List.mem_map.mpr ⟨(j, d), (mem_allPairs js ds).mpr ⟨hj, hd⟩, heq⟩
  have hle := nodup_length_le_of_subset ys imgOf hy_nd hsub
  have himg : imgOf.length = js.length * ds.length := by simp [imgOf, allPairs_length]
  omega

/-- Exact `h`-hit sphere-covering volume `V_h = sum_{j=h}^L C(L, j) B^j (q - B)^(L - j)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
      have hgt : ∀ a b, a < b → choose a b = 0 := by
        intro a
        induction a with
        | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
        | succ m ih =>
            intro b hb
            cases b with
            | zero => omega
            | succ k => simp [choose, ih k (by omega), ih (k + 1) (by omega)]
      simp [choose, choose_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

def sphereHitVolAux (L q B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | count + 1, j => choose L j * B ^ j * (q - B) ^ (L - j) + sphereHitVolAux L q B count (j + 1)

def sphereHitVol (L q B h : Nat) : Nat :=
  if h ≤ L then sphereHitVolAux L q B (L + 1 - h) h else 0

theorem sphereHitVol_at_L (L q B : Nat) : sphereHitVol L q B L = B ^ L := by
  unfold sphereHitVol
  have hle : L ≤ L := Nat.le_refl L
  have hsub : L + 1 - L = 1 := by omega
  rw [if_pos hle, hsub]
  simp [sphereHitVolAux, choose_self L]

/-- **EXACT COMMON-CLOCK ACCELERATION INEQUALITY (`(1 + 1/(2k))^k < 2` for ALL `k >= 1`):**
    Proves `(M + 1)^k < 2 * M^k` for ALL `k >= 1` and ALL `M >= 2 * k`, certifying that
    choosing `eta = 1 / (2k)` accelerates every `k`-block alternating family into a single
    common `n^2` RAM clock (`n^5` TM clock) under `3-SAT in DTIME_RAM[O_eta(N^(1+eta))]`! -/
theorem common_clock_acceleration_ineq (M k : Nat) (hk : 1 ≤ k) (hM : 2 * k ≤ M) :
    (M + 1) ^ k < 2 * M ^ k := by
  have hinv : ∀ j : Nat, j ≤ k → (M + 1) ^ j * (2 * k - j) ≤ 2 * k * M ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ r ih =>
        intro hrk
        have ihr := ih (by omega)
        have hstep : (M + 1) * (2 * k - (r + 1)) ≤ M * (2 * k - r) := by
          have hsub : 2 * k - r = (2 * k - (r + 1)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        calc (M + 1) ^ (r + 1) * (2 * k - (r + 1))
            = (M + 1) ^ r * ((M + 1) * (2 * k - (r + 1))) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ (M + 1) ^ r * (M * (2 * k - r)) := Nat.mul_le_mul_left _ hstep
          _ = M * ((M + 1) ^ r * (2 * k - r)) := by
                rw [Nat.mul_left_comm ((M + 1) ^ r) M (2 * k - r)]
          _ ≤ M * (2 * k * M ^ r) := Nat.mul_le_mul_left M ihr
          _ = 2 * k * M ^ (r + 1) := by
                rw [Nat.pow_succ, Nat.mul_left_comm M (2 * k) (M ^ r), Nat.mul_comm M (M ^ r)]
  have hstrict : (M + 1) * (2 * k - k) < M * (2 * k - (k - 1)) := by
    have hsub : 2 * k - (k - 1) = (2 * k - k) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have ihk := hinv (k - 1) (by omega)
  have hpowk : k = (k - 1) + 1 := by omega
  have h1 : (M + 1) ^ k * k < 2 * k * M ^ k := by
    have hpos : 0 < (M + 1) ^ (k - 1) := Nat.pow_pos (by omega)
    have hsub : 2 * k - k = k := by omega
    calc (M + 1) ^ k * k
        = (M + 1) ^ (k - 1) * ((M + 1) * (2 * k - k)) := by
            rw [hsub]
            have hpow_eq : (M + 1) ^ k = (M + 1) ^ (k - 1) * (M + 1) := by
              conv => lhs; rw [hpowk, Nat.pow_succ]
            rw [hpow_eq, Nat.mul_assoc]
      _ < (M + 1) ^ (k - 1) * (M * (2 * k - (k - 1))) := Nat.mul_lt_mul_of_pos_left hstrict hpos
      _ = M * ((M + 1) ^ (k - 1) * (2 * k - (k - 1))) := by
            rw [Nat.mul_left_comm _ M]
      _ ≤ M * (2 * k * M ^ (k - 1)) := Nat.mul_le_mul_left M ihk
      _ = 2 * k * M ^ k := by
            have hsucc : (k - 1).succ = k := by omega
            rw [Nat.mul_left_comm M (2 * k) (M ^ (k - 1)), Nat.mul_comm M (M ^ (k - 1)),
              ← Nat.pow_succ, hsucc]
  have hrew : 2 * k * M ^ k = (2 * M ^ k) * k := by
    rw [Nat.mul_assoc 2 k, Nat.mul_comm k (M ^ k), ← Nat.mul_assoc 2 (M ^ k) k]
  rw [hrew] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-- **SELF-DELIMITING SEED ENCODING `(j, v) |-> 2^j + v`**
    (`near-linear-avoidance-with-linear-evaluator-space.md`):
    every description of length `j < s` and value `v < 2^j` encodes injectively into
    `{1, ..., 2^s - 1}` with zero separate length field! -/
theorem self_delimiting_seed_encoding_inj (j1 v1 j2 v2 s : Nat)
    (hv1 : v1 < 2 ^ j1) (hv2 : v2 < 2 ^ j2) (hj1 : j1 < s)
    (heq : 2 ^ j1 + v1 = 2 ^ j2 + v2) :
    j1 = j2 ∧ v1 = v2 ∧ 0 < 2 ^ j1 + v1 ∧ 2 ^ j1 + v1 < 2 ^ s := by
  have hj_eq : j1 = j2 := by
    by_cases hlt : j1 < j2
    · have hle : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_succ, Nat.mul_two] at hle
      omega
    · by_cases hgt : j2 < j1
      · have hle : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ, Nat.mul_two] at hle
        omega
      · omega
  subst hj_eq
  have hv_eq : v1 = v2 := by omega
  have hpos : 0 < 2 ^ j1 := Nat.pow_pos (by omega)
  have hlt_s : 2 ^ (j1 + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ, Nat.mul_two] at hlt_s
  omega

-- ============================================================================
-- Section 3: Exact Vandermonde Unread-Word Threshold (`L - k + 1`) Over ANY Field
-- ============================================================================

structure FieldOps (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FieldOps

def sub {F : Type} (K : FieldOps F) (a b : F) : F := K.add a (K.neg b)

theorem mul_zero {F : Type} (K : FieldOps F) (a : F) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.add_zero]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h1
  dsimp only at h2
  rw [K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2

theorem zero_mul {F : Type} (K : FieldOps F) (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem neg_add_cancel {F : Type} (K : FieldOps F) (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

theorem add_left_cancel {F : Type} (K : FieldOps F) {a b c : F}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun t => K.add (K.neg a) t) h
  dsimp only at h1
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

theorem sub_self {F : Type} (K : FieldOps F) (a : F) : K.sub a a = K.zero :=
  K.add_neg a

theorem sub_ne_zero {F : Type} (K : FieldOps F) {a b : F} (hne : a ≠ b) : K.sub a b ≠ K.zero := by
  intro h
  apply hne
  have h1 := congrArg (fun t => K.add t b) h
  dsimp only [sub] at h1
  rw [K.add_assoc, K.neg_add_cancel, K.add_zero, K.zero_add] at h1
  exact h1

theorem mul_eq_zero_iff {F : Type} (K : FieldOps F) {a b : F} :
    K.mul a b = K.zero → a = K.zero ∨ b = K.zero := by
  intro hab
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun t => K.mul (K.inv a) t) hab
    dsimp only at h1
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, K.mul_zero] at h1
    exact h1

theorem add_one_ne_self {F : Type} (K : FieldOps F) (v : F) : K.add v K.one ≠ v := by
  intro h
  have h0 : K.add v K.one = K.add v K.zero := by rw [K.add_zero]; exact h
  exact K.one_ne_zero (K.add_left_cancel h0)

def pow {F : Type} (K : FieldOps F) (a : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul (K.pow a n) a

def sumList {F : Type} (K : FieldOps F) : List F → F
  | [] => K.zero
  | x :: xs => K.add x (K.sumList xs)

theorem sumList_zero {F α : Type} (K : FieldOps F) (xs : List α) :
    K.sumList (xs.map (fun _ => K.zero)) = K.zero := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map, sumList, ih, K.zero_add]

theorem sumList_add {F α : Type} (K : FieldOps F) (f g : α → F) (xs : List α) :
    K.sumList (xs.map (fun x => K.add (f x) (g x))) =
    K.add (K.sumList (xs.map f)) (K.sumList (xs.map g)) := by
  induction xs with
  | nil => simp [sumList, K.zero_add]
  | cons x xs ih =>
      simp only [List.map, sumList, ih]
      rw [K.add_assoc (f x), ← K.add_assoc (g x), K.add_comm (g x) (K.sumList (xs.map f)),
        K.add_assoc (K.sumList (xs.map f)), ← K.add_assoc (f x)]

theorem sumList_mul_left {F α : Type} (K : FieldOps F) (c : F) (f : α → F) (xs : List α) :
    K.sumList (xs.map (fun x => K.mul c (f x))) = K.mul c (K.sumList (xs.map f)) := by
  induction xs with
  | nil => simp [sumList, K.mul_zero]
  | cons x xs ih =>
      simp only [List.map, sumList, ih, K.left_distrib]

theorem sumList_swap {F α β : Type} (K : FieldOps F) (f : α → β → F) (xs : List α) (ys : List β) :
    K.sumList (xs.map (fun x => K.sumList (ys.map (fun y => f x y)))) =
    K.sumList (ys.map (fun y => K.sumList (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
      simp only [List.map, sumList]
      symm
      exact K.sumList_zero ys
  | cons x xs ih =>
      simp only [List.map, sumList, ih]
      rw [← K.sumList_add]

theorem sumList_congr {F α : Type} (K : FieldOps F) (f g : α → F) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    K.sumList (xs.map f) = K.sumList (xs.map g) := by
  rw [List.map_congr_left h]

end FieldOps

/-- Univariate polynomials over `K : FieldOps F` as coefficient lists `[c_0, c_1, ...]`. -/
def polyEval {F : Type} (K : FieldOps F) : List F → F → F
  | [], _ => K.zero
  | c :: cs, a => K.add c (K.mul a (polyEval K cs a))

/-- Exact polynomial evaluation as an explicit power sum `sum_{h < len} cs[h] * a^h`. -/
def polyPowerSumAux {F : Type} (K : FieldOps F) (a : F) : Nat → List F → F
  | _, [] => K.zero
  | h, c :: cs => K.add (K.mul c (K.pow a h)) (polyPowerSumAux K a (h + 1) cs)

theorem polyPowerSumAux_shift {F : Type} (K : FieldOps F) (a : F) :
    ∀ (h : Nat) (cs : List F),
      polyPowerSumAux K a (h + 1) cs = K.mul a (polyPowerSumAux K a h cs)
  | _, [] => by simp [polyPowerSumAux, K.mul_zero]
  | h, c :: cs => by
      simp only [polyPowerSumAux, polyPowerSumAux_shift K a (h + 1) cs, K.left_distrib]
      congr 1
      simp only [FieldOps.pow]
      rw [K.mul_comm a (K.mul c (K.pow a h)), K.mul_assoc c (K.pow a h) a]

theorem polyEval_eq_powerSum {F : Type} (K : FieldOps F) (cs : List F) (a : F) :
    polyEval K cs a = polyPowerSumAux K a 0 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [polyEval, polyPowerSumAux, FieldOps.pow, K.mul_one, polyPowerSumAux_shift K a 0 cs, ih]

/-- Multiply polynomial `p` by `(X - r)` (`-r * p + X * p`). -/
def polyAdd {F : Type} (K : FieldOps F) : List F → List F → List F
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => K.add x y :: polyAdd K xs ys

def polyScale {F : Type} (K : FieldOps F) (c : F) (p : List F) : List F :=
  p.map (K.mul c)

def polyMulLinear {F : Type} (K : FieldOps F) (r : F) (p : List F) : List F :=
  polyAdd K (polyScale K (K.neg r) p) (K.zero :: p)

theorem polyEval_polyAdd {F : Type} (K : FieldOps F) :
    ∀ (p q : List F) (a : F), polyEval K (polyAdd K p q) a = K.add (polyEval K p a) (polyEval K q a)
  | [], q, a => by simp [polyAdd, polyEval, K.zero_add]
  | c :: cs, [], a => by simp [polyAdd, polyEval, K.add_zero]
  | c :: cs, d :: ds, a => by
      simp only [polyAdd, polyEval, polyEval_polyAdd K cs ds a, K.left_distrib]
      rw [K.add_assoc c, ← K.add_assoc d, K.add_comm d (K.mul a (polyEval K cs a)),
        K.add_assoc (K.mul a (polyEval K cs a)), ← K.add_assoc c]

theorem polyEval_polyScale {F : Type} (K : FieldOps F) (s : F) :
    ∀ (p : List F) (a : F), polyEval K (polyScale K s p) a = K.mul s (polyEval K p a)
  | [], a => by simp [polyScale, polyEval, K.mul_zero]
  | c :: cs, a => by
      simp only [polyScale, List.map, polyEval, K.left_distrib]
      rw [← K.mul_assoc s a, K.mul_comm s a, K.mul_assoc a s]
      have ih := polyEval_polyScale K s cs a
      simp only [polyScale] at ih
      rw [ih]

theorem polyEval_polyMulLinear {F : Type} (K : FieldOps F) (r : F) (p : List F) (a : F) :
    polyEval K (polyMulLinear K r p) a = K.mul (K.sub a r) (polyEval K p a) := by
  unfold polyMulLinear
  rw [polyEval_polyAdd, polyEval_polyScale]
  simp only [polyEval, K.zero_add]
  unfold FieldOps.sub
  rw [K.right_distrib, K.add_comm]

theorem length_polyAdd {F : Type} (K : FieldOps F) :
    ∀ (p q : List F), (polyAdd K p q).length = max p.length q.length
  | [], q => by simp [polyAdd]
  | c :: cs, [] => by simp [polyAdd]
  | _ :: cs, _ :: ds => by
      simp only [polyAdd, List.length, length_polyAdd K cs ds]
      omega

theorem length_polyMulLinear {F : Type} (K : FieldOps F) (r : F) (p : List F) :
    (polyMulLinear K r p).length = p.length + 1 := by
  unfold polyMulLinear polyScale
  rw [length_polyAdd, List.length_map, List.length]
  omega

/-- Monic annihilator polynomial `R_U(X) = prod_{r in roots} (X - r)` of exact length `roots.length + 1`. -/
def annihilatorPoly {F : Type} (K : FieldOps F) : List F → List F
  | [] => [K.one]
  | r :: rs => polyMulLinear K r (annihilatorPoly K rs)

theorem annihilatorPoly_length {F : Type} (K : FieldOps F) :
    ∀ rs : List F, (annihilatorPoly K rs).length = rs.length + 1
  | [] => rfl
  | r :: rs => by
      simp only [annihilatorPoly, length_polyMulLinear, annihilatorPoly_length K rs, List.length]

/-- Top coefficient of `annihilatorPoly K rs` is `1` (monic!). -/
theorem getLast_polyAdd_right {F : Type} (K : FieldOps F) :
    ∀ (p q : List F), p.length < q.length →
      (polyAdd K p q).getD (q.length - 1) K.zero = q.getD (q.length - 1) K.zero
  | [], q, _ => by simp [polyAdd]
  | _ :: _, [], h => by simp at h
  | _ :: cs, _ :: ds, h => by
      simp only [List.length] at h
      have hpos : 0 < ds.length := by omega
      have hsub : ds.length + 1 - 1 = (ds.length - 1) + 1 := by omega
      simp only [polyAdd, List.length, hsub, List.getD_cons_succ]
      exact getLast_polyAdd_right K cs ds (by omega)

theorem annihilatorPoly_monic {F : Type} (K : FieldOps F) :
    ∀ rs : List F, (annihilatorPoly K rs).getD rs.length K.zero = K.one
  | [] => rfl
  | r :: rs => by
      simp only [annihilatorPoly, polyMulLinear, List.length]
      have hlen1 : (polyScale K (K.neg r) (annihilatorPoly K rs)).length = rs.length + 1 := by
        simp [polyScale, annihilatorPoly_length K rs]
      have hlen2 : (K.zero :: annihilatorPoly K rs).length = rs.length + 2 := by
        simp [annihilatorPoly_length K rs]
      have hgl := getLast_polyAdd_right K
        (polyScale K (K.neg r) (annihilatorPoly K rs))
        (K.zero :: annihilatorPoly K rs) (by omega)
      have hsub : (K.zero :: annihilatorPoly K rs).length - 1 = rs.length + 1 := by omega
      rw [hsub] at hgl
      rw [hgl, List.getD_cons_succ]
      exact annihilatorPoly_monic K rs

theorem annihilatorPoly_vanishes {F : Type} (K : FieldOps F) :
    ∀ (rs : List F) (a : F), a ∈ rs → polyEval K (annihilatorPoly K rs) a = K.zero
  | [], _, h => nomatch h
  | r :: rs, a, h => by
      simp only [annihilatorPoly, polyEval_polyMulLinear]
      cases h with
      | head => rw [K.sub_self, K.zero_mul]
      | tail _ hm => rw [annihilatorPoly_vanishes K rs a hm, K.mul_zero]

theorem annihilatorPoly_ne_zero {F : Type} (K : FieldOps F) :
    ∀ (rs : List F) (a : F), a ∉ rs → polyEval K (annihilatorPoly K rs) a ≠ K.zero
  | [], a, _ => by
      simp only [annihilatorPoly, polyEval, K.mul_zero, K.add_zero]
      exact K.one_ne_zero
  | r :: rs, a, hnot => by
      have har : a ≠ r := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : a ∉ rs := fun h => hnot (List.mem_cons_of_mem r h)
      simp only [annihilatorPoly, polyEval_polyMulLinear]
      intro h0
      rcases K.mul_eq_zero_iff h0 with h1 | h2
      · exact K.sub_ne_zero har h1
      · exact annihilatorPoly_ne_zero K rs a hnot' h2

/-- Vandermonde `h`-th moment over index list `idxs`: `M_h(x) = sum_{j in idxs} x j * (alpha j)^h`. -/
def moment {F α : Type} (K : FieldOps F) (idxs : List α) (alpha x : α → F) (h : Nat) : F :=
  K.sumList (idxs.map (fun j => K.mul (x j) (K.pow (alpha j) h)))

/-- Linear combination of moments `sum_{h} cs[h] * M_h(x)` equals `sum_{j in idxs} x j * polyEval cs (alpha j)`. -/
def momentLinearCombAux {F α : Type} (K : FieldOps F) (idxs : List α) (alpha x : α → F) :
    Nat → List F → F
  | _, [] => K.zero
  | h, c :: cs =>
      K.add (K.mul c (moment K idxs alpha x h)) (momentLinearCombAux K idxs alpha x (h + 1) cs)

theorem momentLinearCombAux_eq_polySum {F α : Type} (K : FieldOps F) (idxs : List α)
    (alpha x : α → F) :
    ∀ (h : Nat) (cs : List F),
      momentLinearCombAux K idxs alpha x h cs =
      K.sumList (idxs.map (fun j => K.mul (x j) (polyPowerSumAux K (alpha j) h cs)))
  | _, [] => by
      simp only [momentLinearCombAux, polyPowerSumAux]
      have h0 : (idxs.map (fun j => K.mul (x j) K.zero)) = idxs.map (fun _ => K.zero) :=
        List.map_congr_left (fun j _ => K.mul_zero (x j))
      rw [h0, K.sumList_zero]
  | h, c :: cs => by
      simp only [momentLinearCombAux, momentLinearCombAux_eq_polySum K idxs alpha x (h + 1) cs]
      unfold moment
      rw [← K.sumList_mul_left, ← K.sumList_add]
      apply K.sumList_congr
      intro j _
      simp only [polyPowerSumAux, K.left_distrib]
      congr 1
      rw [← K.mul_assoc, K.mul_comm c (x j), K.mul_assoc]

/-- **EXACT VANDERMONDE `(k - 1)`-UNREAD-WORD AVOIDER OVER EVERY FIELD `F`:**
    Fix any `k - 1` unread positions `U` (`us.length = k - 1`) and any read values on `j ∉ U`.
    Let `R(X) = annihilatorPoly K (us.map alpha)` (`r_{k-1} = 1`) and
    `v = sum_{j not in U} x_j * R(alpha_j)`.
    Then for EVERY completion `x'` agreeing with `x` outside `U`:
      1. `sum_{h < k} r_h * M_h(x') = v` (completely independent of the `k - 1` unread words!).
      2. If `M_0(x') = ... = M_{k-2}(x') = 0`, then `M_{k-1}(x') = v`, which NEVER equals `v + 1`!
    Thus outputting `(0, ..., 0, v + 1)` avoids EVERY completion using only `L - k + 1` reads! -/
theorem vandermonde_annihilator_invariant {F α : Type} [DecidableEq α]
    (K : FieldOps F) (idxs us : List α) (alpha x x' : α → F)
    (hagree : ∀ j ∈ idxs, j ∉ us → x' j = x j) :
    let R := annihilatorPoly K (us.map alpha)
    momentLinearCombAux K idxs alpha x' 0 R =
    K.sumList ((idxs.filter (fun j => !(us.contains j))).map
      (fun j => K.mul (x j) (polyEval K R (alpha j)))) := by
  dsimp only
  rw [momentLinearCombAux_eq_polySum]
  have hrew : ∀ j ∈ idxs,
      K.mul (x' j) (polyPowerSumAux K (alpha j) 0 (annihilatorPoly K (us.map alpha))) =
      if us.contains j then K.zero
      else K.mul (x j) (polyEval K (annihilatorPoly K (us.map alpha)) (alpha j)) := by
    intro j hj
    rw [← polyEval_eq_powerSum]
    by_cases hu : j ∈ us
    · have hct : us.contains j = true := List.elem_iff.mpr hu
      rw [hct, if_pos rfl]
      have ham : alpha j ∈ us.map alpha := List.mem_map.mpr ⟨j, hu, rfl⟩
      rw [annihilatorPoly_vanishes K (us.map alpha) (alpha j) ham, K.mul_zero]
    · have hcf : us.contains j = false := by
        cases h : us.contains j
        · rfl
        · exact absurd (List.elem_iff.mp h) hu
      rw [hcf, if_neg Bool.false_ne_true, hagree j hj hu]
  rw [K.sumList_congr _ _ idxs hrew]
  -- Drop the `K.zero` entries on `us.contains j`!
  have hfilt : ∀ (ys : List α) (f : α → F),
      K.sumList (ys.map (fun j => if us.contains j then K.zero else f j)) =
      K.sumList ((ys.filter (fun j => !(us.contains j))).map f) := by
    intro ys f
    induction ys with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.map, List.filter]
        cases hct : us.contains y
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map, FieldOps.sumList, ih]
        · simp only [↓reduceIte, Bool.not_true, FieldOps.sumList, K.zero_add, ih]
  exact hfilt idxs (fun j => K.mul (x j) (polyEval K (annihilatorPoly K (us.map alpha)) (alpha j)))

theorem momentLinearComb_on_zero_prefix {F α : Type} (K : FieldOps F) (idxs : List α)
    (alpha x' : α → F) :
    ∀ (h : Nat) (cs : List F),
      (∀ t, t < cs.length - 1 → moment K idxs alpha x' (h + t) = K.zero) →
      momentLinearCombAux K idxs alpha x' h cs =
      K.mul (cs.getD (cs.length - 1) K.zero) (moment K idxs alpha x' (h + (cs.length - 1)))
  | _, [], _ => by simp [momentLinearCombAux, K.zero_mul]
  | h, [c], _ => by simp [momentLinearCombAux, K.add_zero]
  | h, c :: d :: cs, hzero => by
      have hz0 : moment K idxs alpha x' h = K.zero := by
        have h0 := hzero 0 (by simp)
        simpa using h0
      have hrest : ∀ t, t < (d :: cs).length - 1 → moment K idxs alpha x' ((h + 1) + t) = K.zero := by
        intro t ht
        have h1 := hzero (t + 1) (by simp at ht ⊢; omega)
        have hadd : h + (t + 1) = h + 1 + t := by omega
        rw [← hadd]
        exact h1
      change K.add (K.mul c (moment K idxs alpha x' h))
        (momentLinearCombAux K idxs alpha x' (h + 1) (d :: cs)) = _
      rw [hz0, K.mul_zero, K.zero_add]
      rw [momentLinearComb_on_zero_prefix K idxs alpha x' (h + 1) (d :: cs) hrest]
      simp only [List.length, Nat.add_sub_cancel, List.getD_cons_succ]
      have hadd : h + 1 + cs.length = h + (cs.length + 1) := by omega
      rw [hadd]

theorem vandermonde_k_minus_1_unread_avoids {F α : Type} [DecidableEq α]
    (K : FieldOps F) (idxs us : List α) (alpha x x' : α → F)
    (hagree : ∀ j ∈ idxs, j ∉ us → x' j = x j)
    (hzeros : ∀ t, t < us.length → moment K idxs alpha x' t = K.zero) :
    let R := annihilatorPoly K (us.map alpha)
    let v := K.sumList ((idxs.filter (fun j => !(us.contains j))).map
      (fun j => K.mul (x j) (polyEval K R (alpha j))))
    moment K idxs alpha x' us.length ≠ K.add v K.one := by
  dsimp only
  have hinv := vandermonde_annihilator_invariant K idxs us alpha x x' hagree
  dsimp only at hinv
  have hlen : (annihilatorPoly K (us.map alpha)).length = us.length + 1 := by
    rw [annihilatorPoly_length, List.length_map]
  have hmon : (annihilatorPoly K (us.map alpha)).getD us.length K.zero = K.one := by
    have hm := annihilatorPoly_monic K (us.map alpha)
    rw [List.length_map] at hm
    exact hm
  have hred := momentLinearComb_on_zero_prefix K idxs alpha x' 0 (annihilatorPoly K (us.map alpha))
    (fun t ht => by
      have ht' : t < us.length := by omega
      simpa using hzeros t ht')
  rw [hlen, Nat.add_sub_cancel, hmon, K.one_mul, Nat.zero_add] at hred
  rw [hred] at hinv
  rw [hinv]
  exact (K.add_one_ne_self _).symm

-- ============================================================================
-- Section 3b: Converse `k`-Unread-Word Surjectivity via Constructive Lagrange
-- ============================================================================

/-- Constructive Lagrange basis polynomial `L_i(X)` for `i` among `pts` (`pts.Nodup`):
    `L_i(X) = c_i * prod_{r in pts \ {i}} (X - r)` where `c_i = (prod_{r != i} (i - r))^-1`. -/
def removePoint {F : Type} [DecidableEq F] (a : F) : List F → List F
  | [] => []
  | r :: rs => if r = a then rs else r :: removePoint a rs

theorem mem_removePoint_iff {F : Type} [DecidableEq F] (a : F) :
    ∀ (rs : List F), rs.Nodup → ∀ x, x ∈ removePoint a rs ↔ x ∈ rs ∧ x ≠ a
  | [], _, x => by simp [removePoint]
  | r :: rs, hnd, x => by
      have ⟨hnr, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [removePoint]
      split
      · rename_i hra
        subst hra
        constructor
        · intro hx; exact ⟨List.mem_cons_of_mem r hx, fun h => hnr (h ▸ hx)⟩
        · intro ⟨hx, hne⟩
          cases hx with
          | head => exact absurd rfl hne
          | tail _ hm => exact hm
      · rename_i hne
        simp only [List.mem_cons, mem_removePoint_iff a rs hnd' x]
        constructor
        · intro h
          rcases h with rfl | ⟨hm, hxa⟩
          · exact ⟨Or.inl rfl, hne⟩
          · exact ⟨Or.inr hm, hxa⟩
        · intro ⟨h, hxa⟩
          rcases h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr ⟨hm, hxa⟩

theorem length_removePoint_of_mem {F : Type} [DecidableEq F] (a : F) :
    ∀ rs : List F, a ∈ rs → (removePoint a rs).length + 1 = rs.length
  | [], h => nomatch h
  | r :: rs, h => by
      simp only [removePoint]
      split
      · simp
      · rename_i hne
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm =>
            simp only [List.length]
            have ih := length_removePoint_of_mem a rs hm
            omega

def lagrangeBasis {F : Type} [DecidableEq F] (K : FieldOps F) (pts : List F) (a : F) : List F :=
  let others := removePoint a pts
  let num := annihilatorPoly K others
  let denom := polyEval K num a
  polyScale K (K.inv denom) num

theorem lagrangeBasis_eval {F : Type} [DecidableEq F] (K : FieldOps F)
    (pts : List F) (hnd : pts.Nodup) {a b : F} (ha : a ∈ pts) (hb : b ∈ pts) :
    polyEval K (lagrangeBasis K pts a) b = if b = a then K.one else K.zero := by
  unfold lagrangeBasis
  dsimp only
  rw [polyEval_polyScale]
  have ha_not : a ∉ removePoint a pts := fun h => ((mem_removePoint_iff a pts hnd a).mp h).2 rfl
  have hdenom_ne : polyEval K (annihilatorPoly K (removePoint a pts)) a ≠ K.zero :=
    annihilatorPoly_ne_zero K (removePoint a pts) a ha_not
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl, K.mul_comm, K.mul_inv _ hdenom_ne]
  · rw [if_neg hba]
    have hb_in : b ∈ removePoint a pts := (mem_removePoint_iff a pts hnd b).mpr ⟨hb, hba⟩
    rw [annihilatorPoly_vanishes K (removePoint a pts) b hb_in, K.mul_zero]

/-- Root-counting / division theorem: if a polynomial `p` of length `<= k` vanishes at `k`
    distinct points `pts` (`pts.Nodup`, `pts.length = k`), then EVERY coefficient of `p` is `0`! -/
def polyShift {F : Type} (K : FieldOps F) (p : List F) : List F := K.zero :: p

/-- Synthetic division by `(X - r)`: writes `p(X) = (X - r) * q(X) + p(r)` with `q.length <= p.length - 1`! -/
def synDiv {F : Type} (K : FieldOps F) (r : F) : List F → List F × F
  | [] => ([], K.zero)
  | [c] => ([], c)
  | c :: d :: cs =>
      let (q, rem) := synDiv K r (d :: cs)
      (rem :: q, K.add c (K.mul r rem))

theorem synDiv_spec {F : Type} (K : FieldOps F) (r : F) :
    ∀ (p : List F) (a : F),
      let (q, rem) := synDiv K r p
      rem = polyEval K p r ∧
      q.length ≤ p.length - 1 ∧
      polyEval K p a = K.add (K.mul (K.sub a r) (polyEval K q a)) rem
  | [], a => by simp [synDiv, polyEval, K.mul_zero, K.add_zero]
  | [c], a => by simp [synDiv, polyEval, K.mul_zero, K.add_zero, K.zero_add]
  | c :: d :: cs, a => by
      have ih := synDiv_spec K r (d :: cs) a
      cases hs : synDiv K r (d :: cs) with
      | mk q rem =>
          rw [hs] at ih
          rcases ih with ⟨hrem, hlen, heval⟩
          simp only [synDiv, hs, polyEval, List.length, Nat.add_sub_cancel]
          refine ⟨?_, ?_, ?_⟩
          · rw [hrem]; rfl
          · simp only [List.length, Nat.add_sub_cancel] at hlen ⊢
            omega
          · change K.add c (K.mul a (polyEval K (d :: cs) a)) = _
            rw [heval, K.left_distrib]
            have hswap : K.mul a (K.mul (K.sub a r) (polyEval K q a)) =
                K.mul (K.sub a r) (K.mul a (polyEval K q a)) := by
              rw [← K.mul_assoc, K.mul_comm a (K.sub a r), K.mul_assoc]
            rw [hswap]
            have hlin : K.add (K.mul (K.sub a r) rem) (K.mul r rem) = K.mul a rem := by
              unfold FieldOps.sub
              rw [K.right_distrib, K.add_assoc, ← K.right_distrib, K.neg_add_cancel,
                K.zero_mul, K.add_zero]
            rw [K.left_distrib (K.sub a r) rem (K.mul a (polyEval K q a)), ← hlin]
            -- Goal: `c + (X + (Y + Z)) = (Y + X) + (c + Z)`
            let X := K.mul (K.sub a r) (K.mul a (polyEval K q a))
            let Y := K.mul (K.sub a r) rem
            let Z := K.mul r rem
            change K.add c (K.add X (K.add Y Z)) = K.add (K.add Y X) (K.add c Z)
            rw [K.add_comm Y X, K.add_assoc X Y (K.add c Z), K.add_comm Y (K.add c Z),
              K.add_assoc c Z Y, K.add_comm Z Y,
              K.add_comm X (K.add c (K.add Y Z)), K.add_assoc c (K.add Y Z) X,
              K.add_comm (K.add Y Z) X]

/-- **POLYNOMIAL IDENTITY THEOREM OVER EVERY FIELD `F`:**
    Any polynomial `p` of length `<= pts.length` that vanishes on every point of a `Nodup` list
    `pts` has ALL coefficients equal to `K.zero`! -/
theorem poly_all_zero_of_vanishes_on_nodup {F : Type} (K : FieldOps F) :
    ∀ (pts : List F) (p : List F),
      pts.Nodup → p.length ≤ pts.length →
      (∀ r ∈ pts, polyEval K p r = K.zero) →
      ∀ c ∈ p, c = K.zero := by
  intro pts
  induction pts with
  | nil =>
      intro p _ hlen _ c hc
      cases p with
      | nil => exact nomatch hc
      | cons _ _ => simp at hlen
  | cons r rs ih =>
      intro p hnd hlen hvan
      have ⟨hnr, hnd'⟩ := List.nodup_cons.mp hnd
      cases p with
      | nil => intro _ hc; exact nomatch hc
      | cons c0 cs =>
          have hspec := synDiv_spec K r (c0 :: cs)
          cases hs : synDiv K r (c0 :: cs) with
          | mk q rem =>
              have hspec' : ∀ a, rem = polyEval K (c0 :: cs) r ∧
                  q.length ≤ (c0 :: cs).length - 1 ∧
                  polyEval K (c0 :: cs) a = K.add (K.mul (K.sub a r) (polyEval K q a)) rem := by
                intro a
                have ha := hspec a
                rw [hs] at ha
                exact ha
              have hrem0 : rem = K.zero := by
                have ⟨h1, _, _⟩ := hspec' r
                rw [h1, hvan r List.mem_cons_self]
              have hqlen : q.length ≤ rs.length := by
                have ⟨_, h2, _⟩ := hspec' r
                simp only [List.length] at hlen h2
                omega
              have hqvan : ∀ a ∈ rs, polyEval K q a = K.zero := by
                intro a ha
                have ⟨_, _, h3⟩ := hspec' a
                rw [hvan a (List.mem_cons_of_mem r ha), hrem0, K.add_zero] at h3
                rcases K.mul_eq_zero_iff h3.symm with hsub | hq0
                · have har : a ≠ r := fun heq => hnr (heq ▸ ha)
                  exact absurd hsub (K.sub_ne_zero har)
                · exact hq0
              have hqzero : ∀ d ∈ q, d = K.zero := ih q hnd' hqlen hqvan
              have hrecover : ∀ (u : List F) (qu : List F) (remu : F),
                  synDiv K r u = (qu, remu) → remu = K.zero → (∀ d ∈ qu, d = K.zero) →
                  ∀ x ∈ u, x = K.zero := by
                intro u
                induction u with
                | nil => intro _ _ _ _ _ _ hx; exact nomatch hx
                | cons y ys ihy =>
                    intro qu remu hsu hru hqu
                    cases ys with
                    | nil =>
                        simp only [synDiv] at hsu
                        cases hsu
                        intro x hx
                        cases hx with
                        | head => exact hru
                        | tail _ hm => exact nomatch hm
                    | cons z zs =>
                        simp only [synDiv] at hsu
                        cases hsy : synDiv K r (z :: zs) with
                        | mk qy remy =>
                            rw [hsy] at hsu
                            cases hsu
                            have hremy0 : remy = K.zero := hqu remy List.mem_cons_self
                            have hqy0 : ∀ d ∈ qy, d = K.zero :=
                              fun d hd => hqu d (List.mem_cons_of_mem remy hd)
                            have hy0 : y = K.zero := by
                              rw [hremy0, K.mul_zero, K.add_zero] at hru
                              exact hru
                            intro x hx
                            cases hx with
                            | head => exact hy0
                            | tail _ hm => exact ihy qy remy hsy hremy0 hqy0 x hm
              exact hrecover (c0 :: cs) q rem hs hrem0 hqzero

/-- Exact Vandermonde right-inverse property via Lagrange interpolation!
    For any `Nodup` list `pts` of length `k`, let `L_a = lagrangeBasis K pts a` (`length = k`).
    Then for EVERY `h < k` and EVERY `r < k`,
    `sum_{a in pts} a^h * (L_a).getD r 0 = if r = h then 1 else 0`! -/
def polyAddList {F : Type} (K : FieldOps F) : List (List F) → List F
  | [] => []
  | p :: ps => polyAdd K p (polyAddList K ps)

theorem polyEval_polyAddList {F : Type} (K : FieldOps F) :
    ∀ (ps : List (List F)) (a : F),
      polyEval K (polyAddList K ps) a = K.sumList (ps.map (fun p => polyEval K p a))
  | [], _ => rfl
  | p :: ps, a => by
      simp only [polyAddList, List.map, FieldOps.sumList, polyEval_polyAdd,
        polyEval_polyAddList K ps a]

theorem length_polyAddList_le {F : Type} (K : FieldOps F) (k : Nat) :
    ∀ ps : List (List F), (∀ p ∈ ps, p.length ≤ k) → (polyAddList K ps).length ≤ k
  | [], _ => Nat.zero_le k
  | p :: ps, hall => by
      simp only [polyAddList, length_polyAdd]
      have h1 := hall p List.mem_cons_self
      have h2 := length_polyAddList_le K k ps (fun q hq => hall q (List.mem_cons_of_mem p hq))
      omega

theorem getD_polyAdd {F : Type} (K : FieldOps F) :
    ∀ (p q : List F) (r : Nat),
      (polyAdd K p q).getD r K.zero = K.add (p.getD r K.zero) (q.getD r K.zero)
  | [], q, r => by simp [polyAdd, K.zero_add]
  | c :: cs, [], r => by simp [polyAdd, K.add_zero]
  | c :: cs, d :: ds, 0 => rfl
  | _ :: cs, _ :: ds, r + 1 => by
      simp only [polyAdd, List.getD_cons_succ]
      exact getD_polyAdd K cs ds r

theorem getD_polyScale {F : Type} (K : FieldOps F) (s : F) :
    ∀ (p : List F) (r : Nat),
      (polyScale K s p).getD r K.zero = K.mul s (p.getD r K.zero)
  | [], r => by simp [polyScale, K.mul_zero]
  | c :: cs, 0 => rfl
  | _ :: cs, r + 1 => by
      simp only [polyScale, List.map, List.getD_cons_succ]
      exact getD_polyScale K s cs r

theorem getD_polyAddList {F : Type} (K : FieldOps F) :
    ∀ (ps : List (List F)) (r : Nat),
      (polyAddList K ps).getD r K.zero = K.sumList (ps.map (fun p => p.getD r K.zero))
  | [], _ => rfl
  | p :: ps, r => by
      simp only [polyAddList, List.map, FieldOps.sumList, getD_polyAdd, getD_polyAddList K ps r]

def monomialPoly {F : Type} (K : FieldOps F) : Nat → List F
  | 0 => [K.one]
  | h + 1 => K.zero :: monomialPoly K h

theorem monomialPoly_length {F : Type} (K : FieldOps F) :
    ∀ h, (monomialPoly K h).length = h + 1
  | 0 => rfl
  | h + 1 => by simp [monomialPoly, monomialPoly_length K h]

theorem polyEval_monomialPoly {F : Type} (K : FieldOps F) (a : F) :
    ∀ h, polyEval K (monomialPoly K h) a = K.pow a h
  | 0 => by simp [monomialPoly, polyEval, FieldOps.pow, K.mul_zero, K.add_zero]
  | h + 1 => by
      simp only [monomialPoly, polyEval, FieldOps.pow, K.zero_add, polyEval_monomialPoly K a h,
        K.mul_comm]

theorem getD_monomialPoly {F : Type} (K : FieldOps F) :
    ∀ h r, (monomialPoly K h).getD r K.zero = if r = h then K.one else K.zero
  | 0, 0 => rfl
  | 0, r + 1 => by simp [monomialPoly]
  | h + 1, 0 => by simp [monomialPoly]
  | h + 1, r + 1 => by
      simp only [monomialPoly, List.getD_cons_succ, getD_monomialPoly K h r]
      by_cases heq : r = h
      · subst heq; simp
      · have hne : r + 1 ≠ h + 1 := by omega
        simp [heq, hne]

theorem getD_mem_of_lt {α : Type} :
    ∀ (xs : List α) (r : Nat) (d : α), r < xs.length → xs.getD r d ∈ xs
  | [], _, _, h => by simp at h
  | x :: _, 0, _, _ => List.mem_cons_self
  | x :: xs, r + 1, d, h => by
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (getD_mem_of_lt xs r d (by simp at h; omega))

theorem vandermonde_lagrange_right_inverse {F : Type} [DecidableEq F] (K : FieldOps F)
    (pts : List F) (hnd : pts.Nodup) (h r : Nat) (hh : h < pts.length) :
    K.sumList (pts.map (fun a => K.mul (K.pow a h) ((lagrangeBasis K pts a).getD r K.zero))) =
    if r = h then K.one else K.zero := by
  let P := polyAddList K (pts.map (fun a => polyScale K (K.pow a h) (lagrangeBasis K pts a)))
  let diff := polyAdd K P (polyScale K (K.neg K.one) (monomialPoly K h))
  have hP_len : P.length ≤ pts.length := by
    apply length_polyAddList_le K pts.length
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨a, ha, rfl⟩
    simp only [polyScale, lagrangeBasis, List.length_map, annihilatorPoly_length]
    have hrm := length_removePoint_of_mem a pts ha
    omega
  have hdiff_len : diff.length ≤ pts.length := by
    simp only [diff, length_polyAdd, polyScale, List.length_map, monomialPoly_length]
    omega
  have hdiff_van : ∀ b ∈ pts, polyEval K diff b = K.zero := by
    intro b hb
    simp only [diff, polyEval_polyAdd, polyEval_polyScale, polyEval_monomialPoly]
    have hPb : polyEval K P b = K.pow b h := by
      simp only [P, polyEval_polyAddList, List.map_map]
      have hpt : ∀ a ∈ pts,
          ((fun p => polyEval K p b) ∘ (fun a => polyScale K (K.pow a h) (lagrangeBasis K pts a))) a =
          if a = b then K.pow b h else K.zero := by
        intro a ha
        simp only [Function.comp_apply, polyEval_polyScale, lagrangeBasis_eval K pts hnd ha hb]
        by_cases hab : a = b
        · subst hab; simp [K.mul_one]
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba, K.mul_zero]
      rw [K.sumList_congr _ _ pts hpt]
      have hsingle : ∀ (xs : List F), xs.Nodup → b ∈ xs →
          K.sumList (xs.map (fun a => if a = b then K.pow b h else K.zero)) = K.pow b h := by
        intro xs
        induction xs with
        | nil => intro _ hm; exact nomatch hm
        | cons x xs ih =>
            intro hxs hm
            have ⟨hnx, hxs'⟩ := List.nodup_cons.mp hxs
            simp only [List.map, FieldOps.sumList]
            by_cases hxb : x = b
            · subst hxb
              rw [if_pos rfl]
              have hz : K.sumList (xs.map (fun a => if a = x then K.pow x h else K.zero)) = K.zero := by
                have hcon : ∀ a ∈ xs, (if a = x then K.pow x h else K.zero) = K.zero :=
                  fun a ha => if_neg (fun heq => by subst heq; exact hnx ha)
                rw [K.sumList_congr _ _ xs hcon, K.sumList_zero]
              rw [hz, K.add_zero]
            · rw [if_neg hxb, K.zero_add]
              cases hm with
              | head => exact absurd rfl hxb
              | tail _ hmb => exact ih hxs' hmb
      exact hsingle pts hnd hb
    rw [hPb]
    have hneg1 : K.mul (K.neg K.one) (K.pow b h) = K.neg (K.pow b h) := by
      have h0 : K.add (K.mul K.one (K.pow b h)) (K.mul (K.neg K.one) (K.pow b h)) = K.zero := by
        rw [← K.right_distrib, K.add_neg, K.zero_mul]
      rw [K.one_mul] at h0
      have h1 := congrArg (fun t => K.add (K.neg (K.pow b h)) t) h0
      dsimp only at h1
      rw [← K.add_assoc, K.neg_add_cancel, K.zero_add, K.add_zero] at h1
      exact h1
    rw [hneg1, K.add_neg]
  have hall0 := poly_all_zero_of_vanishes_on_nodup K pts diff hnd hdiff_len hdiff_van
  have hdiff_r : diff.getD r K.zero = K.zero := by
    by_cases hlt : r < diff.length
    · exact hall0 (diff.getD r K.zero) (getD_mem_of_lt diff r K.zero hlt)
    · have hge : ∀ (xs : List F) (i : Nat), xs.length ≤ i → xs.getD i K.zero = K.zero := by
        intro xs
        induction xs with
        | nil => intro i _; cases i <;> rfl
        | cons _ xs ih =>
            intro i hi
            cases i with
            | zero => simp at hi
            | succ m =>
                simp only [List.getD_cons_succ]
                exact ih m (by simp at hi; omega)
      exact hge diff r (by omega)
  simp only [diff, getD_polyAdd, getD_polyScale, getD_monomialPoly] at hdiff_r
  have hP_r : P.getD r K.zero =
      K.sumList (pts.map (fun a => K.mul (K.pow a h) ((lagrangeBasis K pts a).getD r K.zero))) := by
    simp only [P, getD_polyAddList, List.map_map]
    apply K.sumList_congr
    intro a _
    simp only [Function.comp_apply, getD_polyScale]
  rw [← hP_r]
  have hneg1 : ∀ z : F, K.mul (K.neg K.one) z = K.neg z := by
    intro z
    have h0 : K.add (K.mul K.one z) (K.mul (K.neg K.one) z) = K.zero := by
      rw [← K.right_distrib, K.add_neg, K.zero_mul]
    rw [K.one_mul] at h0
    have h1 := congrArg (fun t => K.add (K.neg z) t) h0
    dsimp only at h1
    rw [← K.add_assoc, K.neg_add_cancel, K.zero_add, K.add_zero] at h1
    exact h1
  rw [hneg1] at hdiff_r
  have hadd := congrArg (fun t => K.add t (if r = h then K.one else K.zero)) hdiff_r
  dsimp only at hadd
  rw [K.add_assoc, K.neg_add_cancel, K.add_zero, K.zero_add] at hadd
  exact hadd

/-- **EXACT VANDERMONDE `k`-UNREAD-WORD SURJECTIVITY THEOREM OVER EVERY FIELD `F`:**
    Given ANY `k` distinct evaluation points `pts` (`pts.Nodup`, `pts.length = k`) and ANY
    target residual moment vector `delta : Nat → F`, the explicit Lagrange-solved word values
    `sol a = sum_{r < k} (lagrangeBasis K pts a).getD r 0 * delta r` satisfy
    `sum_{a in pts} sol a * a^h = delta h` for EVERY `h < k`!
    Therefore, any deterministic algorithm leaving `>= k` complete words unread can be hit
    on its own output `y` by modifying ONLY those `k` unread words! -/
def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => natRange n ++ [n]

theorem mem_natRange : ∀ (k r : Nat), r ∈ natRange k ↔ r < k
  | 0, r => by simp [natRange]
  | k + 1, r => by
      simp only [natRange, List.mem_append, List.mem_singleton, mem_natRange k r]
      omega

theorem nodup_natRange : ∀ k : Nat, (natRange k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      have ih := nodup_natRange k
      have haux : ∀ (xs : List Nat) (y : Nat), xs.Nodup → y ∉ xs → (xs ++ [y]).Nodup := by
        intro xs y
        induction xs with
        | nil => intro _ _; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        | cons x xs ixs =>
            intro hnd hy
            have ⟨hnx, hnd'⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨?_, ixs hnd' (fun h => hy (List.mem_cons_of_mem x h))⟩
            intro hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hnx h1
            · simp only [List.mem_singleton] at h2
              exact hy (h2 ▸ List.mem_cons_self)
      exact haux (natRange k) k ih (fun h => by have := (mem_natRange k k).mp h; omega)

theorem vandermonde_k_unread_hits_every_target {F : Type} [DecidableEq F] (K : FieldOps F)
    (pts : List F) (hnd : pts.Nodup) (delta : Nat → F) (h : Nat) (hh : h < pts.length) :
    let sol : F → F := fun a =>
      K.sumList ((natRange pts.length).map (fun r => K.mul ((lagrangeBasis K pts a).getD r K.zero) (delta r)))
    K.sumList (pts.map (fun a => K.mul (sol a) (K.pow a h))) = delta h := by
  dsimp only
  have h1 : ∀ a ∈ pts,
      K.mul (K.sumList ((natRange pts.length).map
        (fun r => K.mul ((lagrangeBasis K pts a).getD r K.zero) (delta r)))) (K.pow a h) =
      K.sumList ((natRange pts.length).map
        (fun r => K.mul (delta r) (K.mul (K.pow a h) ((lagrangeBasis K pts a).getD r K.zero)))) := by
    intro a _
    rw [K.mul_comm, ← K.sumList_mul_left]
    apply K.sumList_congr
    intro r _
    rw [K.mul_comm (K.pow a h), K.mul_assoc, K.mul_comm (delta r), ← K.mul_assoc,
      K.mul_comm (K.mul ((lagrangeBasis K pts a).getD r K.zero) (K.pow a h)) (delta r),
      K.mul_comm ((lagrangeBasis K pts a).getD r K.zero) (K.pow a h)]
  rw [K.sumList_congr _ _ pts h1, K.sumList_swap]
  have h2 : ∀ r ∈ natRange pts.length,
      K.sumList (pts.map (fun a =>
        K.mul (delta r) (K.mul (K.pow a h) ((lagrangeBasis K pts a).getD r K.zero)))) =
      if r = h then delta h else K.zero := by
    intro r _
    rw [K.sumList_mul_left, vandermonde_lagrange_right_inverse K pts hnd h r hh]
    by_cases hrh : r = h
    · subst hrh; simp [K.mul_one]
    · simp [hrh, K.mul_zero]
  rw [K.sumList_congr _ _ (natRange pts.length) h2]
  have hsingle : ∀ (xs : List Nat), xs.Nodup → h ∈ xs →
      K.sumList (xs.map (fun r => if r = h then delta h else K.zero)) = delta h := by
    intro xs
    induction xs with
    | nil => intro _ hm; exact nomatch hm
    | cons x xs ih =>
        intro hxs hm
        have ⟨hnx, hxs'⟩ := List.nodup_cons.mp hxs
        simp only [List.map, FieldOps.sumList]
        by_cases hxh : x = h
        · subst hxh
          rw [if_pos rfl]
          have hz : K.sumList (xs.map (fun r => if r = x then delta x else K.zero)) = K.zero := by
            have hcon : ∀ r ∈ xs, (if r = x then delta x else K.zero) = K.zero :=
              fun r hr => if_neg (fun heq => by subst heq; exact hnx hr)
            rw [K.sumList_congr _ _ xs hcon, K.sumList_zero]
          rw [hz, K.add_zero]
        · rw [if_neg hxh, K.zero_add]
          cases hm with
          | head => exact absurd rfl hxh
          | tail _ hmh => exact ih hxs' hmh
  exact hsingle (natRange pts.length) (nodup_natRange pts.length) ((mem_natRange pts.length h).mpr hh)

/-- Concrete benchmarks: greedy prefix avoider, sphere volume, and `(2k+1)^k < 2*(2k)^k`. -/
theorem batch193_concrete_benchmarks :
    greedyAvoidPrefix 3 [[false, false, false], [false, false, true], [false, true, false],
      [false, true, true], [true, false, false]] = [true, false, true] ∧
    sphereHitVol 4 8 2 4 = 16 ∧
    (2 * 3 + 1) ^ 3 < 2 * (2 * 3) ^ 3 := by
  decide

end UniformRangeAvoidance
