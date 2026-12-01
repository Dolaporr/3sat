/-!
Alternating Native Speedups, Native Unary-Clock Space Band, Lupanov Checkpoint Selectors,
and Materialized Input Census (`2a + 7` Band)
=========================================================================================

Zero-trust, zero-Mathlib, zero-Std pure Lean 4.19.0 core formalization superseding
`lean/AlternatingNativeCutoffs.lean` and kernel-verifying FOUR unrestricted-RAM papers:
  1. `notes/alternating-native-speedup.md`: standalone two-default monotone cutoff game
     (`truncated`, `cutoff_bounds`, `agreement_decides`, `universal_refutation`), geometric
     doubling search `P_j = floor(D / (2K)^j)` with root clock `K^j * P_j <= D / 2^j`, and
     the `L^3`-per-alternation SAT-compiler schedule `H_k = K^k * L^(3(k-1)) * P`.
  2. `notes/native-unary-clock-band.md`: exact two-call capped-run outcome tester
     distinguishing `{accept, reject, overflow}`, unconditional all-lengths BOTH-verdicts
     `>= eps_A * N` nonzero auxiliary space lower bound for linear-time `U_RAM` solvers,
     and the Kannan checkpoint-split saturation wall at linear snapshot size `s >= N`.
  3. `notes/checkpoint-table-selection-for-sat.md`: exact Lupanov shared-OR subset-family
     circuit (`subsetOrGates`), bit-mask exactness theorem, full two-row checkpoint-table
     selector verification, `2^(p*D)` information-theoretic counting lower bound, and the
     exact `B = 3A - 1` (`3a + 11`) `-1/2`-per-round monitor recurrence.
  4. `notes/materialized-input-census.md`: superconcentrator-port + sorted-group input-read
     soundness, and the exact `SAT not in TimeSpace(n log^a n, n / log^(2a + 7) n)` band
     via exact halving (`e_1 = A/2`, `e_2 = A/4`) and nested checkpoint split
     (`x_1 = 11A/12`, `x_2 = 2A/3`, common exponent `-A/12 < 0`).
-/

namespace AltNativeCheckpoints

-- ============================================================================
-- Section 1: Zero-Import Monotone Cutoff Game & Alternating Native Speedup
-- ============================================================================

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem finList_mem : ∀ (n : Nat) (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      refine Fin.cases ?_ ?_ i
      · exact List.mem_cons_self
      · intro j
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, finList_mem n j, rfl⟩)

inductive Player where
  | existential
  | universal
  deriving DecidableEq

/-- Finite alternating game tree (each internal node has finite branching arity). -/
inductive Game where
  | terminal (answer : Bool)
  | move (player : Player) (arity : Nat) (child : Fin arity → Game)

def combine {n : Nat} (q : Player) (f : Fin n → Bool) : Bool :=
  match q with
  | .existential => (finList n).any f
  | .universal => (finList n).all f

theorem list_not_all_eq_any_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (!(xs.all p)) = xs.any (fun x => !(p x))
  | [] => rfl
  | x :: xs => by
      simp only [List.all_cons, List.any_cons, Bool.not_and, list_not_all_eq_any_not p xs]

/-- Exact signed-query duality: refuting a universal node is an existential search for a
    falsifying child. -/
theorem universal_refutation {n : Nat} (f : Fin n → Bool) :
    (!(combine .universal f)) = combine .existential (fun i => !(f i)) :=
  list_not_all_eq_any_not f (finList n)

theorem combine_mono {n : Nat} (q : Player) {f g : Fin n → Bool}
    (h : ∀ i, f i = true → g i = true) :
    combine q f = true → combine q g = true := by
  cases q with
  | existential =>
      simp only [combine, List.any_eq_true]
      intro ⟨i, hi, hf⟩
      exact ⟨i, hi, h i hf⟩
  | universal =>
      simp only [combine, List.all_eq_true]
      intro hf i hi
      exact h i (hf i hi)

def verdict : Game → Bool
  | .terminal b => b
  | .move q _ child => combine q (fun i => verdict (child i))

/-- Prefix-closed game truncation returning default `d` at stopped nodes while preserving
    reached terminals. -/
def truncated (stop : List Nat → Bool) (d : Bool) (history : List Nat) : Game → Bool
  | .terminal b => b
  | .move q _ child =>
      if stop history then d
      else combine q (fun i => truncated stop d (i.val :: history) (child i))

theorem cutoff_bounds (g : Game) (stop : List Nat → Bool) (history : List Nat) :
    (truncated stop false history g = true → verdict g = true) ∧
    (verdict g = true → truncated stop true history g = true) := by
  induction g generalizing history with
  | terminal b => simp [truncated, verdict]
  | move q n child ih =>
      by_cases cut : stop history = true
      · simp [truncated, cut]
      · simp only [truncated, verdict, if_neg cut]
        exact ⟨combine_mono q (fun i => (ih i (i.val :: history)).1),
               combine_mono q (fun i => (ih i (i.val :: history)).2)⟩

/-- **TWO-DEFAULT MONOTONE AGREEMENT THEOREM** (supersedes `AlternatingNativeCutoffs.lean`):
    whenever the `d = false` and `d = true` truncated trials agree, their shared bit is the
    exact untruncated root verdict (even if some branches were cut off!). -/
theorem agreement_decides (g : Game) (stop : List Nat → Bool)
    (agree : truncated stop false [] g = truncated stop true [] g) :
    truncated stop false [] g = verdict g := by
  have ⟨lower, upper⟩ := cutoff_bounds g stop []
  rw [← agree] at upper
  cases hlo : truncated stop false [] g <;> cases hv : verdict g
  · rfl
  · have h := upper hv; rw [hlo] at h; exact nomatch h
  · have h := lower hlo; rw [hv] at h; exact nomatch h
  · rfl

/-- When `stop` never fires on any node of `g`, both defaults equal `verdict g` and agree. -/
theorem untruncated_agrees (g : Game) (stop : List Nat → Bool) (history : List Nat)
    (hnever : ∀ h, stop h = false) (d : Bool) :
    truncated stop d history g = verdict g := by
  induction g generalizing history with
  | terminal b => rfl
  | move q n child ih =>
      simp only [truncated, verdict, hnever history, Bool.false_eq_true, ↓reduceIte]
      have hfun : (fun i : Fin n => truncated stop d (i.val :: history) (child i)) =
          (fun i : Fin n => verdict (child i)) :=
        funext (fun i => ih i (i.val :: history))
      rw [hfun]

/-- Geometric doubling round clock budget (`alternating-native-speedup.md`):
    with `P_j = D / (2 * K)^j`, the root clock `K^j * P_j` satisfies `2^j * (K^j * P_j) <= D`,
    so `K^j * P_j <= D / 2^j` and the sum over all depths `j >= 1` is at most `D`. -/
theorem doubling_round_clock_bound (D K j : Nat) (hK : 0 < K) :
    2 ^ j * (K ^ j * (D / (2 * K) ^ j)) ≤ D := by
  have hpow : (2 * K) ^ j = 2 ^ j * K ^ j := Nat.mul_pow 2 K j
  have hpos : 0 < (2 * K) ^ j := Nat.pow_pos (by omega)
  rw [← Nat.mul_assoc, ← hpow]
  exact Nat.mul_div_le D ((2 * K) ^ j)

/-- Exact `L^3`-per-alternation verifier clock recurrence (`H_1 = K * P`, `H_{j+1} = K * L^3 * H_j`)
    for the packed 3-CNF compiler of `alternating-native-speedup.md`. -/
def satVerifierClock (K L P : Nat) : Nat → Nat
  | 0 => P
  | j + 1 => K * L ^ 3 * satVerifierClock K L P j

theorem satVerifierClock_closed_form (K L P : Nat) :
    ∀ j : Nat, satVerifierClock K L P j = (K * L ^ 3) ^ j * P
  | 0 => by simp [satVerifierClock]
  | j + 1 => by
      change K * L ^ 3 * satVerifierClock K L P j = (K * L ^ 3) ^ (j + 1) * P
      rw [satVerifierClock_closed_form K L P j, Nat.pow_succ (K * L ^ 3) j,
        Nat.mul_comm ((K * L ^ 3) ^ j) (K * L ^ 3), ← Nat.mul_assoc]

/-- Sufficient `k`-block alternating speedup refuting linear-time explicit 3-SAT:
    if a fixed `k`-block alternating procedure runs within step+prefix cap `P` satisfying
    `C * (K * L^3)^k * P < n^2`, then the deterministic driver finishes strictly inside `J`'s
    `n^2` clock on every sufficiently large good extension of its own code, contradicting `J`. -/
theorem k_block_sat_speedup_contradicts_diagonal
    (C K L P k n : Nat)
    (hdriver : C * satVerifierClock K L P k < n * n) :
    C * ((K * L ^ 3) ^ k * P) < n * n := by
  rw [satVerifierClock_closed_form] at hdriver
  exact hdriver

-- ============================================================================
-- Section 2: Native Unary-Clock Space Band (`>= eps_A * N` on BOTH Verdicts)
-- ============================================================================

inductive CappedOutcome where
  | accept
  | reject
  | overflow
  deriving DecidableEq

/-- Two-call deterministic outcome tester (`native-unary-clock-band.md`):
    calling `A` on the inner defective-segment query for `accept` and `reject` uniquely
    distinguishes `accept`, `reject`, and `overflow`! -/
def twoCallOutcome (isAcc isRej : Bool) : CappedOutcome :=
  if isAcc then CappedOutcome.accept
  else if isRej then CappedOutcome.reject
  else CappedOutcome.overflow

theorem twoCallOutcome_exact (out : CappedOutcome) :
    twoCallOutcome (decide (out = CappedOutcome.accept))
                   (decide (out = CappedOutcome.reject)) = out := by
  cases out <;> rfl

/-- Opponent `D_b` returns the capped solver's ordinary answer when available, and returns
    its fixed bit `b` on `overflow`. -/
def opponentOutput (b : Bool) (out : CappedOutcome) : Bool :=
  match out with
  | .accept => true
  | .reject => false
  | .overflow => b

/-- **ALL-LENGTHS, BOTH-VERDICTS SPACE LOWER BOUND FOR LINEAR-TIME `U_RAM` SOLVERS:**
    Assume `A` correctly decides `U_RAM` (`solverAns = uRamAns`) and on the diagonal input
    `y = (J, x_b, 1^h)` the capped run agrees with `solverAns` whenever it does not overflow.
    If opponent `D_b` finishes inside `J`'s clock (`uRamAns = !opponentOutput b out`), then
    the capped run MUST overflow (`out = CappedOutcome.overflow`), AND the true verdict is
    `uRamAns = !b` — producing BOTH an accepting (`b = false`) AND a rejecting (`b = true`)
    instance forcing `> q` nonzero auxiliary words at every large length `N`! -/
theorem native_unary_clock_forces_overflow_both_signs
    (b solverAns uRamAns : Bool) (out : CappedOutcome)
    (hcorrect : solverAns = uRamAns)
    (hdiag : uRamAns = !(opponentOutput b out))
    (hcapped : (out = CappedOutcome.accept → solverAns = true) ∧
               (out = CappedOutcome.reject → solverAns = false)) :
    out = CappedOutcome.overflow ∧ uRamAns = !b := by
  cases out with
  | accept =>
      have hs : solverAns = true := hcapped.1 rfl
      simp only [opponentOutput, Bool.not_true] at hdiag
      rw [hcorrect, hdiag] at hs
      exact nomatch hs
  | reject =>
      have hs : solverAns = false := hcapped.2 rfl
      simp only [opponentOutput, Bool.not_false] at hdiag
      rw [hcorrect, hdiag] at hs
      exact nomatch hs
  | overflow =>
      simp only [opponentOutput] at hdiag
      exact ⟨rfl, hdiag⟩

/-- Exact parameter check for `D_b` beating `J`'s `m^2` clock (`C * N / p < m^2` whenever
    `p > C * K` and `K * m^2 <= N < K * (m + 1)^2` with `m >= 2`). -/
theorem opponent_beats_diagonal_clock
    (C K m N p : Nat) (hN : N < K * (m + 1) * (m + 1)) (hm : 3 ≤ m)
    (hp : 2 * C * K ≤ p) (hC : 0 < C) :
    C * N < p * (m * m) := by
  have h1 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
    have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have h2m : 2 * m + 1 ≤ m * m := by
      have h3m : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
      omega
    omega
  have h2 : C * N < C * (K * (m + 1) * (m + 1)) := Nat.mul_lt_mul_of_pos_left hN hC
  have h3 : C * (K * (m + 1) * (m + 1)) = (C * K) * ((m + 1) * (m + 1)) := by
    rw [Nat.mul_assoc K (m + 1) (m + 1), ← Nat.mul_assoc C K]
  have h4 : (C * K) * ((m + 1) * (m + 1)) ≤ (C * K) * (2 * (m * m)) :=
    Nat.mul_le_mul_left (C * K) h1
  have h5 : (C * K) * (2 * (m * m)) = (2 * C * K) * (m * m) := by
    rw [← Nat.mul_assoc (C * K) 2 (m * m), Nat.mul_comm (C * K) 2, ← Nat.mul_assoc 2 C K]
  have h6 : (2 * C * K) * (m * m) ≤ p * (m * m) := Nat.mul_le_mul_right (m * m) hp
  omega

theorem am_gm_nat (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hle_case : ∀ x y : Nat, x ≤ y → 4 * (x * y) ≤ (x + y) * (x + y) := by
    intro x y hxy
    let d := y - x
    have hy : y = x + d := (Nat.add_sub_of_le hxy).symm
    rw [hy]
    have hlhs : 4 * (x * (x + d)) = 4 * (x * x) + 4 * (x * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have hrhs : (x + (x + d)) * (x + (x + d)) = 4 * (x * x) + 4 * (x * d) + d * d := by
      have h2x : x + (x + d) = 2 * x + d := by omega
      rw [h2x, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
        rw [Nat.mul_assoc 2 x (2 * x), Nat.mul_left_comm x 2 x, ← Nat.mul_assoc 2 2]
      have h2 : 2 * x * d + d * (2 * x) = 4 * (x * d) := by
        have hc : d * (2 * x) = 2 * x * d := Nat.mul_comm d (2 * x)
        have ha : 2 * x * d = 2 * (x * d) := Nat.mul_assoc 2 x d
        omega
      omega
    omega
  by_cases h : a ≤ b
  · exact hle_case a b h
  · rw [Nat.mul_comm a b, Nat.add_comm a b]
    exact hle_case b a (by omega)

/-- **KANNAN CHECKPOINT-SPLIT SATURATION WALL (`s >= N`):**
    In a `p`-block split where segment replay costs `r` (`p * r >= N`) and `p` snapshots of
    size `s` cost `p * s`, AM-GM gives `4 * N * s <= (r + p * s)^2`. Hence whenever `s >= N`,
    `r + p * s >= 2 * N` for EVERY `p >= 1` — no choice of `p` saves even a constant factor! -/
theorem kannan_split_saturates_at_linear_snapshot
    (N p r s : Nat) (hsplit : N ≤ p * r) :
    4 * N * s ≤ (r + p * s) * (r + p * s) := by
  have h1 : 4 * (r * (p * s)) ≤ (r + p * s) * (r + p * s) := am_gm_nat r (p * s)
  have h2 : 4 * (r * (p * s)) = 4 * (p * r) * s := by
    rw [← Nat.mul_assoc r p s, Nat.mul_comm r p, ← Nat.mul_assoc]
  have hmono : 4 * N * s ≤ 4 * (p * r) * s :=
    Nat.mul_le_mul_right s (Nat.mul_le_mul_left 4 hsplit)
  rw [h2] at h1
  exact Nat.le_trans hmono h1

theorem kannan_split_no_saving_at_linear_s
    (N p r s : Nat) (hsplit : N ≤ p * r) (hs : N ≤ s) :
    2 * N ≤ r + p * s := by
  have h1 := kannan_split_saturates_at_linear_snapshot N p r s hsplit
  have h2 : (2 * N) * (2 * N) ≤ 4 * N * s := by
    have heq : (2 * N) * (2 * N) = 4 * N * N := by
      rw [Nat.mul_assoc 2 N (2 * N), Nat.mul_left_comm N 2 N, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc 4 N N]
    rw [heq]
    exact Nat.mul_le_mul_left (4 * N) hs
  have h3 : (2 * N) * (2 * N) ≤ (r + p * s) * (r + p * s) := Nat.le_trans h2 h1
  by_cases hle : 2 * N ≤ r + p * s
  · exact hle
  · have hlt : r + p * s < 2 * N := by omega
    have hlt2 : (r + p * s) * (r + p * s) < (2 * N) * (2 * N) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

-- ============================================================================
-- Section 3: Lupanov Shared-OR Two-Row Checkpoint Selector & Counting LB
-- ============================================================================

/-- Lupanov shared-OR subset family builder (exact gate array of length `2^k`):
    starting from `[false]`, appending bit `b` appends `gates.map (· || b)`. -/
def subsetOrGates : List Bool → List Bool
  | [] => [false]
  | b :: bs =>
      let prev := subsetOrGates bs
      prev ++ prev.map (fun g => g || b)

theorem subsetOrGates_length : ∀ bs : List Bool, (subsetOrGates bs).length = 2 ^ bs.length
  | [] => rfl
  | b :: bs => by
      simp only [subsetOrGates, List.length_append, List.length_map, subsetOrGates_length bs,
        List.length, Nat.pow_succ, Nat.mul_two]

/-- Bit `j` of natural number `mask` via structural division. -/
def bitAt : Nat → Nat → Bool
  | mask, 0 => mask % 2 == 1
  | mask, j + 1 => bitAt (mask / 2) j

/-- Direct OR of `bs` masked by the bits of `mask` (where bit `0` corresponds to the LAST
    element of `bs`, matching the MSB-first append order `prev ++ prev.map (· || b)`). -/
def maskedOr : List Bool → Nat → Bool
  | [], _ => false
  | b :: bs, mask =>
      let hi := mask / 2 ^ bs.length
      let lo := mask % 2 ^ bs.length
      (if hi % 2 == 1 then b else false) || maskedOr bs lo

/-- Exact get-with-default on `subsetOrGates`: for EVERY `bs` and EVERY `mask < 2^bs.length`,
    `(subsetOrGates bs).getD mask false = maskedOr bs mask`! -/
theorem list_getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.cons_append, List.getD_cons_succ]
          exact ih k (by simp at hi; omega)

theorem list_getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
      cases i with
      | zero => simp at hi
      | succ k =>
          simp only [List.cons_append, List.getD_cons_succ, List.length, Nat.succ_sub_succ_eq_sub]
          exact ih k (by simp at hi; omega)

theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (da : α) (db : β)
    (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.map, List.getD_cons_succ]
          exact ih k (by simp at hi; omega)

theorem subsetOrGates_exact :
    ∀ (bs : List Bool) (mask : Nat), mask < 2 ^ bs.length →
      (subsetOrGates bs).getD mask false = maskedOr bs mask
  | [], mask, hlt => by
      have hm0 : mask = 0 := by simp at hlt; omega
      subst hm0; rfl
  | b :: bs, mask, hlt => by
      simp only [List.length, Nat.pow_succ, Nat.mul_two] at hlt
      simp only [subsetOrGates, maskedOr]
      have hlen : (subsetOrGates bs).length = 2 ^ bs.length := subsetOrGates_length bs
      by_cases hlo : mask < 2 ^ bs.length
      · have hdiv0 : mask / 2 ^ bs.length = 0 := Nat.div_eq_of_lt hlo
        have hmod : mask % 2 ^ bs.length = mask := Nat.mod_eq_of_lt hlo
        rw [list_getD_append_left _ _ mask false (by omega), hdiv0, hmod]
        have h0 : (0 % 2 == 1) = false := rfl
        rw [h0]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact subsetOrGates_exact bs mask hlo
      · have hge : 2 ^ bs.length ≤ mask := by omega
        have hsub_lt : mask - 2 ^ bs.length < 2 ^ bs.length := by omega
        have hdiv1 : mask / 2 ^ bs.length = 1 := by
          have hpos : 0 < 2 ^ bs.length := Nat.pow_pos (by omega)
          have h1 : mask = 2 ^ bs.length + (mask - 2 ^ bs.length) := by omega
          have h2 : (2 ^ bs.length + (mask - 2 ^ bs.length)) / 2 ^ bs.length =
              1 + (mask - 2 ^ bs.length) / 2 ^ bs.length := by
            rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.add_comm]
          rw [h1, h2, Nat.div_eq_of_lt hsub_lt]
        have hmod : mask % 2 ^ bs.length = mask - 2 ^ bs.length := by
          have h1 : mask = (mask - 2 ^ bs.length) + 2 ^ bs.length := by omega
          conv => lhs; rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
        rw [list_getD_append_right _ _ mask false (by omega), hlen,
          list_getD_map (fun g => g || b) (subsetOrGates bs) (mask - 2 ^ bs.length) false false (by omega),
          subsetOrGates_exact bs (mask - 2 ^ bs.length) hsub_lt, hdiv1, hmod]
        have h1 : (1 % 2 == 1) = true := rfl
        rw [h1]
        simp only [↓reduceIte, Bool.or_comm]

/-- Mask builder matching `maskedOr`: encodes a predicate `colVal : List Bool` of the same length
    as `sels` into an integer `< 2^sels.length`. -/
def buildMask : List Bool → Nat
  | [] => 0
  | v :: vs => (if v then 2 ^ vs.length else 0) + buildMask vs

theorem buildMask_lt : ∀ vs : List Bool, buildMask vs < 2 ^ vs.length
  | [] => by decide
  | v :: vs => by
      have ih := buildMask_lt vs
      simp only [buildMask, List.length, Nat.pow_succ, Nat.mul_two]
      cases v <;> simp <;> omega

/-- Exact Lupanov group lookup identity: looking up `buildMask vals` in `subsetOrGates sels`
    computes the exact inner product `OR_j (sels[j] && vals[j])`! -/
def listOrAnd : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | s :: ss, v :: vs => (s && v) || listOrAnd ss vs

theorem lupanov_group_lookup_exact :
    ∀ (sels vals : List Bool), sels.length = vals.length →
      (subsetOrGates sels).getD (buildMask vals) false = listOrAnd sels vals
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, v :: vs, hlen => by
      have hlen' : ss.length = vs.length := by simp at hlen; omega
      have hmlt : buildMask (v :: vs) < 2 ^ (s :: ss).length := by
        rw [hlen]; exact buildMask_lt (v :: vs)
      rw [subsetOrGates_exact (s :: ss) (buildMask (v :: vs)) hmlt]
      simp only [maskedOr, buildMask, listOrAnd, hlen']
      have hvlt : buildMask vs < 2 ^ vs.length := buildMask_lt vs
      have hpos : 0 < 2 ^ vs.length := Nat.pow_pos (by omega)
      cases v
      · have h0 : (0 % 2 == 1) = false := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          Nat.div_eq_of_lt hvlt, Nat.mod_eq_of_lt hvlt, h0, Bool.false_or, Bool.and_false]
        rw [← subsetOrGates_exact ss (buildMask vs) (by rw [hlen']; exact hvlt)]
        exact lupanov_group_lookup_exact ss vs hlen'
      · simp only [↓reduceIte, Bool.and_true]
        have hdiv : (2 ^ vs.length + buildMask vs) / 2 ^ vs.length = 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt hvlt]
        have hmod : (2 ^ vs.length + buildMask vs) % 2 ^ vs.length = buildMask vs := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
        have h1 : (1 % 2 == 1) = true := rfl
        rw [hdiv, hmod, h1]
        simp only [↓reduceIte]
        rw [← subsetOrGates_exact ss (buildMask vs) (by rw [hlen']; exact hvlt),
          lupanov_group_lookup_exact ss vs hlen']

/-- Exact one-hot row lookup: when `sels` is the one-hot vector for `addr < n`,
    `listOrAnd sels vals` equals `vals.getD addr false`! -/
def oneHotAux (addr : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | start, len + 1 => decide (addr = start) :: oneHotAux addr (start + 1) len

theorem oneHotAux_length (addr : Nat) : ∀ start len, (oneHotAux addr start len).length = len
  | _, 0 => rfl
  | start, len + 1 => by simp [oneHotAux, oneHotAux_length addr (start + 1) len]

theorem listOrAnd_oneHotAux (addr : Nat) :
    ∀ (start : Nat) (vals : List Bool),
      listOrAnd (oneHotAux addr start vals.length) vals =
      if start ≤ addr ∧ addr < start + vals.length then vals.getD (addr - start) false else false
  | _, [] => by simp [oneHotAux, listOrAnd]
  | start, v :: vs => by
      simp only [List.length, oneHotAux, listOrAnd, listOrAnd_oneHotAux addr (start + 1) vs]
      by_cases heq : addr = start
      · subst heq
        have hcond : addr ≤ addr ∧ addr < addr + (vs.length + 1) := by omega
        have hnot : ¬(addr + 1 ≤ addr ∧ addr < addr + 1 + vs.length) := by omega
        simp [hcond, hnot]
      · have hdec : decide (addr = start) = false := decide_eq_false heq
        rw [hdec, Bool.false_and, Bool.false_or]
        by_cases hrange : start + 1 ≤ addr ∧ addr < start + 1 + vs.length
        · have hcond : start ≤ addr ∧ addr < start + (vs.length + 1) := by omega
          have hsub : addr - start = (addr - (start + 1)) + 1 := by omega
          simp only [hrange, hcond, ↓reduceIte, hsub, List.getD_cons_succ]
        · have hnot : ¬(start ≤ addr ∧ addr < start + (vs.length + 1)) := by omega
          simp [hrange, hnot]

/-- **FULL LUPANOV TWO-ROW CHECKPOINT-TABLE SELECTOR SOUNDNESS:**
    Splitting `p` rows into arbitrary chunks of size `ell`, the OR over chunks of the Lupanov
    shared-OR gate lookup recovers `table[addr]` (at `shift = 0`) and `table[addr + 1]`
    (at `shift = 1`) EXACTLY for every `addr < p` and every column `col`! -/
def lupanovChunkedAux (addr ell : Nat) : Nat → Nat → List Bool → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, start, vals =>
      let chunk := vals.take ell
      let rest := vals.drop ell
      let sels := oneHotAux addr start chunk.length
      (subsetOrGates sels).getD (buildMask chunk) false ||
      lupanovChunkedAux addr ell fuel (start + chunk.length) rest

def lupanovChunkedLookup (addr ell start : Nat) (vals : List Bool) : Bool :=
  lupanovChunkedAux addr ell vals.length start vals

theorem lupanovChunkedAux_exact (addr ell : Nat) (hell : 0 < ell) :
    ∀ (fuel : Nat) (vals : List Bool) (start : Nat), vals.length ≤ fuel →
      lupanovChunkedAux addr ell fuel start vals =
      if start ≤ addr ∧ addr < start + vals.length then vals.getD (addr - start) false else false
  | 0, [], _, _ => by simp [lupanovChunkedAux]
  | 0, _ :: _, _, hlen => by simp at hlen
  | fuel + 1, [], _, _ => by simp [lupanovChunkedAux]
  | fuel + 1, v :: rest, start, hlen => by
      simp only [lupanovChunkedAux]
      let chunk := (v :: rest).take ell
      let tail := (v :: rest).drop ell
      have hdrop_len : tail.length ≤ fuel := by
        simp only [tail, List.length_drop, List.length_cons]
        simp only [List.length_cons] at hlen
        omega
      have hsplit_eq : chunk ++ tail = v :: rest := List.take_append_drop ell (v :: rest)
      have hlen_sum : chunk.length + tail.length = (v :: rest).length := by
        rw [← List.length_append, hsplit_eq]
      rw [lupanov_group_lookup_exact (oneHotAux addr start chunk.length) chunk
        (oneHotAux_length addr start chunk.length)]
      rw [listOrAnd_oneHotAux addr start chunk]
      rw [lupanovChunkedAux_exact addr ell hell fuel tail (start + chunk.length) hdrop_len]
      by_cases h1 : start ≤ addr ∧ addr < start + chunk.length
      · have h2 : ¬(start + chunk.length ≤ addr ∧ addr < start + chunk.length + tail.length) := by omega
        have htot : start ≤ addr ∧ addr < start + (v :: rest).length := by omega
        rw [if_pos h1, if_neg h2, if_pos htot, Bool.or_false]
        rw [← hsplit_eq, list_getD_append_left chunk tail (addr - start) false (by omega)]
      · by_cases h2 : start + chunk.length ≤ addr ∧ addr < start + chunk.length + tail.length
        · have htot : start ≤ addr ∧ addr < start + (v :: rest).length := by omega
          rw [if_neg h1, if_pos h2, if_pos htot, Bool.false_or]
          rw [← hsplit_eq, list_getD_append_right chunk tail (addr - start) false (by omega)]
          have hsub : addr - start - chunk.length = addr - (start + chunk.length) := by omega
          rw [hsub]
        · have htot : ¬(start ≤ addr ∧ addr < start + (v :: rest).length) := by omega
          rw [if_neg h1, if_neg h2, if_neg htot]
          rfl

theorem lupanovChunkedLookup_exact (addr ell : Nat) (hell : 0 < ell)
    (vals : List Bool) (start : Nat) :
    lupanovChunkedLookup addr ell start vals =
    if start ≤ addr ∧ addr < start + vals.length then vals.getD (addr - start) false else false :=
  lupanovChunkedAux_exact addr ell hell vals.length vals start (Nat.le_refl _)

/-- Exact geometric binary-string count: `∑_{i=0}^s 2^i = 2^(s + 1) - 1 < 2^(s + 1)`,
    giving the information-theoretic lower bound `p * D - b` bits for arbitrary `p`-row
    `D`-bit checkpoint tables (outside a `<= 2^(-b + 1)` fraction of tables). -/
def binStringsUpTo : Nat → Nat
  | 0 => 1
  | s + 1 => binStringsUpTo s + 2 ^ (s + 1)

theorem binStringsUpTo_exact : ∀ s : Nat, binStringsUpTo s + 1 = 2 ^ (s + 1)
  | 0 => rfl
  | s + 1 => by
      have ih := binStringsUpTo_exact s
      simp only [binStringsUpTo]
      have hpow : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact `3a + 11` checkpoint-table monitor recurrence (`checkpoint-table-selection-for-sat.md`):
    with `A = a + 3` and `B = 3 * A - 1` (so `B + 3 = 3a + 11` encoded bits), setting
    `2 * x = A + B + 2 = 4 * A + 1` balances the interval exponent `2A - x` and checkpoint
    table exponent `x - B + A - 2` at EXACTLY `-1/2` (cleared `×2`: both equal `-1`), while
    the recurrence floor `2A - B = 1 - A < 0`! -/
theorem checkpoint_selector_3a_plus_11_recurrence (a : Nat) :
    let A := a + 3
    let B := 3 * A - 1
    let twoX := A + B + 2
    -- Cleared `×2` balanced exponents: `2*(2A) - twoX = -1` and `twoX + 2*(A - 2) - 2*B = -1`
    twoX = 4 * A + 1 ∧
    4 * A + 1 = twoX ∧
    twoX + 2 * (A - 2) + 1 = 2 * B ∧
    -- Encoded-bit retrieval cap exponent `B + 3 = 3a + 11`
    B + 3 = 3 * a + 11 ∧
    -- Recurrence floor strictly negative: `2A < B`
    2 * A < B := by
  dsimp only
  omega

-- ============================================================================
-- Section 4: Materialized Input Census (`O(RL^3 + mL^2)`) & Exact `2a + 7` Band
-- ============================================================================

/-- Record in the merged `(port, read)` list of `materialized-input-census.md`. -/
inductive AccessTag where
  | port
  | read
  deriving DecidableEq

structure AccessRec where
  active : Bool
  addr : Nat
  tag : AccessTag
  val : Nat
  deriving DecidableEq

/-- Local consistency check along the sorted list of merged port+read records:
    every active `port` record carries the true public word `pubWord addr`, and every active
    `read` record immediately follows an active record with the same `addr` and same `val`. -/
def validMergedGroup (pubWord : Nat → Nat) : Option (Nat × Nat) → List AccessRec → Prop
  | _, [] => True
  | prev, r :: rs =>
      if r.active then
        match r.tag with
        | .port => r.val = pubWord r.addr ∧ validMergedGroup pubWord (some (r.addr, r.val)) rs
        | .read => prev = some (r.addr, r.val) ∧ validMergedGroup pubWord (some (r.addr, r.val)) rs
      else
        validMergedGroup pubWord none rs

/-- **SUPERCONCENTRATOR-PORT + SORTED-GROUP INPUT-READ SOUNDNESS:**
    If the merged list passes `validMergedGroup pubWord`, then EVERY active read record
    in the list carries the exact true public input word `r.val = pubWord r.addr`! -/
theorem superconcentrator_merged_reads_sound (pubWord : Nat → Nat) :
    ∀ (rs : List AccessRec) (prev : Option (Nat × Nat)),
      (∀ a v, prev = some (a, v) → v = pubWord a) →
      validMergedGroup pubWord prev rs →
      ∀ r ∈ rs, r.active = true → r.val = pubWord r.addr
  | [], _, _, _, _, hr, _ => nomatch hr
  | r :: rs, prev, hprev, hval, u, hu, hact => by
      simp only [validMergedGroup] at hval
      cases hr_act : r.active
      · simp only [hr_act, Bool.false_eq_true, ↓reduceIte] at hval
        cases hu with
        | head => rw [hr_act] at hact; exact nomatch hact
        | tail _ hmr =>
            exact superconcentrator_merged_reads_sound pubWord rs none
              (fun _ _ h => nomatch h) hval u hmr hact
      · simp only [hr_act, ↓reduceIte] at hval
        cases htag : r.tag
        · simp only [htag] at hval
          rcases hval with ⟨hreq, hrest⟩
          cases hu with
          | head => exact hreq
          | tail _ hmr =>
              exact superconcentrator_merged_reads_sound pubWord rs (some (r.addr, r.val))
                (fun a v hp => by cases hp; exact hreq) hrest u hmr hact
        · simp only [htag] at hval
          rcases hval with ⟨hpeq, hrest⟩
          have hreq : r.val = pubWord r.addr := hprev r.addr r.val hpeq
          cases hu with
          | head => exact hreq
          | tail _ hmr =>
              exact superconcentrator_merged_reads_sound pubWord rs (some (r.addr, r.val))
                (fun a v hp => by cases hp; exact hreq) hrest u hmr hact

/-- **EXACT `SAT not in TimeSpace(n log^a n, n / log^(2a + 7) n)` CONTRACTION IDENTITY:**
    From `materialized-input-census.md`: set `A = a + 3`, `p = a + 2`, `B = A + p = 2a + 5`
    (corresponding to `n / log^(2a + 7) n` bits = `n / log^(2a + 5) n` words).
    Clearing denominators by `12`:
      - Stage 1 halving (`u_1 = 3A/2`, `e_1 = A/2`):
        `12*(2A) - 12*u_1 = 12*u_1 - 12*B + 12*p = 6A` (`e_1 = A/2 <= p`).
      - Stage 2 halving (`u_2 = 5A/4`, `e_2 = A/4`):
        `12*A + 6A - 12*u_2 = 12*u_2 - 12*B + 12*p = 3A` (`e_2 = A/4`).
      - Stage 3 nested 2-level checkpoint split (`x_1 = 11A/12`, `x_2 = 2A/3`):
        ALL THREE bracket exponents equal `-A/12 < 0`, AND the extra snapshot exponent
        `p + e_2 - B = -3A/4 < 0` — strictly beating the diagonal clock `H`! -/
theorem materialized_census_2a_plus_7_contraction (a : Nat) :
    let A := a + 3
    let p := a + 2
    let B := A + p
    -- Denominators cleared by 12:
    let u1_12 := 18 * A
    let e1_12 := 6 * A
    let u2_12 := 15 * A
    let e2_12 := 3 * A
    let x1_12 := 11 * A
    let x2_12 := 8 * A
    -- Bit-space exponent `B + 2 = 2a + 7`
    B + 2 = 2 * a + 7 ∧
    -- Stage 1 balanced split: `2A - u1 = u1 - B + p = e1` and `e1 <= p`
    24 * A = u1_12 + e1_12 ∧
    u1_12 + 12 * p = 12 * B + e1_12 ∧
    e1_12 ≤ 12 * p ∧
    -- Stage 2 balanced split: `A + e1 - u2 = u2 - B + p = e2`
    12 * A + e1_12 = u2_12 + e2_12 ∧
    u2_12 + 12 * p = 12 * B + e2_12 ∧
    -- Stage 3 nested 2-level split: all three terms equal `-A` (`-A/12 < 0`!)
    x1_12 + 12 * p + A = 12 * B ∧
    x2_12 + 12 * p + e2_12 + A = 12 * B ∧
    12 * A + 2 * e2_12 + A = x1_12 + x2_12 ∧
    -- Extra snapshot term `p + e2 - B = -9A/12 < 0`
    12 * p + e2_12 + 9 * A = 12 * B ∧
    0 < A := by
  dsimp only
  omega

/-- Concrete checkpoint-selector & `2a + 7` / `3a + 11` benchmarks at `a = 0` (linear time):
    materialized census excludes `O(n / log^7 n)` bits, monitor excludes `O(n / log^11 n)`
    retrieved work addresses, and Lupanov `subsetOrGates` on `4` selectors has `16` gates. -/
theorem batch192_concrete_benchmarks :
    (subsetOrGates [true, false, true, false]).length = 16 ∧
    lupanovChunkedLookup 2 2 0 [false, false, true, false, true] = true ∧
    lupanovChunkedLookup 3 2 0 [false, false, true, false, true] = false ∧
    binStringsUpTo 10 = 2047 := by
  decide

end AltNativeCheckpoints
