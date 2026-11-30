/-
  MoserTardosConstructiveLllKsat.lean

  Batch 92 (Moonshot #2 / `k`-SAT Satisfiability & Entropy-Compression Landmark) —
  First-Principles 100% Constructive Pure-`Nat` Proof of Moser (STOC 2009) / Moser–Tardos (JACM 2010)
  Entropy-Compression Proof of the Symmetric Lovász Local Lemma for `k`-SAT!

  100% Constructive Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO logarithms, ZERO probability measure, ZERO sorry, ZERO admit, ZERO warnings):
    1. Concrete Uniform `k`-CNF Model & Reversible Single-Clause Resampling:
         - `resampleClause α C c` overwrites the `k` distinct variables of `C` with the `k` bits of `c`.
         - `readClauseBits (resampleClause α C c) C = c` (exact coin recovery!).
         - `falsifyClause (resampleClause α C c) C = α` whenever `evalClause α C = false`
           (exact assignment rewind!).
         - `evalClause_resampleClause_disjoint`: resampling `C` leaves every variable-disjoint clause
           unchanged!
    2. Iterative Moser–Tardos Algorithm (`moserStep`, `moserRun`) & Exact Stack Invariant (`StackInv`):
         - `StackInv`: every violated clause `j < topIdx` belongs to `⋃_{u ∈ stack} N⁺(u)`.
         - `moserStep_preserves_stackInv`: invariant preserved across Skip, Root-Push, Child-Push, Pop!
         - `moserRun_consumes_all_coins_of_unsat`: via the strict potential
           `2 * remCoins.length + stack.length + (F.length - topIdx)`, if `F` is UNSAT then
           `moserRun` consumes ALL `T` coin blocks within `F.length + 2 * T` steps!
    3. Exact Two-Phase Lossless Entropy-Compression Decoder (`replayLoop` + `rewindTrace`):
         - Phase 1 (`replayLoop_matches_moserRun`): from ONLY `(rootMask < 2^m, treeCode < 4^T, nbrCode < D^T)`,
           deterministically replays the EXACT `T`-step resampled clause sequence `trace`!
         - Phase 2 (`rewindTrace_exact`): from `(finalMask < 2^n, trace)`, losslessly recovers BOTH
           the initial assignment `initMask < 2^n` AND all `T` coin blocks `coins : List Nat`!
         - `moserDecode_moserEncode`: exact bijection proof `moserDecode (moserEncode x) = x` for every
           `x < 2^n * (2^k)^T` whenever `F` is UNSAT!
    4. Pure-`Nat` Pigeonhole & Bernoulli Threshold Theorems:
         - `injective_lt_le`: finite pigeonhole on `{0 .. A - 1} → {0 .. B - 1}` via `Nodup` list length.
         - `bernoulli_nat_double`: `(b + 1) ^ b ≥ 2 * b ^ b` for every `b ≥ 1`, yielding
           `∃ T, 2 ^ m * (4 * D) ^ T < (2 ^ k) ^ T` whenever **`4 * D < 2 ^ k`**!
    5. Main Theorem (`moser_tardos_lll_ksat`):
         - For EVERY uniform `k`-CNF `F` (`k ≥ 1`, `m` clauses on `n` variables, each clause having `k`
           distinct variables `< n`) whose inclusive clause-neighborhood sizes satisfy `|N⁺(i)| ≤ D`
           with **`4 * D < 2 ^ k`** (i.e., each clause shares variables with at most `2^(k-2) - 2`
           other clauses): **`F` IS CONSTRUCTIVELY SATISFIABLE (`∃ α, evalCNF α F = true`)**!
         - Concrete corollary `moser_tardos_3sat_disjoint_and_4sat_degree3`:
           - Every 3-SAT formula with `D = 1` (variable-disjoint clauses, `4 * 1 < 8`) is SAT!
           - Every 4-SAT formula with `D ≤ 3` (each clause intersects `≤ 2` others, `4 * 3 < 16`) is SAT!
           - Every `k`-SAT formula with `D ≤ 2 ^ (k - 2) - 1` (`k ≥ 3`) is SAT!
-/

namespace MoserTardosConstructiveLllKsat

/-! ## Section 1: Pure-`Nat` Bitmask, Base-`B` Packing & Pigeonhole Helpers -/

def bitAt (x i : Nat) : Bool := ((x / 2 ^ i) % 2 == 1)

def toMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => toMask k f + if f k then 2 ^ k else 0

theorem toMask_lt (n : Nat) (f : Nat → Bool) : toMask n f < 2 ^ n := by
  induction n with
  | zero => simp [toMask]
  | succ k ih =>
    simp only [toMask, Nat.pow_succ]
    cases f k <;> simp <;> omega

theorem bitAt_toMask (n : Nat) (f : Nat → Bool) :
    ∀ i < n, bitAt (toMask n f) i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [toMask]
    by_cases hik : i = k
    · subst hik
      have hlt : toMask i f < 2 ^ i := toMask_lt i f
      have hpos : 2 ^ i > 0 := Nat.pow_pos (by omega)
      simp only [bitAt]
      cases hfi : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]; rfl
    · have hilt : i < k := by omega
      have hsub := ih i hilt
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hsub
      · simp only [↓reduceIte]
        have hpow_eq : 2 ^ k = (2 * 2 ^ (k - 1 - i)) * 2 ^ i := by
          have hk_eq : k = (k - 1 - i) + 1 + i := by omega
          conv => lhs; rw [hk_eq]
          rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
        have hpos : 2 ^ i > 0 := Nat.pow_pos (by omega)
        simp only [bitAt] at hsub ⊢
        rw [hpow_eq, Nat.add_mul_div_right _ _ hpos]
        have hmod : (toMask k f / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (toMask k f / 2 ^ i) % 2 := by omega
        rw [hmod]; exact hsub

theorem toMask_bitAt_eq (n : Nat) : ∀ x < 2 ^ n, toMask n (bitAt x) = x := by
  induction n with
  | zero => intro x hx; simp [toMask]; omega
  | succ k ih =>
    intro x hx
    simp only [toMask]
    have hpos : 2 ^ k > 0 := Nat.pow_pos (by omega)
    have hmod_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hpos
    have hdiv_le : x / 2 ^ k < 2 := by
      rw [Nat.pow_succ] at hx
      exact Nat.div_lt_of_lt_mul (by omega)
    have hcongr : toMask k (bitAt x) = toMask k (bitAt (x % 2 ^ k)) := by
      have hgen : ∀ (m : Nat) (f g : Nat → Bool), (∀ i < m, f i = g i) → toMask m f = toMask m g := by
        intro m f g h
        induction m with
        | zero => rfl
        | succ r ihr =>
          simp only [toMask, h r (by omega)]
          rw [ihr (fun i hi => h i (by omega))]
      apply hgen k
      intro i hi
      simp only [bitAt]
      have hpow_eq : 2 ^ k = (2 * 2 ^ (k - 1 - i)) * 2 ^ i := by
        have hk_eq : k = (k - 1 - i) + 1 + i := by omega
        conv => lhs; rw [hk_eq]
        rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
      have hpos_i : 2 ^ i > 0 := Nat.pow_pos (by omega)
      have hx_split : x = x % 2 ^ k + (x / 2 ^ k) * 2 ^ k := by
        have hdm := Nat.div_add_mod x (2 ^ k)
        have hcomm : 2 ^ k * (x / 2 ^ k) = (x / 2 ^ k) * 2 ^ k := Nat.mul_comm _ _
        omega
      conv => lhs; rw [hx_split]
      have hrew : (x / 2 ^ k) * 2 ^ k = ((x / 2 ^ k) * (2 * 2 ^ (k - 1 - i))) * 2 ^ i := by
        rw [hpow_eq]; ac_rfl
      rw [hrew, Nat.add_mul_div_right _ _ hpos_i]
      have hmod2 : (x % 2 ^ k / 2 ^ i + x / 2 ^ k * (2 * 2 ^ (k - 1 - i))) % 2 = (x % 2 ^ k / 2 ^ i) % 2 := by
        have : x / 2 ^ k * (2 * 2 ^ (k - 1 - i)) = 2 * (x / 2 ^ k * 2 ^ (k - 1 - i)) := by ac_rfl
        rw [this]; omega
      rw [hmod2]
    rw [hcongr, ih (x % 2 ^ k) hmod_lt]
    have hdiv_mod := Nat.div_add_mod x (2 ^ k)
    have h01 : x / 2 ^ k = 0 ∨ x / 2 ^ k = 1 := by
      cases hq : x / 2 ^ k with
      | zero => exact Or.inl rfl
      | succ m =>
        cases m with
        | zero => exact Or.inr rfl
        | succ _ => rw [hq] at hdiv_le; omega
    rcases h01 with h0 | h1
    · simp only [bitAt, h0, Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero]
      rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv_mod; exact hdiv_mod
    · simp only [bitAt, h1, Nat.mod_self, beq_self_eq_true, ↓reduceIte]
      rw [h1, Nat.mul_one] at hdiv_mod; omega

def packDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * packDigits B ds

def unpackDigits (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, x => (x % B) :: unpackDigits B len (x / B)

theorem unpackDigits_length (B len x : Nat) : (unpackDigits B len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ l ih => simp [unpackDigits, ih]

theorem unpackDigits_lt (B : Nat) (hB : B ≥ 1) :
    ∀ (len x : Nat), ∀ d ∈ unpackDigits B len x, d < B := by
  intro len
  induction len with
  | zero => intro _ _ hm; cases hm
  | succ l ih =>
    intro x d hm
    simp only [unpackDigits, List.mem_cons] at hm
    rcases hm with rfl | hr
    · exact Nat.mod_lt x (by omega)
    · exact ih (x / B) d hr

theorem packDigits_lt (B : Nat) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < B) → packDigits B ds < B ^ ds.length := by
  intro ds
  induction ds with
  | nil => intro _; simp [packDigits]
  | cons d rest ih =>
    intro h
    have hd : d < B := h d List.mem_cons_self
    have hr : packDigits B rest < B ^ rest.length := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    simp only [packDigits, List.length_cons, Nat.pow_succ]
    have hmul : B * packDigits B rest + B ≤ B * B ^ rest.length := by
      have h1 : packDigits B rest + 1 ≤ B ^ rest.length := by omega
      have h2 := Nat.mul_le_mul_left B h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact h2
    have hcomm : B ^ rest.length * B = B * B ^ rest.length := Nat.mul_comm _ _
    omega

theorem unpackDigits_packDigits (B : Nat) (hB : B ≥ 1) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < B) →
      unpackDigits B ds.length (packDigits B ds) = ds := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d rest ih =>
    intro h
    have hd : d < B := h d List.mem_cons_self
    simp only [List.length_cons, packDigits, unpackDigits]
    have hmod : (d + B * packDigits B rest) % B = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdiv : (d + B * packDigits B rest) / B = packDigits B rest := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hmod, hdiv, ih (fun x hx => h x (List.mem_cons_of_mem d hx))]

theorem packDigits_unpackDigits (B : Nat) (_hB : B ≥ 1) :
    ∀ (len x : Nat), x < B ^ len → packDigits B (unpackDigits B len x) = x := by
  intro len
  induction len with
  | zero => intro x hx; simp only [Nat.pow_zero] at hx; simp [unpackDigits, packDigits]; omega
  | succ l ih =>
    intro x hx
    simp only [unpackDigits, packDigits]
    have hdiv_lt : x / B < B ^ l := by
      rw [Nat.pow_succ] at hx
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    rw [ih (x / B) hdiv_lt]
    have hdm := Nat.div_add_mod x B
    omega

def padList (len : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (len - xs.length) 0

theorem padList_length (len : Nat) (xs : List Nat) (hle : xs.length ≤ len) :
    (padList len xs).length = len := by
  simp [padList]; omega

theorem padList_lt (B len : Nat) (hB : B ≥ 1) (xs : List Nat) (h : ∀ x ∈ xs, x < B) :
    ∀ x ∈ padList len xs, x < B := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact h x h1
  · have := List.eq_of_mem_replicate h2; omega

theorem packPair_lt (A B a b : Nat) (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem nodup_subset_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro B hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (B.erase a) hrest hsub'
    have herase : (B.erase a).length = B.length - 1 := List.length_erase_of_mem haB
    have hBpos : B.length ≥ 1 := by cases B with | nil => cases haB | cons _ _ => simp
    simp only [List.length_cons]; omega

/-- **Finite Pigeonhole (`injective_lt_le`):**
    Any function `f : Nat → Nat` mapping `{0 .. A - 1}` injectively into `{0 .. B - 1}` forces `A ≤ B`! -/
theorem injective_lt_le (A B : Nat) (f : Nat → Nat)
    (hbound : ∀ x < A, f x < B)
    (hinj : ∀ x < A, ∀ y < A, f x = f y → x = y) :
    A ≤ B := by
  have hmap_nd : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < A) → (L.map f).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons a rest ih =>
      intro hnd hlt
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      refine List.nodup_cons.mpr ⟨?_, ih hrest (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
      have heq := hinj b (hlt b (List.mem_cons_of_mem a hb)) a (hlt a List.mem_cons_self) hfb
      subst heq; exact ha hb
  have hnd := hmap_nd (List.range A) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hsub : ∀ y ∈ (List.range A).map f, y ∈ List.range B := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_range.mpr (hbound x (List.mem_range.mp hx))
  have hle := nodup_subset_length_le _ _ hnd hsub
  rw [List.length_map, List.length_range, List.length_range] at hle
  exact hle

/-- **Pure-`Nat` Bernoulli Doubling (`bernoulli_nat_double`):**
    For EVERY `b ≥ 1`, `(b + 1) ^ b ≥ 2 * b ^ b`! -/
theorem bernoulli_nat_double (b : Nat) (hb : b ≥ 1) : (b + 1) ^ b ≥ 2 * b ^ b := by
  have hlin : ∀ r : Nat, (b + 1) ^ r * b ≥ b ^ r * (b + r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : (b + 1) ^ r * (b + 1) * b = (b + 1) * ((b + 1) ^ r * b) := by ac_rfl
      rw [h1]
      have h2 : (b + 1) * (b ^ r * (b + r)) ≤ (b + 1) * ((b + 1) ^ r * b) :=
        Nat.mul_le_mul_left (b + 1) ih
      have h3 : b ^ r * b * (b + (r + 1)) ≤ (b + 1) * (b ^ r * (b + r)) := by
        have hexp : (b + 1) * (b ^ r * (b + r)) = b ^ r * (b * b + b * r + b + r) := by
          have hsub : (b + 1) * (b + r) = b * b + b * r + b + r := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
          calc (b + 1) * (b ^ r * (b + r)) = b ^ r * ((b + 1) * (b + r)) := by ac_rfl
            _ = b ^ r * (b * b + b * r + b + r) := by rw [hsub]
        have hlhs : b ^ r * b * (b + (r + 1)) = b ^ r * (b * b + b * r + b) := by
          have hsub : b * (b + (r + 1)) = b * b + b * r + b := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          calc b ^ r * b * (b + (r + 1)) = b ^ r * (b * (b + (r + 1))) := by ac_rfl
            _ = b ^ r * (b * b + b * r + b) := by rw [hsub]
        rw [hexp, hlhs]
        exact Nat.mul_le_mul_left (b ^ r) (by omega)
      omega
  have hb_step := hlin b
  have hrew : b ^ b * (b + b) = (2 * b ^ b) * b := by
    have : b + b = 2 * b := by omega
    rw [this]; ac_rfl
  rw [hrew] at hb_step
  exact Nat.le_of_mul_le_mul_right hb_step (by omega)

/-- For ANY `a > b ≥ 1` and ANY `m : Nat`, there exists `T ≥ 1` with `2 ^ m * b ^ T < a ^ T`! -/
theorem exists_exp_dominance (a b m : Nat) (hb : b ≥ 1) (hgt : b < a) :
    ∃ T : Nat, T ≥ 1 ∧ 2 ^ m * b ^ T < a ^ T := by
  let T := b * (m + 1)
  have hT1 : T ≥ 1 := by
    have : b * 1 ≤ b * (m + 1) := Nat.mul_le_mul_left b (by omega)
    omega
  have hbase : 2 * b ^ b ≤ a ^ b := by
    have h1 := bernoulli_nat_double b hb
    have h2 : (b + 1) ^ b ≤ a ^ b := Nat.pow_le_pow_left (by omega) b
    omega
  have hpow : (2 * b ^ b) ^ (m + 1) ≤ (a ^ b) ^ (m + 1) := Nat.pow_le_pow_left hbase (m + 1)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hpos : b ^ T > 0 := Nat.pow_pos (by omega)
  have hstrict : 2 ^ m * b ^ T < 2 ^ (m + 1) * b ^ T := by
    have h2lt : 2 ^ m < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; have : 2 ^ m > 0 := Nat.pow_pos (by omega); omega
    exact Nat.mul_lt_mul_of_pos_right h2lt hpos
  exact ⟨T, hT1, Nat.lt_of_lt_of_le hstrict hpow⟩

/-! ## Section 2: Uniform `k`-CNF Semantics & Reversible Clause Resampling -/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (α : Nat → Bool) (ℓ : Lit) : Bool := (α ℓ.1 == ℓ.2)
def evalClause (α : Nat → Bool) (C : Clause) : Bool := C.any (evalLit α)
def evalCNF (α : Nat → Bool) (F : CNF) : Bool := F.all (evalClause α)

theorem evalClause_congr (α β : Nat → Bool) (C : Clause)
    (h : ∀ u ∈ C, α u.1 = β u.1) : evalClause α C = evalClause β C := by
  induction C with
  | nil => rfl
  | cons u rest ih =>
    simp only [evalClause, List.any_cons, evalLit]
    rw [h u List.mem_cons_self]
    have hr := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [evalClause] at hr; rw [hr]

theorem evalCNF_congr (α β : Nat → Bool) (F : CNF)
    (h : ∀ C ∈ F, ∀ u ∈ C, α u.1 = β u.1) : evalCNF α F = evalCNF β F := by
  induction F with
  | nil => rfl
  | cons C rest ih =>
    simp only [evalCNF, List.all_cons]
    rw [evalClause_congr α β C (h C List.mem_cons_self)]
    have hr := ih (fun D hD => h D (List.mem_cons_of_mem C hD))
    simp only [evalCNF] at hr; rw [hr]

def setVar (α : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun x => if x == v then b else α x

/-- Overwrite the variables of `C` with the low bits of `c` (LSB first along `C`). -/
def resampleClause (α : Nat → Bool) : Clause → Nat → (Nat → Bool)
  | [], _ => α
  | u :: rest, c => resampleClause (setVar α u.1 (c % 2 == 1)) rest (c / 2)

/-- Read the truth values of `α` on the variables of `C` as a `Nat < 2 ^ C.length`. -/
def readClauseBits (α : Nat → Bool) : Clause → Nat
  | [] => 0
  | u :: rest => (if α u.1 then 1 else 0) + 2 * readClauseBits α rest

/-- Overwrite the variables of `C` with the UNIQUE assignment that falsifies `C` (`α u.1 := !u.2`). -/
def falsifyClause (α : Nat → Bool) : Clause → (Nat → Bool)
  | [] => α
  | u :: rest => falsifyClause (setVar α u.1 (!u.2)) rest

theorem resampleClause_outside (α : Nat → Bool) :
    ∀ (C : Clause) (c x : Nat), x ∉ C.map Prod.fst → resampleClause α C c x = α x := by
  intro C
  induction C generalizing α with
  | nil => intro _ _ _; rfl
  | cons u rest ih =>
    intro c x hnot
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [resampleClause]
    rw [ih (setVar α u.1 (c % 2 == 1)) (c / 2) x hnot.2]
    simp [setVar, hnot.1]

theorem falsifyClause_outside (α : Nat → Bool) :
    ∀ (C : Clause) (x : Nat), x ∉ C.map Prod.fst → falsifyClause α C x = α x := by
  intro C
  induction C generalizing α with
  | nil => intro _ _; rfl
  | cons u rest ih =>
    intro x hnot
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [falsifyClause]
    rw [ih (setVar α u.1 (!u.2)) x hnot.2]
    simp [setVar, hnot.1]

/-- **Exact Coin Recovery (`readClauseBits_resampleClause`):**
    If `C` has distinct variables and `c < 2 ^ C.length`, reading `C` after `resampleClause α C c`
    recovers the EXACT coin block `c`! -/
theorem readClauseBits_resampleClause :
    ∀ (C : Clause) (α : Nat → Bool) (c : Nat),
      (C.map Prod.fst).Nodup → c < 2 ^ C.length →
      readClauseBits (resampleClause α C c) C = c := by
  intro C
  induction C with
  | nil => intro _ c _ hc; simp at hc; simp [readClauseBits]; omega
  | cons u rest ih =>
    intro α c hnd hc
    rcases List.nodup_cons.mp hnd with ⟨hu, hrest⟩
    simp only [resampleClause, readClauseBits]
    have hhead : resampleClause (setVar α u.1 (c % 2 == 1)) rest (c / 2) u.1 = (c % 2 == 1) := by
      rw [resampleClause_outside _ rest (c / 2) u.1 hu]
      simp [setVar]
    simp only [hhead]
    have hdiv_lt : c / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ] at hc
      omega
    rw [ih (setVar α u.1 (c % 2 == 1)) (c / 2) hrest hdiv_lt]
    by_cases hodd : c % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]; omega
    · have h0 : c % 2 = 0 := by omega
      simp only [h0, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte]; omega

/-- **Exact Assignment Rewind (`falsifyClause_resampleClause`):**
    If `C` is falsified by `α` (`evalClause α C = false`) and has distinct variables, then
    `falsifyClause (resampleClause α C c) C` restores `α` POINTWISE on ALL variables `x : Nat`! -/
theorem falsifyClause_resampleClause :
    ∀ (C : Clause) (α : Nat → Bool) (c x : Nat),
      (C.map Prod.fst).Nodup → evalClause α C = false →
      falsifyClause (resampleClause α C c) C x = α x := by
  intro C
  induction C with
  | nil => intro _ _ _ _ _; rfl
  | cons u rest ih =>
    intro α c x hnd hfalse
    rcases List.nodup_cons.mp hnd with ⟨hu, hrest⟩
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hfalse
    rcases hfalse with ⟨hu_f, hrest_f⟩
    have hαu : α u.1 = !u.2 := by
      simp only [evalLit] at hu_f
      cases hval : α u.1 <;> cases hp : u.2 <;> simp [hval, hp] at hu_f ⊢
    -- First show `resampleClause (setVar α u.1 b) rest (c/2)` agrees with `resampleClause α rest (c/2)` on `x ≠ u.1`!
    by_cases hxu : x = u.1
    · subst hxu
      simp only [falsifyClause]
      rw [falsifyClause_outside _ rest u.1 hu]
      simp [setVar, hαu]
    · simp only [falsifyClause, resampleClause]
      -- On `rest` (not containing `u.1`), `setVar _ u.1 _` commutes with `resampleClause`/`falsifyClause`!
      have hcomm : ∀ (D : Clause) (β1 β2 : Nat → Bool) (y : Nat),
          (∀ z, z ≠ u.1 → β1 z = β2 z) → y ≠ u.1 →
          falsifyClause β1 D y = falsifyClause β2 D y := by
        intro D
        induction D with
        | nil => intro _ _ y heq hne; exact heq y hne
        | cons v ds ihd =>
          intro β1 β2 y heq hne
          simp only [falsifyClause]
          apply ihd _ _ y (fun z hz => by
            simp only [setVar]
            by_cases hzv : z = v.1
            · simp [hzv]
            · simp [hzv, heq z hz]) hne
      have hres_comm : ∀ (D : Clause) (β1 β2 : Nat → Bool) (d y : Nat),
          (∀ z, z ≠ u.1 → β1 z = β2 z) → y ≠ u.1 →
          resampleClause β1 D d y = resampleClause β2 D d y := by
        intro D
        induction D with
        | nil => intro _ _ _ y heq hne; exact heq y hne
        | cons v ds ihd =>
          intro β1 β2 d y heq hne
          simp only [resampleClause]
          apply ihd _ _ (d / 2) y (fun z hz => by
            simp only [setVar]
            by_cases hzv : z = v.1
            · simp [hzv]
            · simp [hzv, heq z hz]) hne
      have h1 : falsifyClause (setVar (resampleClause (setVar α u.1 (c % 2 == 1)) rest (c / 2)) u.1 (!u.2)) rest x =
                falsifyClause (resampleClause α rest (c / 2)) rest x := by
        apply hcomm rest _ _ x (fun z hz => by
          simp only [setVar, beq_iff_eq, hz, ↓reduceIte]
          exact hres_comm rest (setVar α u.1 (c % 2 == 1)) α (c / 2) z (fun w hw => by simp [setVar, hw]) hz) hxu
      rw [h1]
      exact ih α (c / 2) x hrest hrest_f

/-- Two clauses share a variable iff some literal of `C1` has its variable in `C2.map Prod.fst`. -/
def sharesVar (C1 C2 : Clause) : Bool :=
  C1.any (fun u => decide (u.1 ∈ C2.map Prod.fst))

theorem evalClause_resampleClause_disjoint (α : Nat → Bool) (C D : Clause) (c : Nat)
    (hdisj : sharesVar C D = false) :
    evalClause (resampleClause α C c) D = evalClause α D := by
  apply evalClause_congr
  intro v hv
  apply resampleClause_outside
  intro hm
  rcases List.mem_map.mp hm with ⟨u, huC, huv⟩
  have htrue : sharesVar C D = true := by
    simp only [sharesVar, List.any_eq_true, decide_eq_true_eq]
    exact ⟨u, huC, List.mem_map.mpr ⟨v, hv, huv.symm⟩⟩
  rw [hdisj] at htrue; cases htrue

theorem sharesVar_self_of_pos (C : Clause) (hpos : C.length ≥ 1) : sharesVar C C = true := by
  cases C with
  | nil => simp at hpos
  | cons u rest =>
    simp only [sharesVar, List.any_cons, List.map_cons, List.mem_cons, true_or, decide_true, Bool.true_or]

theorem sharesVar_symm (C1 C2 : Clause) : sharesVar C1 C2 = sharesVar C2 C1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [sharesVar, List.any_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨u, hu1, v, hv2, huv⟩; exact ⟨v, hv2, u, hu1, huv.symm⟩
  · rintro ⟨v, hv2, u, hu1, huv⟩; exact ⟨u, hu1, v, hv2, huv.symm⟩

/-! ## Section 3: Clause Neighborhoods, Iterative Moser–Tardos Algorithm & Stack Invariant -/

def clauseNbrs (F : CNF) (i : Nat) : List Nat :=
  (List.range F.length).filter (fun j => sharesVar (F.getD i []) (F.getD j []))

theorem mem_clauseNbrs_iff (F : CNF) (i j : Nat) :
    j ∈ clauseNbrs F i ↔ j < F.length ∧ sharesVar (F.getD i []) (F.getD j []) = true := by
  simp [clauseNbrs, List.mem_filter, List.mem_range]

/-- Find the first `(idx, j)` in `nbrs` where clause `F[j]` is violated under `α`. -/
def findViolatedNbrAux (F : CNF) (α : Nat → Bool) : Nat → List Nat → Option (Nat × Nat)
  | _, [] => none
  | idx, j :: rest =>
    if !(evalClause α (F.getD j [])) then some (idx, j)
    else findViolatedNbrAux F α (idx + 1) rest

def findViolatedNbr (F : CNF) (α : Nat → Bool) (i : Nat) : Option (Nat × Nat) :=
  findViolatedNbrAux F α 0 (clauseNbrs F i)

theorem findViolatedNbrAux_some (F : CNF) (α : Nat → Bool) :
    ∀ (L : List Nat) (base idx j : Nat),
      findViolatedNbrAux F α base L = some (idx, j) →
      idx ≥ base ∧ idx - base < L.length ∧ L.getD (idx - base) 0 = j ∧ evalClause α (F.getD j []) = false := by
  intro L
  induction L with
  | nil => intro _ _ _ h; cases h
  | cons a rest ih =>
    intro base idx j h
    simp only [findViolatedNbrAux] at h
    cases hev : evalClause α (F.getD a [])
    · simp only [hev, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, by simp, by simp, hev⟩
    · simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (base + 1) idx j h with ⟨hge, hlt, hget, hviol⟩
      refine ⟨by omega, by simp; omega, ?_, hviol⟩
      have hpos : idx - base = (idx - (base + 1)) + 1 := by omega
      rw [hpos]
      simpa using hget

theorem findViolatedNbrAux_none (F : CNF) (α : Nat → Bool) :
    ∀ (L : List Nat) (base : Nat),
      findViolatedNbrAux F α base L = none →
      ∀ j ∈ L, evalClause α (F.getD j []) = true := by
  intro L
  induction L with
  | nil => intro _ _ _ hm; cases hm
  | cons a rest ih =>
    intro base h j hm
    simp only [findViolatedNbrAux] at h
    cases hev : evalClause α (F.getD a [])
    · simp only [hev, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with rfl | hr
      · exact hev
      · exact ih (base + 1) h j hr

/-- State of the iterative Moser–Tardos algorithm with exact compression log buffers. -/
structure MoserState where
  α : Nat → Bool
  topIdx : Nat
  stack : List Nat
  remCoins : List Nat
  rootsRev : List Nat
  treeRev : List Nat
  nbrsRev : List Nat
  traceRev : List Nat

def initMoserState (α0 : Nat → Bool) (coins : List Nat) : MoserState :=
  ⟨α0, 0, [], coins, [], [], [], []⟩

/-- Single deterministic step of Moser–Tardos with lossless log emission. -/
def moserStep (F : CNF) (st : MoserState) : MoserState :=
  match st.remCoins with
  | [] => st
  | c :: cs =>
    match st.stack with
    | [] =>
      if st.topIdx < F.length then
        let q := st.topIdx
        if evalClause st.α (F.getD q []) then
          -- Skip satisfied root clause `q`
          { st with topIdx := q + 1 }
        else
          -- Root-Push violated clause `q` and resample `C_q` with coin `c`
          { st with
            α := resampleClause st.α (F.getD q []) c
            topIdx := q + 1
            stack := [q]
            remCoins := cs
            rootsRev := q :: st.rootsRev
            traceRev := q :: st.traceRev }
      else
        st
    | i :: rest =>
      match findViolatedNbr F st.α i with
      | some (idx, j) =>
        -- Child-Push violated neighbor `j = (clauseNbrs F i)[idx]` and resample `C_j` with coin `c`
        { st with
          α := resampleClause st.α (F.getD j []) c
          stack := j :: i :: rest
          remCoins := cs
          treeRev := 1 :: st.treeRev
          nbrsRev := idx :: st.nbrsRev
          traceRev := j :: st.traceRev }
      | none =>
        -- Pop `i` (all clauses in `N⁺(i)` are currently satisfied!)
        { st with
          stack := rest
          treeRev := 0 :: st.treeRev }

def moserRun (F : CNF) : Nat → MoserState → MoserState
  | 0, st => st
  | steps + 1, st => moserRun F steps (moserStep F st)

/-- Potential `2 * remCoins.length + stack.length + (F.length - topIdx)` strictly drops on every active step! -/
def moserPot (F : CNF) (st : MoserState) : Nat :=
  2 * st.remCoins.length + st.stack.length + (F.length - st.topIdx)

/-- **Core Moser–Tardos Stack Invariant (`StackInv`):**
    1. `topIdx ≤ F.length`,
    2. Every violated clause `j < topIdx` lies in `⋃_{u ∈ stack} N⁺(u)`,
    3. Every element of `stack` and `traceRev` is `< F.length`,
    4. `rootsRev` is strictly decreasing and all `< topIdx`,
    5. `treeRev` entries are `< 2`, `nbrsRev` entries are `< D`, and
       `treeRev.length + 2 * remCoins.length + stack.length ≤ 2 * T`?
       Even cleaner: `treeRev.length + stack.length + 2 * remCoins.length ≤ 2 * T`
       AND `nbrsRev.length + remCoins.length ≤ T`! -/
def StackInv (F : CNF) (D T : Nat) (st : MoserState) : Prop :=
  st.topIdx ≤ F.length ∧
  (∀ j < st.topIdx, evalClause st.α (F.getD j []) = false → ∃ u ∈ st.stack, j ∈ clauseNbrs F u) ∧
  (∀ u ∈ st.stack, u < F.length) ∧
  (∀ r ∈ st.rootsRev, r < st.topIdx) ∧
  st.rootsRev.Pairwise (· > ·) ∧
  (∀ b ∈ st.treeRev, b < 2) ∧
  (∀ idx ∈ st.nbrsRev, idx < D) ∧
  st.treeRev.length + st.stack.length + 2 * st.remCoins.length ≤ 2 * T ∧
  st.nbrsRev.length + st.remCoins.length ≤ T ∧
  st.traceRev.length + st.remCoins.length = T

theorem stackInv_init (F : CNF) (D : Nat) (α0 : Nat → Bool) (coins : List Nat) :
    StackInv F D coins.length (initMoserState α0 coins) := by
  dsimp only [StackInv, initMoserState]
  refine ⟨Nat.zero_le _, (fun j hj => by omega), (fun _ hm => by cases hm),
          (fun _ hm => by cases hm), List.Pairwise.nil, (fun _ hm => by cases hm),
          (fun _ hm => by cases hm), ?_, ?_, ?_⟩ <;> simp

theorem moserStep_preserves_stackInv (F : CNF) (k D T : Nat) (hk : k ≥ 1)
    (hFk : ∀ C ∈ F, C.length = k)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ D)
    (st : MoserState) (hinv : StackInv F D T st) :
    StackInv F D T (moserStep F st) := by
  rcases hinv with ⟨htop, hviol, hstk, hroots, hpw, htree, hnbrs, htlen, hnlen, htrlen⟩
  unfold moserStep
  cases hrc : st.remCoins with
  | nil => exact ⟨htop, hviol, hstk, hroots, hpw, htree, hnbrs, htlen, hnlen, htrlen⟩
  | cons c cs =>
    rw [hrc] at htlen hnlen htrlen
    simp only [List.length_cons] at htlen hnlen htrlen
    cases hst : st.stack with
    | nil =>
      rw [hst] at hviol hstk htlen
      by_cases hlt : st.topIdx < F.length
      · simp only [hlt, ↓reduceIte]
        cases hev : evalClause st.α (F.getD st.topIdx [])
        · -- Root-Push!
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [StackInv]
          refine ⟨by omega, ?_, ?_, ?_, ?_, htree, hnbrs, ?_, ?_, ?_⟩
          · intro j hj hvj
            refine ⟨st.topIdx, List.mem_cons_self, (mem_clauseNbrs_iff F st.topIdx j).mpr ⟨by omega, ?_⟩⟩
            by_cases hjq : j = st.topIdx
            · rw [hjq]
              have hmem : F.getD st.topIdx [] ∈ F := by
                have := List.getElem?_eq_getElem hlt
                simp [List.getD, this]
              exact sharesVar_self_of_pos _ (by rw [hFk _ hmem]; omega)
            · have hbefore : evalClause st.α (F.getD j []) = true := by
                cases hbj : evalClause st.α (F.getD j [])
                · rcases hviol j (by omega) hbj with ⟨u, hu, _⟩; cases hu
                · rfl
              cases hsh : sharesVar (F.getD st.topIdx []) (F.getD j [])
              · have hsame := evalClause_resampleClause_disjoint st.α (F.getD st.topIdx []) (F.getD j []) c hsh
                rw [hbefore] at hsame; rw [hsame] at hvj; cases hvj
              · rfl
          · intro u hu; simp at hu; subst hu; exact hlt
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hrr
            · omega
            · have := hroots r hrr; omega
          · exact List.pairwise_cons.mpr ⟨fun r hr => hroots r hr, hpw⟩
          · simp only [List.length_cons, List.length_nil] at htlen ⊢; omega
          · omega
          · simp only [List.length_cons]; omega
        · -- Skip!
          simp only [↓reduceIte]
          dsimp only [StackInv]
          refine ⟨by omega, ?_, (fun _ hm => by cases hm), ?_, hpw, htree, hnbrs, ?_, ?_, ?_⟩
          · intro j hj hvj
            by_cases hjq : j = st.topIdx
            · rw [hjq] at hvj; rw [hev] at hvj; cases hvj
            · exact hviol j (by omega) hvj
          · intro r hr; have := hroots r hr; omega
          · simp only [hrc, List.length_cons, List.length_nil] at htlen ⊢; omega
          · simp only [hrc, List.length_cons]; omega
          · simp only [hrc, List.length_cons]; omega
      · simp only [hlt, ↓reduceIte]
        dsimp only [StackInv]
        exact ⟨htop, (by rw [hst]; exact hviol), (by rw [hst]; exact hstk), hroots, hpw, htree, hnbrs,
               (by simp only [hrc, hst, List.length_cons, List.length_nil] at htlen ⊢; omega),
               (by simp only [hrc, List.length_cons] at hnlen ⊢; omega),
               (by simp only [hrc, List.length_cons] at htrlen ⊢; omega)⟩
    | cons i rest =>
      rw [hst] at hviol hstk htlen
      have hilt : i < F.length := hstk i List.mem_cons_self
      cases hfind : findViolatedNbr F st.α i with
      | none =>
        -- Pop `i`!
        have hall_sat : ∀ j ∈ clauseNbrs F i, evalClause st.α (F.getD j []) = true :=
          findViolatedNbrAux_none F st.α (clauseNbrs F i) 0 hfind
        simp only [hfind]
        dsimp only [StackInv]
        refine ⟨htop, ?_, (fun u hu => hstk u (List.mem_cons_of_mem i hu)), hroots, hpw, ?_, hnbrs, ?_, ?_, ?_⟩
        · intro j hj hvj
          rcases hviol j hj hvj with ⟨u, hu, hjnu⟩
          rcases List.mem_cons.mp hu with rfl | hur
          · rw [hall_sat j hjnu] at hvj; cases hvj
          · exact ⟨u, hur, hjnu⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hbr
          · omega
          · exact htree b hbr
        · simp only [List.length_cons] at htlen ⊢; omega
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      | some pair =>
        rcases pair with ⟨idx, j⟩
        rcases findViolatedNbrAux_some F st.α (clauseNbrs F i) 0 idx j hfind with ⟨_, hidx_lt, hgetj, _⟩
        simp only [Nat.sub_zero] at hidx_lt hgetj
        have hj_mem : j ∈ clauseNbrs F i := by
          rw [← hgetj]
          have := List.getElem?_eq_getElem hidx_lt
          simp [List.getD, this]
        have hjlt : j < F.length := ((mem_clauseNbrs_iff F i j).mp hj_mem).1
        have hidx_D : idx < D := Nat.lt_of_lt_of_le hidx_lt (hFD i hilt)
        simp only [hfind]
        dsimp only [StackInv]
        refine ⟨htop, ?_, ?_, hroots, hpw, ?_, ?_, ?_, ?_, ?_⟩
        · intro w hw hvw
          cases hbefore : evalClause st.α (F.getD w [])
          · rcases hviol w hw hbefore with ⟨u, hu, hwu⟩
            exact ⟨u, List.mem_cons_of_mem j hu, hwu⟩
          · refine ⟨j, List.mem_cons_self, (mem_clauseNbrs_iff F j w).mpr ⟨by omega, ?_⟩⟩
            cases hsh : sharesVar (F.getD j []) (F.getD w [])
            · have hsame := evalClause_resampleClause_disjoint st.α (F.getD j []) (F.getD w []) c hsh
              rw [hbefore] at hsame; rw [hsame] at hvw; cases hvw
            · rfl
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hur
          · exact hjlt
          · exact hstk u hur
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hbr
          · omega
          · exact htree b hbr
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hidx_D
          · exact hnbrs x hxr
        · simp only [List.length_cons] at htlen ⊢; omega
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

theorem moserRun_preserves_stackInv (F : CNF) (k D T : Nat) (hk : k ≥ 1)
    (hFk : ∀ C ∈ F, C.length = k)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ D) :
    ∀ (steps : Nat) (st : MoserState), StackInv F D T st → StackInv F D T (moserRun F steps st) := by
  intro steps
  induction steps with
  | zero => intro _ h; exact h
  | succ s ih => intro st h; exact ih (moserStep F st) (moserStep_preserves_stackInv F k D T hk hFk hFD st h)

theorem stackInv_sat_of_done (F : CNF) (D T : Nat) (st : MoserState)
    (hinv : StackInv F D T st) (hstk : st.stack = []) (htop : st.topIdx = F.length) :
    evalCNF st.α F = true := by
  apply List.all_eq_true.mpr
  intro C hC
  -- Extract index `j < F.length` with `F.getD j [] = C`!
  have hex : ∀ (L : CNF), C ∈ L → ∃ j < L.length, L.getD j [] = C := by
    intro L
    induction L with
    | nil => intro hm; cases hm
    | cons A rest ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hr
      · exact ⟨0, by simp, rfl⟩
      · rcases ih hr with ⟨j, hj, hget⟩
        exact ⟨j + 1, by simp; omega, by simpa using hget⟩
  rcases hex F hC with ⟨j, hj, hget⟩
  cases hev : evalClause st.α C
  · exfalso
    rw [← hget] at hev
    rcases hinv.2.1 j (by omega) hev with ⟨u, hu, _⟩
    rw [hstk] at hu; cases hu
  · rfl

/-- **Exact Coin Exhaustion under UNSAT (`moserRun_consumes_all_coins_of_unsat`):**
    If `F` is UNSAT, then running `moserRun` for `moserPot F st` steps consumes ALL remaining coins! -/
theorem moserRun_consumes_all_coins_of_unsat (F : CNF) (k D T : Nat) (hk : k ≥ 1)
    (hFk : ∀ C ∈ F, C.length = k)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ D)
    (hunsat : ∀ α : Nat → Bool, evalCNF α F = false) :
    ∀ (steps : Nat) (st : MoserState),
      StackInv F D T st → moserPot F st ≤ steps →
      (moserRun F steps st).remCoins = [] := by
  intro steps
  induction steps with
  | zero =>
    intro st _ hpot
    unfold moserPot at hpot
    cases hrc : st.remCoins with
    | nil => exact hrc
    | cons _ _ => rw [hrc] at hpot; simp at hpot; omega
  | succ s ih =>
    intro st hinv hpot
    cases hrc : st.remCoins with
    | nil =>
      have hfix : ∀ t (st' : MoserState), st'.remCoins = [] → (moserRun F t st').remCoins = [] := by
        intro t
        induction t with
        | zero => intro _ h; exact h
        | succ t' iht => intro st' h; exact iht (moserStep F st') (by unfold moserStep; rw [h]; exact h)
      exact hfix (s + 1) st hrc
    | cons c cs =>
      have hdrop : moserPot F (moserStep F st) < moserPot F st := by
        unfold moserStep moserPot
        rw [hrc]
        cases hst : st.stack with
        | nil =>
          by_cases hlt : st.topIdx < F.length
          · simp only [hlt, ↓reduceIte]
            cases evalClause st.α (F.getD st.topIdx []) <;> simp <;> omega
          · exfalso
            have htop_eq : st.topIdx = F.length := by have := hinv.1; omega
            have hsat := stackInv_sat_of_done F D T st hinv hst htop_eq
            rw [hunsat st.α] at hsat; cases hsat
        | cons i rest =>
          cases hfind : findViolatedNbr F st.α i <;> simp [hfind] <;> omega
      exact ih (moserStep F st) (moserStep_preserves_stackInv F k D T hk hFk hFD st hinv) (by omega)

/-! ## Section 4: Two-Phase Lossless Entropy-Compression Decoder (`replayLoop` + `rewindTrace`) -/

/-- Phase 1: Pure stack replay recovering the EXACT `T`-step clause trace from `(roots, tree, nbrs)` alone! -/
def replayLoop (F : CNF) :
    Nat → Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, _, _, traceRev => traceRev.reverse
  | fuel + 1, rem, stack, roots, tree, nbrs, traceRev =>
    match rem with
    | 0 => traceRev.reverse
    | rem' + 1 =>
      match stack with
      | [] =>
        match roots with
        | [] => traceRev.reverse
        | r :: rs => replayLoop F fuel rem' [r] rs tree nbrs (r :: traceRev)
      | i :: rest =>
        match tree with
        | [] => traceRev.reverse
        | 0 :: ts => replayLoop F fuel (rem' + 1) rest roots ts nbrs traceRev
        | _ :: ts =>
          match nbrs with
          | [] => traceRev.reverse
          | idx :: ns =>
            let j := (clauseNbrs F i).getD idx 0
            replayLoop F fuel rem' (j :: i :: rest) roots ts ns (j :: traceRev)

/-- Phase 2: Backward assignment & coin rewind along `traceRev`! -/
def rewindLoop (F : CNF) : (Nat → Bool) → List Nat → List Nat → (Nat → Bool) × List Nat
  | α, [], accCoins => (α, accCoins)
  | α, q :: rest, accCoins =>
    let C := F.getD q []
    let c := readClauseBits α C
    let αPrev := falsifyClause α C
    rewindLoop F αPrev rest (c :: accCoins)

/-- **Phase 1 Exactness (`replayLoop_matches_moserRun`):**
    If `moserRun F steps st` terminates with `remCoins = []`, then for ANY extra trailing padding
    `(padTree, padNbrs)` and sufficient `fuel`, `replayLoop` reproduces the EXACT `traceRev.reverse`! -/
theorem replayLoop_matches_moserRun (F : CNF) (padTree padNbrs : List Nat) :
    ∀ (steps : Nat) (st : MoserState) (fuel : Nat),
      (moserRun F steps st).remCoins = [] →
      let fin := moserRun F steps st
      ∃ rSuff tSuff nSuff : List Nat,
        fin.rootsRev = rSuff.reverse ++ st.rootsRev ∧
        fin.treeRev = tSuff.reverse ++ st.treeRev ∧
        fin.nbrsRev = nSuff.reverse ++ st.nbrsRev ∧
        (2 * st.remCoins.length + st.stack.length ≤ fuel →
          replayLoop F fuel st.remCoins.length st.stack rSuff (tSuff ++ padTree) (nSuff ++ padNbrs) st.traceRev =
          fin.traceRev.reverse) := by
  intro steps
  induction steps with
  | zero =>
    intro st fuel hdone
    refine ⟨[], [], [], rfl, rfl, rfl, ?_⟩
    intro _
    simp only [moserRun] at hdone ⊢
    rw [hdone]
    cases fuel <;> rfl
  | succ s ih =>
    intro st fuel hdone
    dsimp only [moserRun] at hdone ⊢
    have hdone' : (moserRun F s (moserStep F st)).remCoins = [] := hdone
    rcases ih (moserStep F st) (fuel - 1) hdone' with ⟨rSuff, tSuff, nSuff, hrEq, htEq, hnEq, hrep⟩
    cases hrc : st.remCoins with
    | nil =>
      have hst_eq : moserStep F st = st := by unfold moserStep; rw [hrc]
      rw [hst_eq] at hrEq htEq hnEq ⊢
      refine ⟨rSuff, tSuff, nSuff, hrEq, htEq, hnEq, ?_⟩
      intro _
      have hfix : ∀ t (st' : MoserState), st'.remCoins = [] → moserRun F t st' = st' := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t' iht => intro st' h; exact iht (moserStep F st') (by unfold moserStep; rw [h]; exact h) |>.trans (by unfold moserStep; rw [h])
      rw [hfix s st hrc]
      cases fuel <;> rfl
    | cons c cs =>
      cases hstk : st.stack with
      | nil =>
        by_cases hlt : st.topIdx < F.length
        · cases hev : evalClause st.α (F.getD st.topIdx [])
          · -- Root-Push!
            have hstep : moserStep F st =
                { st with
                  α := resampleClause st.α (F.getD st.topIdx []) c
                  topIdx := st.topIdx + 1
                  stack := [st.topIdx]
                  remCoins := cs
                  rootsRev := st.topIdx :: st.rootsRev
                  traceRev := st.topIdx :: st.traceRev } := by
              unfold moserStep; rw [hrc, hstk]; simp only [hlt, ↓reduceIte, hev, Bool.false_eq_true]
            rw [hstep] at hrEq htEq hnEq hrep ⊢
            refine ⟨st.topIdx :: rSuff, tSuff, nSuff, ?_, htEq, hnEq, ?_⟩
            · simpa [List.reverse_cons, List.append_assoc] using hrEq
            · intro hfuel
              cases fuel with
              | zero => simp at hfuel; omega
              | succ f' =>
                simp only [Nat.add_sub_cancel] at hrep
                have hfuel' : 2 * cs.length + 1 ≤ f' := by simp at hfuel; omega
                simpa [replayLoop] using hrep hfuel'
          · -- Skip!
            have hstep : moserStep F st = { st with topIdx := st.topIdx + 1 } := by
              unfold moserStep; rw [hrc, hstk]; simp only [hlt, ↓reduceIte, hev]
            rcases ih (moserStep F st) fuel hdone' with ⟨rS2, tS2, nS2, hr2, ht2, hn2, hrep2⟩
            rw [hstep] at hr2 ht2 hn2 hrep2 ⊢
            refine ⟨rS2, tS2, nS2, hr2, ht2, hn2, fun hfuel => ?_⟩
            have hfuel' : 2 * st.remCoins.length + st.stack.length ≤ fuel := by rw [hrc, hstk]; exact hfuel
            have hres := hrep2 hfuel'
            simpa [hrc, hstk] using hres
        · exfalso
          have hstep : moserStep F st = st := by unfold moserStep; rw [hrc, hstk]; simp [hlt]
          have hfix : ∀ t, moserRun F t st = st := by
            intro t; induction t with | zero => rfl | succ t' iht => rw [moserRun, hstep, iht]
          rw [hstep, hfix s, hrc] at hdone; cases hdone
      | cons i rest =>
        cases hfind : findViolatedNbr F st.α i with
        | none =>
          -- Pop!
          have hstep : moserStep F st = { st with stack := rest, treeRev := 0 :: st.treeRev } := by
            unfold moserStep; rw [hrc, hstk]; simp [hfind]
          rw [hstep] at hrEq htEq hnEq hrep ⊢
          refine ⟨rSuff, 0 :: tSuff, nSuff, hrEq, ?_, hnEq, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using htEq
          · intro hfuel
            cases fuel with
            | zero => simp at hfuel
            | succ f' =>
              simp only [Nat.add_sub_cancel] at hrep
              have hfuel' : 2 * st.remCoins.length + rest.length ≤ f' := by rw [hrc]; simp at hfuel ⊢; omega
              have hres := hrep hfuel'
              simp only [hrc, List.length_cons] at hres ⊢
              simpa [List.cons_append, replayLoop] using hres
        | some pair =>
          rcases pair with ⟨idx, j⟩
          have hgetj : (clauseNbrs F i).getD idx 0 = j := by
            have := (findViolatedNbrAux_some F st.α (clauseNbrs F i) 0 idx j hfind).2.2.1
            simpa using this
          have hstep : moserStep F st =
              { st with
                α := resampleClause st.α (F.getD j []) c
                stack := j :: i :: rest
                remCoins := cs
                treeRev := 1 :: st.treeRev
                nbrsRev := idx :: st.nbrsRev
                traceRev := j :: st.traceRev } := by
            unfold moserStep; rw [hrc, hstk]; simp [hfind]
          rw [hstep] at hrEq htEq hnEq hrep ⊢
          refine ⟨rSuff, 1 :: tSuff, idx :: nSuff, hrEq, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.append_assoc] using htEq
          · simpa [List.reverse_cons, List.append_assoc] using hnEq
          · intro hfuel
            cases fuel with
            | zero => simp at hfuel
            | succ f' =>
              simp only [Nat.add_sub_cancel] at hrep
              have hfuel' : 2 * cs.length + (j :: i :: rest).length ≤ f' := by simp only [List.length_cons] at hfuel ⊢; omega
              have hres := hrep hfuel'
              simp only [List.length_cons, List.cons_append, replayLoop, hgetj]
              exact hres

/-- **Phase 2 Exactness (`rewindLoop_matches_moserRun`):**
    If every clause of `F` has `k` distinct variables, and every coin in `st.remCoins` is `< 2 ^ k`,
    then running `rewindLoop` on the final state's `(α, traceRev)` recovers the EXACT starting
    `(α, remCoins)` pointwise! -/
theorem rewindLoop_matches_moserRun (F : CNF) (k : Nat)
    (hFk : ∀ C ∈ F, C.length = k ∧ (C.map Prod.fst).Nodup) :
    ∀ (steps : Nat) (st : MoserState),
      (∀ u ∈ st.stack, u < F.length) →
      (∀ c ∈ st.remCoins, c < 2 ^ k) →
      (moserRun F steps st).remCoins = [] →
      let fin := moserRun F steps st
      ∃ suffTrace : List Nat,
        fin.traceRev = suffTrace ++ st.traceRev ∧
        (∀ x, (rewindLoop F fin.α suffTrace []).1 x = st.α x) ∧
        (rewindLoop F fin.α suffTrace []).2 = st.remCoins := by
  intro steps
  induction steps with
  | zero =>
    intro st _ _ hdone
    refine ⟨[], rfl, fun _ => rfl, ?_⟩
    simp only [moserRun] at hdone
    exact hdone.symm
  | succ s ih =>
    intro st hstk hcoins hdone
    dsimp only [moserRun] at hdone ⊢
    cases hrc : st.remCoins with
    | nil =>
      have hfix : ∀ t (st' : MoserState), st'.remCoins = [] → moserRun F t st' = st' := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t' iht => intro st' h; exact iht (moserStep F st') (by unfold moserStep; rw [h]; exact h) |>.trans (by unfold moserStep; rw [h])
      have hst_eq : moserStep F st = st := by unfold moserStep; rw [hrc]
      have hfin : moserRun F s (moserStep F st) = st := by rw [hst_eq]; exact hfix s st hrc
      rw [hfin]
      exact ⟨[], rfl, fun _ => rfl, by simp [rewindLoop, hrc]⟩
    | cons c cs =>
      have hc_lt : c < 2 ^ k := hcoins c (by rw [hrc]; exact List.mem_cons_self)
      have hcs_lt : ∀ d ∈ cs, d < 2 ^ k := fun d hd => hcoins d (by rw [hrc]; exact List.mem_cons_of_mem c hd)
      cases hstk_eq : st.stack with
      | nil =>
        by_cases hlt : st.topIdx < F.length
        · cases hev : evalClause st.α (F.getD st.topIdx [])
          · -- Root-Push `q = st.topIdx`!
            have hstep : moserStep F st =
                { st with
                  α := resampleClause st.α (F.getD st.topIdx []) c
                  topIdx := st.topIdx + 1
                  stack := [st.topIdx]
                  remCoins := cs
                  rootsRev := st.topIdx :: st.rootsRev
                  traceRev := st.topIdx :: st.traceRev } := by
              unfold moserStep; rw [hrc, hstk_eq]; simp only [hlt, ↓reduceIte, hev, Bool.false_eq_true]
            have hstk' : ∀ u ∈ (moserStep F st).stack, u < F.length := by
              rw [hstep]; intro u hu; simp at hu; subst hu; exact hlt
            have hcs' : ∀ d ∈ (moserStep F st).remCoins, d < 2 ^ k := by rw [hstep]; exact hcs_lt
            rcases ih (moserStep F st) hstk' hcs' hdone with ⟨suff, htrEq, hαEq, hcEq⟩
            rw [hstep] at htrEq hαEq hcEq ⊢
            have hrew_app : ∀ (L : List Nat) (q : Nat) (β : Nat → Bool) (acc : List Nat),
                (rewindLoop F β (L ++ [q]) acc).1 = falsifyClause (rewindLoop F β L acc).1 (F.getD q []) ∧
                (rewindLoop F β (L ++ [q]) acc).2 = readClauseBits (rewindLoop F β L acc).1 (F.getD q []) :: (rewindLoop F β L acc).2 := by
              intro L q
              induction L with
              | nil => intro _ _; exact ⟨rfl, rfl⟩
              | cons a rest ihl => intro β acc; exact ihl _ _
            have hmemC : F.getD st.topIdx [] ∈ F := by
              have := List.getElem?_eq_getElem hlt; simp [List.getD, this]
            rcases hFk _ hmemC with ⟨hClen, hCnd⟩
            refine ⟨suff ++ [st.topIdx], by simpa [List.append_assoc] using htrEq, ?_, ?_⟩
            · intro x
              rw [(hrew_app suff st.topIdx _ []).1]
              have hcongr_fal : ∀ (D : Clause) (β1 β2 : Nat → Bool) (y : Nat),
                  (∀ z, β1 z = β2 z) → falsifyClause β1 D y = falsifyClause β2 D y := by
                intro D
                induction D with
                | nil => intro _ _ y h; exact h y
                | cons u ds ihd =>
                  intro β1 β2 y h
                  exact ihd _ _ y (fun z => by simp [setVar, h z])
              rw [hcongr_fal (F.getD st.topIdx []) _ (resampleClause st.α (F.getD st.topIdx []) c) x hαEq]
              exact falsifyClause_resampleClause _ st.α c x hCnd hev
            · rw [(hrew_app suff st.topIdx _ []).2]
              have hcongr_read : ∀ (D : Clause) (β1 β2 : Nat → Bool),
                  (∀ z, β1 z = β2 z) → readClauseBits β1 D = readClauseBits β2 D := by
                intro D
                induction D with
                | nil => intro _ _ _; rfl
                | cons u ds ihd =>
                  intro β1 β2 h; simp only [readClauseBits, h u.1, ihd β1 β2 h]
              rw [hcongr_read (F.getD st.topIdx []) _ (resampleClause st.α (F.getD st.topIdx []) c) hαEq]
              rw [readClauseBits_resampleClause _ st.α c hCnd (by rw [hClen]; exact hc_lt), hcEq]
          · -- Skip!
            have hstep : moserStep F st = { st with topIdx := st.topIdx + 1 } := by
              unfold moserStep; rw [hrc, hstk_eq]; simp only [hlt, ↓reduceIte, hev]
            have hstk' : ∀ u ∈ (moserStep F st).stack, u < F.length := by rw [hstep]; exact hstk
            have hcs' : ∀ d ∈ (moserStep F st).remCoins, d < 2 ^ k := by rw [hstep]; exact hcoins
            rcases ih (moserStep F st) hstk' hcs' hdone with ⟨suff, htrEq, hαEq, hcEq⟩
            rw [hstep] at htrEq hαEq hcEq ⊢
            exact ⟨suff, htrEq, hαEq, by rw [← hrc]; exact hcEq⟩
        · exfalso
          have hstep : moserStep F st = st := by unfold moserStep; rw [hrc, hstk_eq]; simp [hlt]
          have hfix : ∀ t, moserRun F t st = st := by
            intro t; induction t with | zero => rfl | succ t' iht => rw [moserRun, hstep, iht]
          rw [hstep, hfix s, hrc] at hdone; cases hdone
      | cons i rest =>
        cases hfind : findViolatedNbr F st.α i with
        | none =>
          -- Pop!
          have hstep : moserStep F st = { st with stack := rest, treeRev := 0 :: st.treeRev } := by
            unfold moserStep; rw [hrc, hstk_eq]; simp [hfind]
          have hstk' : ∀ u ∈ (moserStep F st).stack, u < F.length := by
            rw [hstep]; intro u hu; exact hstk u (by rw [hstk_eq]; exact List.mem_cons_of_mem i hu)
          have hcs' : ∀ d ∈ (moserStep F st).remCoins, d < 2 ^ k := by rw [hstep]; exact hcoins
          rcases ih (moserStep F st) hstk' hcs' hdone with ⟨suff, htrEq, hαEq, hcEq⟩
          rw [hstep] at htrEq hαEq hcEq ⊢
          exact ⟨suff, htrEq, hαEq, by rw [← hrc]; exact hcEq⟩
        | some pair =>
          rcases pair with ⟨idx, j⟩
          rcases findViolatedNbrAux_some F st.α (clauseNbrs F i) 0 idx j hfind with ⟨_, hidx_lt, hgetj, hviolj⟩
          simp only [Nat.sub_zero] at hidx_lt hgetj
          have hj_mem : j ∈ clauseNbrs F i := by
            rw [← hgetj]; have := List.getElem?_eq_getElem hidx_lt; simp [List.getD, this]
          have hjlt : j < F.length := ((mem_clauseNbrs_iff F i j).mp hj_mem).1
          have hstep : moserStep F st =
              { st with
                α := resampleClause st.α (F.getD j []) c
                stack := j :: i :: rest
                remCoins := cs
                treeRev := 1 :: st.treeRev
                nbrsRev := idx :: st.nbrsRev
                traceRev := j :: st.traceRev } := by
            unfold moserStep; rw [hrc, hstk_eq]; simp [hfind]
          have hstk' : ∀ u ∈ (moserStep F st).stack, u < F.length := by
            rw [hstep]; intro u hu
            rcases List.mem_cons.mp hu with rfl | hur
            · exact hjlt
            · exact hstk u (by rw [hstk_eq]; exact hur)
          have hcs' : ∀ d ∈ (moserStep F st).remCoins, d < 2 ^ k := by rw [hstep]; exact hcs_lt
          rcases ih (moserStep F st) hstk' hcs' hdone with ⟨suff, htrEq, hαEq, hcEq⟩
          rw [hstep] at htrEq hαEq hcEq ⊢
          have hrew_app : ∀ (L : List Nat) (q : Nat) (β : Nat → Bool) (acc : List Nat),
              (rewindLoop F β (L ++ [q]) acc).1 = falsifyClause (rewindLoop F β L acc).1 (F.getD q []) ∧
              (rewindLoop F β (L ++ [q]) acc).2 = readClauseBits (rewindLoop F β L acc).1 (F.getD q []) :: (rewindLoop F β L acc).2 := by
            intro L q
            induction L with
            | nil => intro _ _; exact ⟨rfl, rfl⟩
            | cons a rest' ihl => intro β acc; exact ihl _ _
          have hmemC : F.getD j [] ∈ F := by
            have := List.getElem?_eq_getElem hjlt; simp [List.getD, this]
          rcases hFk _ hmemC with ⟨hClen, hCnd⟩
          refine ⟨suff ++ [j], by simpa [List.append_assoc] using htrEq, ?_, ?_⟩
          · intro x
            rw [(hrew_app suff j _ []).1]
            have hcongr_fal : ∀ (D : Clause) (β1 β2 : Nat → Bool) (y : Nat),
                (∀ z, β1 z = β2 z) → falsifyClause β1 D y = falsifyClause β2 D y := by
              intro D
              induction D with
              | nil => intro _ _ y h; exact h y
              | cons u ds ihd => intro β1 β2 y h; exact ihd _ _ y (fun z => by simp [setVar, h z])
            rw [hcongr_fal (F.getD j []) _ (resampleClause st.α (F.getD j []) c) x hαEq]
            exact falsifyClause_resampleClause _ st.α c x hCnd hviolj
          · rw [(hrew_app suff j _ []).2]
            have hcongr_read : ∀ (D : Clause) (β1 β2 : Nat → Bool),
                (∀ z, β1 z = β2 z) → readClauseBits β1 D = readClauseBits β2 D := by
              intro D
              induction D with
              | nil => intro _ _ _; rfl
              | cons u ds ihd => intro β1 β2 h; simp only [readClauseBits, h u.1, ihd β1 β2 h]
            rw [hcongr_read (F.getD j []) _ (resampleClause st.α (F.getD j []) c) hαEq]
            rw [readClauseBits_resampleClause _ st.α c hCnd (by rw [hClen]; exact hc_lt), hcEq]

/-! ## Section 5: Complete Entropy-Compression Codec & Main LLL Theorem (`moser_tardos_lll_ksat`) -/

/-- Exact root-list recovery from `rootMask = toMask F.length (fun i => decide (i ∈ roots))`! -/
theorem filter_range_eq_of_strictly_increasing (m : Nat) :
    ∀ (R : List Nat), R.Pairwise (· < ·) → (∀ r ∈ R, r < m) →
      (List.range m).filter (fun i => decide (i ∈ R)) = R := by
  have haux : ∀ (n : Nat) (R : List Nat), R.Pairwise (· < ·) → (∀ r ∈ R, r < n) →
      (List.range n).filter (fun i => decide (i ∈ R)) = R := by
    intro n
    induction n with
    | zero =>
      intro R _ hlt
      cases R with
      | nil => rfl
      | cons a _ => have := hlt a List.mem_cons_self; omega
    | succ k ih =>
      intro R hpw hlt
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hk : k ∈ R
      · -- `k` is the LAST element of strictly increasing `R`!
        have hlast : ∃ P : List Nat, R = P ++ [k] := by
          clear ih
          induction R with
          | nil => cases hk
          | cons a rest ihr =>
            rcases List.pairwise_cons.mp hpw with ⟨ha, hrest⟩
            rcases List.mem_cons.mp hk with rfl | hkr
            · cases rest with
              | nil => exact ⟨[], rfl⟩
              | cons b _ =>
                have h1 := ha b List.mem_cons_self
                have h2 := hlt b (List.mem_cons_of_mem k List.mem_cons_self)
                omega
            · rcases ihr hrest (fun r hr => hlt r (List.mem_cons_of_mem a hr)) hkr with ⟨P, hP⟩
              exact ⟨a :: P, by simp [hP]⟩
        rcases hlast with ⟨P, rfl⟩
        have hP_lt : ∀ r ∈ P, r < k := by
          intro r hr
          have hpw_app : ∀ (A : List Nat), (A ++ [k]).Pairwise (· < ·) → ∀ a ∈ A, a < k := by
            intro A
            induction A with
            | nil => intro _ _ hm; cases hm
            | cons x xs ihx =>
              intro hp a ha
              rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
              rcases List.mem_cons.mp ha with rfl | hax
              · exact hx k (List.mem_append_right xs List.mem_cons_self)
              · exact ihx hxs a hax
          exact hpw_app P hpw r hr
        have hP_pw : P.Pairwise (· < ·) := by
          have hpw_drop : ∀ (A : List Nat), (A ++ [k]).Pairwise (· < ·) → A.Pairwise (· < ·) := by
            intro A
            induction A with
            | nil => intro _; exact List.Pairwise.nil
            | cons x xs ihx =>
              intro hp
              rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
              exact List.pairwise_cons.mpr ⟨fun y hy => hx y (List.mem_append_left [k] hy), ihx hxs⟩
          exact hpw_drop P hpw
        have hfilt_eq : (List.range k).filter (fun i => decide (i ∈ P ++ [k])) =
                        (List.range k).filter (fun i => decide (i ∈ P)) := by
          have hgen : ∀ L : List Nat, (∀ x ∈ L, x < k) →
              L.filter (fun i => decide (i ∈ P ++ [k])) = L.filter (fun i => decide (i ∈ P)) := by
            intro L
            induction L with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro hL
              have hx := hL x List.mem_cons_self
              have hiff : decide (x ∈ P ++ [k]) = decide (x ∈ P) := by
                apply Bool.eq_iff_iff.mpr
                simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
                constructor
                · rintro (h1 | rfl); exact h1; omega
                · intro h1; exact Or.inl h1
              simp only [List.filter_cons, hiff]
              rw [ihx (fun y hy => hL y (List.mem_cons_of_mem x hy))]
          exact hgen (List.range k) (fun x hx => List.mem_range.mp hx)
        simp only [hk, decide_true, ↓reduceIte]
        rw [hfilt_eq, ih P hP_pw hP_lt]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ih R hpw (fun r hr => by have := hlt r hr; have : r ≠ k := fun heq => hk (heq ▸ hr); omega)
  exact haux m

theorem reverse_pairwise_lt_of_gt :
    ∀ (L : List Nat), L.Pairwise (· > ·) → L.reverse.Pairwise (· < ·) := by
  intro L
  induction L with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
    intro hpw
    rcases List.pairwise_cons.mp hpw with ⟨ha, hrest⟩
    rw [List.reverse_cons]
    have hpair_app : ∀ (A : List Nat), A.Pairwise (· < ·) → (∀ x ∈ A, x < a) →
        (A ++ [a]).Pairwise (· < ·) := by
      intro A
      induction A with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons x xs ihx =>
        intro hp hlt
        rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ihx hxs (fun z hz => hlt z (List.mem_cons_of_mem x hz))⟩
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hx y hy1
        · simp at hy2; subst hy2; exact hlt x List.mem_cons_self
    exact hpair_app rest.reverse (ih hrest) (fun x hx => ha x (List.mem_reverse.mp hx))

/-- **Full Moser–Tardos Entropy-Compression Encoder `moserEncode`:**
    Maps `x < 2^n * (2^k)^T` to a single packed `Nat < 2^n * 2^m * (4 * D)^T`! -/
def moserEncode (F : CNF) (n k D T : Nat) (x : Nat) : Nat :=
  let initMask := x / (2 ^ k) ^ T
  let coinCode := x % (2 ^ k) ^ T
  let coins := unpackDigits (2 ^ k) T coinCode
  let fin := moserRun F (F.length + 2 * T) (initMoserState (bitAt initMask) coins)
  let finalMask := toMask n fin.α
  let rootMask := toMask F.length (fun i => decide (i ∈ fin.rootsRev))
  let treeCode := packDigits 2 (padList (2 * T) fin.treeRev.reverse)
  let nbrCode := packDigits D (padList T fin.nbrsRev.reverse)
  -- Pack `(finalMask, rootMask, treeCode, nbrCode)` into `< 2^n * 2^m * 4^T * D^T`!
  let logCode := ((rootMask * 4 ^ T + treeCode) * D ^ T) + nbrCode
  finalMask * (2 ^ F.length * (4 * D) ^ T) + logCode

/-- **Full Moser–Tardos Lossless Entropy-Compression Decoder `moserDecode`:** -/
def moserDecode (F : CNF) (n k D T : Nat) (code : Nat) : Nat :=
  let finalMask := code / (2 ^ F.length * (4 * D) ^ T)
  let logCode := code % (2 ^ F.length * (4 * D) ^ T)
  let nbrCode := logCode % D ^ T
  let rem1 := logCode / D ^ T
  let treeCode := rem1 % 4 ^ T
  let rootMask := rem1 / 4 ^ T
  let roots := (List.range F.length).filter (fun i => bitAt rootMask i)
  let tree := unpackDigits 2 (2 * T) treeCode
  let nbrs := unpackDigits D T nbrCode
  let trace := replayLoop F (2 * T) T [] roots tree nbrs []
  let (α0, coins) := rewindLoop F (bitAt finalMask) trace.reverse []
  let initMask := toMask n α0
  let coinCode := packDigits (2 ^ k) coins
  initMask * (2 ^ k) ^ T + coinCode

theorem four_pow_eq_two_pow_two_mul (T : Nat) : 4 ^ T = 2 ^ (2 * T) := by
  have h1 : 4 = 2 ^ 2 := rfl
  rw [h1, ← Nat.pow_mul]

/-- **EXACT LOSSLESS INJECTIVITY UNDER UNSAT (`moserEncode_bound_and_invertible`):**
    If `F` is an UNSAT uniform `k`-CNF (`k ≥ 1`, `|N⁺(i)| ≤ D`, `D ≥ 1`), then for EVERY `T`:
      1. `moserEncode F n k D T x < 2 ^ n * (2 ^ F.length * (4 * D) ^ T)`, AND
      2. `moserDecode F n k D T (moserEncode F n k D T x) = x` for EVERY `x < 2 ^ n * (2 ^ k) ^ T`! -/
theorem moserEncode_bound_and_invertible (F : CNF) (n k D T : Nat)
    (hk : k ≥ 1) (hD : D ≥ 1)
    (hF : ∀ C ∈ F, C.length = k ∧ (C.map Prod.fst).Nodup ∧ ∀ u ∈ C, u.1 < n)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ D)
    (hunsat : ∀ α : Nat → Bool, evalCNF α F = false)
    (x : Nat) (hx : x < 2 ^ n * (2 ^ k) ^ T) :
    moserEncode F n k D T x < 2 ^ n * (2 ^ F.length * (4 * D) ^ T) ∧
    moserDecode F n k D T (moserEncode F n k D T x) = x := by
  let M_in := (2 ^ k) ^ T
  have hMin_pos : M_in > 0 := Nat.pow_pos (Nat.pow_pos (by omega))
  let initMask := x / M_in
  let coinCode := x % M_in
  have hinit_lt : initMask < 2 ^ n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  have hcoin_lt : coinCode < M_in := Nat.mod_lt x hMin_pos
  let coins := unpackDigits (2 ^ k) T coinCode
  have hcoins_len : coins.length = T := unpackDigits_length (2 ^ k) T coinCode
  have hcoins_lt : ∀ c ∈ coins, c < 2 ^ k := unpackDigits_lt (2 ^ k) (Nat.pow_pos (by omega)) T coinCode
  let st0 := initMoserState (bitAt initMask) coins
  let fin := moserRun F (F.length + 2 * T) st0
  have hFk_len : ∀ C ∈ F, C.length = k := fun C hC => (hF C hC).1
  have hinv0 : StackInv F D T st0 := by rw [← hcoins_len]; exact stackInv_init F D (bitAt initMask) coins
  have hpot0 : moserPot F st0 ≤ F.length + 2 * T := by
    simp [moserPot, st0, initMoserState, hcoins_len]; omega
  have hfin_inv : StackInv F D T fin := moserRun_preserves_stackInv F k D T hk hFk_len hFD _ st0 hinv0
  have hfin_done : fin.remCoins = [] :=
    moserRun_consumes_all_coins_of_unsat F k D T hk hFk_len hFD hunsat (F.length + 2 * T) st0 hinv0 hpot0
  -- Exact bounds on the 4 packed fields!
  let finalMask := toMask n fin.α
  let rootMask := toMask F.length (fun i => decide (i ∈ fin.rootsRev))
  let treePad := padList (2 * T) fin.treeRev.reverse
  let nbrPad := padList T fin.nbrsRev.reverse
  let treeCode := packDigits 2 treePad
  let nbrCode := packDigits D nbrPad
  have hfinal_lt : finalMask < 2 ^ n := toMask_lt n fin.α
  have hroot_lt : rootMask < 2 ^ F.length := toMask_lt F.length _
  have htree_len_le : fin.treeRev.reverse.length ≤ 2 * T := by
    have := hfin_inv.2.2.2.2.2.2.2.1; simp at this ⊢; omega
  have hnbr_len_le : fin.nbrsRev.reverse.length ≤ T := by
    have := hfin_inv.2.2.2.2.2.2.2.2.1; simp at this ⊢; omega
  have htreePad_len : treePad.length = 2 * T := padList_length (2 * T) _ htree_len_le
  have hnbrPad_len : nbrPad.length = T := padList_length T _ hnbr_len_le
  have htreePad_lt : ∀ b ∈ treePad, b < 2 :=
    padList_lt 2 (2 * T) (by omega) _ (fun b hb => hfin_inv.2.2.2.2.2.1 b (List.mem_reverse.mp hb))
  have hnbrPad_lt : ∀ idx ∈ nbrPad, idx < D :=
    padList_lt D T hD _ (fun idx hidx => hfin_inv.2.2.2.2.2.2.1 idx (List.mem_reverse.mp hidx))
  have htree_lt : treeCode < 4 ^ T := by
    rw [four_pow_eq_two_pow_two_mul, ← htreePad_len]
    exact packDigits_lt 2 treePad htreePad_lt
  have hnbr_lt : nbrCode < D ^ T := by
    rw [← hnbrPad_len]
    exact packDigits_lt D nbrPad hnbrPad_lt
  have hrem1_lt : rootMask * 4 ^ T + treeCode < 2 ^ F.length * 4 ^ T :=
    packPair_lt (2 ^ F.length) (4 ^ T) rootMask treeCode hroot_lt htree_lt
  have hlog_lt : ((rootMask * 4 ^ T + treeCode) * D ^ T) + nbrCode < 2 ^ F.length * (4 * D) ^ T := by
    have h1 := packPair_lt (2 ^ F.length * 4 ^ T) (D ^ T) (rootMask * 4 ^ T + treeCode) nbrCode hrem1_lt hnbr_lt
    have hmul_eq : 2 ^ F.length * 4 ^ T * D ^ T = 2 ^ F.length * (4 * D) ^ T := by
      rw [Nat.mul_pow]; ac_rfl
    omega
  have hcode_lt : moserEncode F n k D T x < 2 ^ n * (2 ^ F.length * (4 * D) ^ T) :=
    packPair_lt (2 ^ n) (2 ^ F.length * (4 * D) ^ T) finalMask _ hfinal_lt hlog_lt
  refine ⟨hcode_lt, ?_⟩
  -- Now prove `moserDecode` unpacks every field identically and recovers `x`!
  have hlog_pos : 2 ^ F.length * (4 * D) ^ T > 0 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hDT_pos : D ^ T > 0 := Nat.pow_pos (by omega)
  have h4T_pos : 4 ^ T > 0 := Nat.pow_pos (by omega)
  let logCode := ((rootMask * 4 ^ T + treeCode) * D ^ T) + nbrCode
  have hcode_eq : moserEncode F n k D T x = finalMask * (2 ^ F.length * (4 * D) ^ T) + logCode := rfl
  have hunp_final : moserEncode F n k D T x / (2 ^ F.length * (4 * D) ^ T) = finalMask := by
    rw [hcode_eq, Nat.mul_comm finalMask _, Nat.mul_add_div hlog_pos, Nat.div_eq_of_lt hlog_lt, Nat.add_zero]
  have hunp_log : moserEncode F n k D T x % (2 ^ F.length * (4 * D) ^ T) = logCode := by
    rw [hcode_eq, Nat.mul_comm finalMask _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlog_lt]
  have hunp_nbr : logCode % D ^ T = nbrCode := by
    dsimp only [logCode]; rw [Nat.mul_comm _ (D ^ T), Nat.mul_add_mod, Nat.mod_eq_of_lt hnbr_lt]
  have hunp_rem1 : logCode / D ^ T = rootMask * 4 ^ T + treeCode := by
    dsimp only [logCode]; rw [Nat.mul_comm _ (D ^ T), Nat.mul_add_div hDT_pos, Nat.div_eq_of_lt hnbr_lt, Nat.add_zero]
  have hunp_tree : (rootMask * 4 ^ T + treeCode) % 4 ^ T = treeCode := by
    rw [Nat.mul_comm rootMask _, Nat.mul_add_mod, Nat.mod_eq_of_lt htree_lt]
  have hunp_root : (rootMask * 4 ^ T + treeCode) / 4 ^ T = rootMask := by
    rw [Nat.mul_comm rootMask _, Nat.mul_add_div h4T_pos, Nat.div_eq_of_lt htree_lt, Nat.add_zero]
  -- Exact list recovery for `roots`, `tree`, `nbrs`!
  have hroots_eq : (List.range F.length).filter (fun i => bitAt rootMask i) = fin.rootsRev.reverse := by
    have hcongr : (List.range F.length).filter (fun i => bitAt rootMask i) =
                  (List.range F.length).filter (fun i => decide (i ∈ fin.rootsRev.reverse)) := by
      have hgen : ∀ L : List Nat, (∀ i ∈ L, i < F.length) →
          L.filter (fun i => bitAt rootMask i) = L.filter (fun i => decide (i ∈ fin.rootsRev.reverse)) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hL
          have ha := hL a List.mem_cons_self
          have hbit : bitAt rootMask a = decide (a ∈ fin.rootsRev.reverse) := by
            rw [bitAt_toMask F.length _ a ha]
            apply Bool.eq_iff_iff.mpr
            simp [List.mem_reverse]
          simp only [List.filter_cons, hbit]
          rw [ih (fun y hy => hL y (List.mem_cons_of_mem a hy))]
      exact hgen (List.range F.length) (fun i hi => List.mem_range.mp hi)
    rw [hcongr]
    exact filter_range_eq_of_strictly_increasing F.length fin.rootsRev.reverse
      (reverse_pairwise_lt_of_gt fin.rootsRev hfin_inv.2.2.2.2.1)
      (fun r hr => Nat.lt_of_lt_of_le (hfin_inv.2.2.2.1 r (List.mem_reverse.mp hr)) hfin_inv.1)
  have htree_eq : unpackDigits 2 (2 * T) treeCode = treePad := by
    rw [← htreePad_len]; exact unpackDigits_packDigits 2 (by omega) treePad htreePad_lt
  have hnbr_eq : unpackDigits D T nbrCode = nbrPad := by
    rw [← hnbrPad_len]; exact unpackDigits_packDigits D hD nbrPad hnbrPad_lt
  -- Apply Phase 1 (`replayLoop_matches_moserRun`)!
  rcases replayLoop_matches_moserRun F
      (List.replicate (2 * T - fin.treeRev.reverse.length) 0)
      (List.replicate (T - fin.nbrsRev.reverse.length) 0)
      (F.length + 2 * T) st0 (2 * T) hfin_done with ⟨rS, tS, nS, hrS, htS, hnS, hrep⟩
  simp only [st0, initMoserState, List.append_nil] at hrS htS hnS hrep
  have hrS_eq : rS = fin.rootsRev.reverse := by
    change fin.rootsRev = rS.reverse at hrS; rw [hrS, List.reverse_reverse]
  have htS_eq : tS = fin.treeRev.reverse := by
    change fin.treeRev = tS.reverse at htS; rw [htS, List.reverse_reverse]
  have hnS_eq : nS = fin.nbrsRev.reverse := by
    change fin.nbrsRev = nS.reverse at hnS; rw [hnS, List.reverse_reverse]
  have htrace_eq : replayLoop F (2 * T) T [] fin.rootsRev.reverse treePad nbrPad [] = fin.traceRev.reverse := by
    rw [← hrS_eq]
    have h1 : treePad = tS ++ List.replicate (2 * T - fin.treeRev.reverse.length) 0 := by simp [treePad, padList, htS_eq]
    have h2 : nbrPad = nS ++ List.replicate (T - fin.nbrsRev.reverse.length) 0 := by simp [nbrPad, padList, hnS_eq]
    rw [h1, h2]
    have hrep' := hrep (by simp [hcoins_len])
    simpa [hcoins_len] using hrep'
  -- Apply Phase 2 (`rewindLoop_matches_moserRun`)!
  rcases rewindLoop_matches_moserRun F k (fun C hC => ⟨(hF C hC).1, (hF C hC).2.1⟩)
      (F.length + 2 * T) st0 (fun _ hm => by cases hm) hcoins_lt hfin_done with ⟨suff, hsuff, hαEq, hcEq⟩
  simp only [st0, initMoserState, List.append_nil] at hsuff hαEq hcEq
  -- Notice `bitAt finalMask` agrees with `fin.α` on all variables `< n`, and every clause in `F` uses variables `< n`!
  have hrew_congr : ∀ (L : List Nat) (β1 β2 : Nat → Bool) (acc : List Nat),
      (∀ z < n, β1 z = β2 z) →
      (∀ q ∈ L, ∀ u ∈ F.getD q [], u.1 < n) →
      (∀ z < n, (rewindLoop F β1 L acc).1 z = (rewindLoop F β2 L acc).1 z) ∧
      (rewindLoop F β1 L acc).2 = (rewindLoop F β2 L acc).2 := by
    intro L
    induction L with
    | nil => intro _ _ _ h _; exact ⟨h, rfl⟩
    | cons q rest ihl =>
      intro β1 β2 acc h hvars
      have hqvars : ∀ u ∈ F.getD q [], u.1 < n := hvars q List.mem_cons_self
      have hread : readClauseBits β1 (F.getD q []) = readClauseBits β2 (F.getD q []) := by
        have hgen : ∀ D : Clause, (∀ u ∈ D, u.1 < n) → readClauseBits β1 D = readClauseBits β2 D := by
          intro D
          induction D with
          | nil => intro _; rfl
          | cons u ds ihd =>
            intro hD; simp only [readClauseBits, h u.1 (hD u List.mem_cons_self), ihd (fun v hv => hD v (List.mem_cons_of_mem u hv))]
        exact hgen _ hqvars
      have hfal : ∀ z < n, falsifyClause β1 (F.getD q []) z = falsifyClause β2 (F.getD q []) z := by
        have hgen : ∀ (D : Clause) (g1 g2 : Nat → Bool), (∀ z < n, g1 z = g2 z) →
            ∀ z < n, falsifyClause g1 D z = falsifyClause g2 D z := by
          intro D
          induction D with
          | nil => intro _ _ hg z hz; exact hg z hz
          | cons u ds ihd =>
            intro g1 g2 hg z hz
            exact ihd _ _ (fun w hw => by
              simp only [setVar]
              by_cases hwu : w = u.1
              · simp [hwu]
              · simp [hwu, hg w hw]) z hz
        exact hgen _ β1 β2 h
      simp only [rewindLoop, hread]
      exact ihl _ _ _ hfal (fun r hr => hvars r (List.mem_cons_of_mem q hr))
  have hsuff_vars : ∀ q ∈ suff, ∀ u ∈ F.getD q [], u.1 < n := by
    intro q hq u hu
    by_cases hqlt : q < F.length
    · have hmem : F.getD q [] ∈ F := by have := List.getElem?_eq_getElem hqlt; simp [List.getD, this]
      exact (hF _ hmem).2.2 u hu
    · have hnil : F.getD q [] = [] := by
        have : F[q]? = none := List.getElem?_eq_none (by omega)
        simp [List.getD, this]
      rw [hnil] at hu; cases hu
  rcases hrew_congr suff (bitAt finalMask) fin.α [] (bitAt_toMask n fin.α) hsuff_vars with ⟨hα_fin, hc_fin⟩
  -- Unfold `moserDecode` and finish!
  dsimp only [moserDecode]
  rw [hunp_final, hunp_log, hunp_nbr, hunp_rem1, hunp_tree, hunp_root, hroots_eq, htree_eq, hnbr_eq, htrace_eq]
  change (let (α0, coins_1) := rewindLoop F (bitAt finalMask) fin.traceRev.reverse.reverse [];
          toMask n α0 * (2 ^ k) ^ T + packDigits (2 ^ k) coins_1) = x
  rw [List.reverse_reverse]
  change (let (α0, coins_1) := rewindLoop F (bitAt finalMask) fin.traceRev [];
          toMask n α0 * (2 ^ k) ^ T + packDigits (2 ^ k) coins_1) = x
  have hsuff' : fin.traceRev = suff := hsuff
  rw [hsuff']
  have hmask_eq : toMask n (rewindLoop F (bitAt finalMask) suff []).1 = initMask := by
    have hcongr_mask : ∀ (m : Nat) (f g : Nat → Bool), (∀ i < m, f i = g i) → toMask m f = toMask m g := by
      intro m f g h
      induction m with
      | zero => rfl
      | succ r ihr => simp only [toMask, h r (by omega)]; rw [ihr (fun i hi => h i (by omega))]
    rw [hcongr_mask n _ (bitAt initMask) (fun i hi => (hα_fin i hi).trans (hαEq i))]
    exact toMask_bitAt_eq n initMask hinit_lt
  have hcoins_eq : packDigits (2 ^ k) (rewindLoop F (bitAt finalMask) suff []).2 = coinCode := by
    have hcEq' : (rewindLoop F fin.α suff []).2 = coins := hcEq
    rw [hc_fin, hcEq']
    exact packDigits_unpackDigits (2 ^ k) (Nat.pow_pos (by omega)) T coinCode hcoin_lt
  rcases hpair : rewindLoop F (bitAt finalMask) suff [] with ⟨α0, cs0⟩
  rw [hpair] at hmask_eq hcoins_eq
  dsimp only at hmask_eq hcoins_eq ⊢
  rw [hmask_eq, hcoins_eq]
  dsimp only [initMask, coinCode, M_in]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x ((2 ^ k) ^ T)

/-- **MAIN THEOREM (`moser_tardos_lll_ksat` — Moser 2009 / Moser–Tardos 2010 Symmetric LLL for `k`-SAT):**
    For EVERY uniform `k`-CNF `F` (`k ≥ 1`, `n` variables, each clause having `k` distinct variables `< n`)
    whose inclusive clause-neighborhood sizes satisfy `(clauseNbrs F i).length ≤ D` with
      **`4 * D < 2 ^ k`**
    (equivalently `D ≤ 2 ^ (k - 2) - 1`, i.e., every clause shares variables with at most `2 ^ (k - 2) - 2`
    other clauses!):
    **`F` IS CONSTRUCTIVELY SATISFIABLE (`∃ α : Nat → Bool, evalCNF α F = true`)** — ZERO `Classical` axioms! -/
theorem moser_tardos_lll_ksat (F : CNF) (n k D : Nat) (hk : k ≥ 1) (hD : D ≥ 1)
    (hF : ∀ C ∈ F, C.length = k ∧ (C.map Prod.fst).Nodup ∧ ∀ u ∈ C, u.1 < n)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ D)
    (hlll : 4 * D < 2 ^ k) :
    ∃ α : Nat → Bool, evalCNF α F = true := by
  -- 100% Constructive extraction over the finite domain `List.range (2 ^ n)`!
  cases hsat : (List.range (2 ^ n)).any (fun a => evalCNF (bitAt a) F) with
  | true =>
    rcases List.any_eq_true.mp hsat with ⟨a, _, ha⟩
    exact ⟨bitAt a, ha⟩
  | false =>
    exfalso
    -- Every `a < 2^n` falsifies `F`, hence EVERY `α : Nat → Bool` falsifies `F`!
    have hunsat : ∀ α : Nat → Bool, evalCNF α F = false := by
      intro α
      let a := toMask n α
      have halt : a < 2 ^ n := toMask_lt n α
      have hbf : evalCNF (bitAt a) F = false := by
        cases hb : evalCNF (bitAt a) F
        · rfl
        · exfalso
          have ht : (List.range (2 ^ n)).any (fun x => evalCNF (bitAt x) F) = true :=
            List.any_eq_true.mpr ⟨a, List.mem_range.mpr halt, hb⟩
          rw [hsat] at ht; cases ht
      rw [← evalCNF_congr (bitAt a) α F (fun C hC u hu => bitAt_toMask n α u.1 ((hF C hC).2.2 u hu))]
      exact hbf
    -- Pick `T ≥ 1` where `2 ^ F.length * (4 * D) ^ T < (2 ^ k) ^ T`!
    rcases exists_exp_dominance (2 ^ k) (4 * D) F.length (by omega) hlll with ⟨T, _, hdom⟩
    -- Apply Pigeonhole Principle (`injective_lt_le`) to `moserEncode F n k D T`!
    have hle : 2 ^ n * (2 ^ k) ^ T ≤ 2 ^ n * (2 ^ F.length * (4 * D) ^ T) := by
      apply injective_lt_le _ _ (moserEncode F n k D T)
      · intro x hx
        exact (moserEncode_bound_and_invertible F n k D T hk hD hF hFD hunsat x hx).1
      · intro x hx y hy hxy
        have hxdec := (moserEncode_bound_and_invertible F n k D T hk hD hF hFD hunsat x hx).2
        have hydec := (moserEncode_bound_and_invertible F n k D T hk hD hF hFD hunsat y hy).2
        rw [← hxdec, hxy, hydec]
    have hcancel : (2 ^ k) ^ T ≤ 2 ^ F.length * (4 * D) ^ T :=
      Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by omega))
    omega

/-- **Concrete `4`-SAT Degree-`≤ 2` (Inclusive `D = 3`) & `k`-SAT (`k ≥ 3`) Corollaries:** -/
theorem moser_tardos_4sat_deg2_sat (F : CNF) (n : Nat)
    (hF : ∀ C ∈ F, C.length = 4 ∧ (C.map Prod.fst).Nodup ∧ ∀ u ∈ C, u.1 < n)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ 3) :
    ∃ α : Nat → Bool, evalCNF α F = true :=
  moser_tardos_lll_ksat F n 4 3 (by omega) (by omega) hF hFD (by decide)

theorem moser_tardos_ksat_two_pow_sub2 (F : CNF) (n k : Nat) (hk : k ≥ 3)
    (hF : ∀ C ∈ F, C.length = k ∧ (C.map Prod.fst).Nodup ∧ ∀ u ∈ C, u.1 < n)
    (hFD : ∀ i < F.length, (clauseNbrs F i).length ≤ 2 ^ (k - 2) - 1) :
    ∃ α : Nat → Bool, evalCNF α F = true := by
  have hD1 : 2 ^ (k - 2) - 1 ≥ 1 := by
    have hpow : 2 ^ 1 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlll : 4 * (2 ^ (k - 2) - 1) < 2 ^ k := by
    have hk_eq : k = (k - 2) + 2 := by omega
    conv => rhs; rw [hk_eq, Nat.pow_add]
    have hpos : 2 ^ (k - 2) ≥ 2 := by
      have : 2 ^ 1 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
    omega
  exact moser_tardos_lll_ksat F n k (2 ^ (k - 2) - 1) (by omega) hD1 hF hFD hlll

/-! ## Section 6: Concrete Kernel-Verified Witness (4-SAT Overlapping Formula + Live Codec Check!) -/

/-- Overlapping 3-clause 4-SAT formula on 7 variables where EVERY clause shares variables with all 3 clauses (`D = 3`):
    `C0 = (x0 ∨ ¬x1 ∨ x2 ∨ x3)`, `C1 = (¬x2 ∨ x3 ∨ x4 ∨ ¬x5)`, `C2 = (x0 ∨ ¬x4 ∨ x5 ∨ x6)`! -/
def sample4SAT : CNF :=
  [ [(0, true), (1, false), (2, true), (3, true)],
    [(2, false), (3, true), (4, true), (5, false)],
    [(0, true), (4, false), (5, true), (6, true)] ]

theorem sample4SAT_satisfiable_by_moser_tardos :
    ∃ α : Nat → Bool, evalCNF α sample4SAT = true := by
  apply moser_tardos_4sat_deg2_sat sample4SAT 7
  · intro C hC
    simp only [sample4SAT, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;> decide
  · intro i hi
    simp only [sample4SAT, List.length_cons, List.length_nil] at hi
    match i with
    | 0 | 1 | 2 => decide
    | _ + 3 => omega

end MoserTardosConstructiveLllKsat
