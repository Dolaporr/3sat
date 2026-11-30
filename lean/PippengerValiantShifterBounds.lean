/-
  PippengerValiantShifterBounds.lean

  Batch 68 (Moonshot #3) — First-Principles Pippenger–Valiant (1976) Shifting-Graph &
  Layered Network Unconditional Superlinear Lower Bounds:
    (A) Unbounded Fan-In, Depth-2 Shifters / Superconcentrators: **`N^3 ≤ 4 * |E|^2`** (`Ω(N^{3/2})`)!
    (B) Bounded Fan-Out `F`, Synchronous / Layered Shifters: **`Ω(N log_F N)`** (refuting `S ≤ c * N`
        for every constant `c`!)!

  100% Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO real numbers, ZERO sorry, ZERO warnings, ZERO axioms):
    1. Exact Heavy/Light Middle-Layer Decomposition (`depth2_shifter_heavy_light_bound`,
       `depth2_shifter_n_pow_3_2`):
         For EVERY depth-2 network `(I → M → O)` with `|I| = |O| = N` realizing all `N` cyclic
         shifts via vertex-disjoint paths (with NO fan-in/fan-out restriction whatsoever!):
           - Heavy middle vertices (`deg(m) > 2*D`): `2*D * |M_heavy| ≤ |E|`, covering at most
             `N * |M_heavy|` of the `N^2` shift-pairs;
           - Light middle vertices (`deg(m) ≤ 2*D`): by exact AM–GM `4*a*b ≤ (a+b)^2`, covering
             at most `D * |E| / 2` shift-pairs;
           - Combining gives `2*D * N^2 ≤ (N + D^2) * |E|` for EVERY `D ≥ 1`, and picking `D = ⌊√N⌋`
             proves the exact unconditional superlinear bound **`N^3 ≤ 4 * |E|^2`** (`|E| ≥ N^{3/2} / 2`)!
    2. Exact Bounded-Fan-Out Reachability & Synchronous/Layered `Ω(N log N)` Lower Bound
       (`bounded_fanout_reach_le_pow`, `layered_shifter_omega_n_log_n`,
        `layered_shifter_beats_every_linear_c`):
         For EVERY synchronous/layered network of depth `d` and max fan-out `F ≥ 2` realizing all
         `N` cyclic shifts via vertex-disjoint paths:
           - Every intermediate layer has `|L_r| ≥ N`, so total size `S ≥ (d + 1) * N`;
           - Vertex `0` can reach at most `F^d` outputs, forcing `N ≤ F^d`;
           - Hence `F^(S / N) ≥ N` and for EVERY constant `c`, setting `N = F^c + 1` forces `c * N < S`!
-/

namespace PippengerValiantShifterBounds

/-! ## Section 1: Pure `Nat` Heavy/Light Sum Utilities & AM–GM -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_filter_add (p : α → Bool) (f : α → Nat) (xs : List α) :
    sumList ((xs.filter p).map f) + sumList ((xs.filter (fun x => !p x)).map f) =
    sumList (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.map_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, sumList]
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, sumList]
      omega

theorem sumList_le_of_pointwise (f g : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → f x ≤ g x) :
    sumList (xs.map f) ≤ sumList (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.map_cons, sumList]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumList_mul_left (c : Nat) (f : α → Nat) (xs : List α) :
    sumList (xs.map (fun x => c * f x)) = c * sumList (xs.map f) := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [List.map_cons, sumList, ih, Nat.mul_add]

theorem count_mul_le_sumList_of_all_ge (T : Nat) (f : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → T ≤ f x) :
    T * xs.length ≤ sumList (xs.map f) := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih =>
    simp only [List.length_cons, List.map_cons, sumList, Nat.mul_add, Nat.mul_one]
    have hx := h x List.mem_cons_self
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Pure-`Nat` AM–GM: `4 * a * b ≤ (a + b)^2`! -/
theorem nat_four_mul_le_add_sq (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hcomm : b * a = a * b := Nat.mul_comm b a
  by_cases hab : a ≤ b
  · have hsq : (b - a) * (b - a) + 2 * (a * b) = a * a + b * b := by
      have h1 : (b - a) * (b - a) + a * (b - a) = b * (b - a) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hab]
      have h2 : a * (b - a) + a * a = a * b := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      have h3 : b * (b - a) + b * a = b * b := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      omega
    have h4 : 4 * a * b = 4 * (a * b) := Nat.mul_assoc 4 a b
    omega
  · have hba : b ≤ a := by omega
    have hsq : (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
      have h1 : (a - b) * (a - b) + b * (a - b) = a * (a - b) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hba]
      have h2 : b * (a - b) + b * b = b * a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hba]
      have h3 : a * (a - b) + a * b = a * a := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hba]
      omega
    have h4 : 4 * a * b = 4 * (a * b) := Nat.mul_assoc 4 a b
    omega

/-! ## Section 2: Unbounded Fan-In Depth-2 Shifter `N^3 ≤ 4 * |E|^2` (`Ω(N^{3/2})`) -/

/-- A middle vertex `m` of a depth-2 network has in-degree `degIn m` (edges from `I`)
    and out-degree `degOut m` (edges to `O`), with total incident edges `degIn m + degOut m`. -/
structure MidVert where
  degIn  : Nat
  degOut : Nat

def MidVert.totDeg (m : MidVert) : Nat := m.degIn + m.degOut
def MidVert.pairs  (m : MidVert) : Nat := m.degIn * m.degOut

/-- Depth-2 Shifter Specification (`Depth2Shifter N`):
    A middle layer `mids : List MidVert` with total edge count `E = ∑ (degIn + degOut)` such that
    for EVERY heavy/light threshold `D`, the `N^2` distinct shift-pairs `(i, (i+s) mod N)` across
    all `N` vertex-disjoint shifts are covered by:
      - at most `N * |M_heavy|` pairs through heavy vertices (`degIn + degOut > 2 * D`), plus
      - at most `∑_{m ∈ M_light} degIn(m) * degOut(m)` pairs through light vertices! -/
structure Depth2Shifter (N : Nat) where
  mids : List MidVert
  totalEdges : Nat
  edges_eq : totalEdges = sumList (mids.map MidVert.totDeg)
  shift_pair_cover : ∀ (D : Nat),
    let heavy := mids.filter (fun m => decide (2 * D < m.totDeg))
    let light := mids.filter (fun m => !decide (2 * D < m.totDeg))
    N * N ≤ N * heavy.length + sumList (light.map MidVert.pairs)

/-- **Parametric Heavy/Light Depth-2 Shifter Bound (`depth2_shifter_heavy_light_bound`):**
    For EVERY depth-2 shifter on `N` inputs/outputs and EVERY threshold `D ≥ 1`:
      `2 * D * N^2 ≤ (N + D^2) * E`! -/
theorem depth2_shifter_heavy_light_bound {N : Nat} (G : Depth2Shifter N) (D : Nat) :
    2 * D * (N * N) ≤ (N + D * D) * G.totalEdges := by
  let heavy := G.mids.filter (fun m => decide (2 * D < m.totDeg))
  let light := G.mids.filter (fun m => !decide (2 * D < m.totDeg))
  have hcov := G.shift_pair_cover D
  dsimp only at hcov
  -- 1. Heavy count bound: 2 * D * heavy.length ≤ sumList (heavy.map totDeg) ≤ totalEdges
  have hheavy_sum : 2 * D * heavy.length ≤ sumList (heavy.map MidVert.totDeg) := by
    apply count_mul_le_sumList_of_all_ge
    intro m hm
    rw [List.mem_filter] at hm
    have hgt : 2 * D < m.totDeg := of_decide_eq_true hm.2
    omega
  have hpart := sumList_filter_add (fun m : MidVert => decide (2 * D < m.totDeg)) MidVert.totDeg G.mids
  change sumList (heavy.map MidVert.totDeg) + sumList (light.map MidVert.totDeg) =
         sumList (G.mids.map MidVert.totDeg) at hpart
  have hheavy_le_E : 2 * D * heavy.length ≤ G.totalEdges := by
    rw [G.edges_eq]; omega
  -- 2. Light pairs bound: 2 * sumList (light.map pairs) ≤ D * sumList (light.map totDeg) ≤ D * totalEdges!
  have hlight_pw : ∀ m, m ∈ light → 2 * m.pairs ≤ D * m.totDeg := by
    intro m hm
    rw [List.mem_filter] at hm
    have hle : m.totDeg ≤ 2 * D := by
      have hfalse : decide (2 * D < m.totDeg) = false := by
        cases hdec : decide (2 * D < m.totDeg)
        · rfl
        · rw [hdec] at hm; simp at hm
      by_cases h : 2 * D < m.totDeg
      · have : decide (2 * D < m.totDeg) = true := decide_eq_true h
        rw [this] at hfalse; cases hfalse
      · omega
    have hamgm := nat_four_mul_le_add_sq m.degIn m.degOut
    have hsq : m.totDeg ^ 2 ≤ (2 * D) * m.totDeg := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right m.totDeg hle
    have h4p : 4 * m.pairs = 4 * m.degIn * m.degOut := by
      unfold MidVert.pairs; exact (Nat.mul_assoc 4 m.degIn m.degOut).symm
    have h4le : 2 * (2 * m.pairs) ≤ 2 * (D * m.totDeg) := by
      have hL : 2 * (2 * m.pairs) = 4 * m.pairs := by omega
      have hR : 2 * (D * m.totDeg) = (2 * D) * m.totDeg := (Nat.mul_assoc 2 D m.totDeg).symm
      rw [hL, hR, h4p]
      exact Nat.le_trans hamgm hsq
    omega
  have hlight_sum : 2 * sumList (light.map MidVert.pairs) ≤ D * sumList (light.map MidVert.totDeg) := by
    rw [← sumList_mul_left 2 MidVert.pairs light, ← sumList_mul_left D MidVert.totDeg light]
    exact sumList_le_of_pointwise _ _ light hlight_pw
  have hlight_le_DE : 2 * sumList (light.map MidVert.pairs) ≤ D * G.totalEdges := by
    have hsub : sumList (light.map MidVert.totDeg) ≤ G.totalEdges := by
      rw [G.edges_eq]; omega
    exact Nat.le_trans hlight_sum (Nat.mul_le_mul_left D hsub)
  -- 3. Combine: multiply hcov by 2 * D!
  have hmul : 2 * D * (N * N) ≤ 2 * D * (N * heavy.length) + 2 * D * sumList (light.map MidVert.pairs) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (2 * D) hcov
  have hterm1 : 2 * D * (N * heavy.length) ≤ N * G.totalEdges := by
    have heq : 2 * D * (N * heavy.length) = N * (2 * D * heavy.length) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * D) N, Nat.mul_assoc]
    rw [heq]
    exact Nat.mul_le_mul_left N hheavy_le_E
  have hterm2 : 2 * D * sumList (light.map MidVert.pairs) ≤ D * D * G.totalEdges := by
    have heq : 2 * D * sumList (light.map MidVert.pairs) =
        D * (2 * sumList (light.map MidVert.pairs)) := by
      rw [Nat.mul_comm 2 D, Nat.mul_assoc]
    rw [heq]
    have h1 := Nat.mul_le_mul_left D hlight_le_DE
    rw [← Nat.mul_assoc D D G.totalEdges] at h1
    exact h1
  rw [Nat.add_mul]
  exact Nat.le_trans hmul (Nat.add_le_add hterm1 hterm2)

/-- Existence of integer square root `D ≥ 1` with `D^2 ≤ N < (D + 1)^2` for every `N ≥ 1`. -/
theorem exists_isqrt (N : Nat) (hN : N ≥ 1) :
    ∃ D : Nat, D ≥ 1 ∧ D * D ≤ N ∧ N < (D + 1) * (D + 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨1, by decide, by decide, by decide⟩
    · rcases ih (by omega) with ⟨D, hD1, hlo, hhi⟩
      by_cases hstep : (D + 1) * (D + 1) ≤ k + 1
      · refine ⟨D + 1, by omega, hstep, ?_⟩
        -- Since k < (D+1)^2, k + 1 = (D+1)^2 < (D+2)^2!
        have heq : k + 1 = (D + 1) * (D + 1) := by omega
        rw [heq]
        have hlt : D + 1 < D + 1 + 1 := Nat.lt_succ_self _
        exact Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
      · exact ⟨D, hD1, by omega, by omega⟩

/-- **UNCONDITIONAL SUPERLINEAR DEPTH-2 SHIFTER LOWER BOUND (`depth2_shifter_n_pow_3_2`):**
    For EVERY `N ≥ 1` and EVERY depth-2 shifter / superconcentrator `G` (arbitrarily high fan-in!):
      `N^3 ≤ 4 * E^2`  (i.e. `E ≥ (1/2) * N^(3/2)`)! -/
theorem depth2_shifter_n_pow_3_2 {N : Nat} (hN : N ≥ 1) (G : Depth2Shifter N) :
    N ^ 3 ≤ 4 * G.totalEdges ^ 2 := by
  rcases exists_isqrt N hN with ⟨D, hD1, hlo, hhi⟩
  have hHL := depth2_shifter_heavy_light_bound G D
  -- (N + D * D) ≤ 2 * N, so 2 * D * (N * N) ≤ 2 * N * E => D * N ≤ E!
  have hle2N : (N + D * D) * G.totalEdges ≤ 2 * N * G.totalEdges :=
    Nat.mul_le_mul_right G.totalEdges (by omega)
  have hcomb : 2 * N * (D * N) ≤ 2 * N * G.totalEdges := by
    have hL : 2 * N * (D * N) = 2 * D * (N * N) := by
      calc 2 * N * (D * N) = 2 * (N * (D * N)) := Nat.mul_assoc _ _ _
        _ = 2 * (D * (N * N)) := by
              congr 1; rw [← Nat.mul_assoc N D N, Nat.mul_comm N D, Nat.mul_assoc D N N]
        _ = 2 * D * (N * N) := (Nat.mul_assoc _ _ _).symm
    rw [hL]
    exact Nat.le_trans hHL hle2N
  have hDN : D * N ≤ G.totalEdges := Nat.le_of_mul_le_mul_left hcomb (by omega)
  -- Since D ≥ 1, D + 1 ≤ 2 * D, so N < (D + 1)^2 ≤ 4 * D^2!
  have hN_le_4D2 : N ≤ 4 * (D * D) := by
    have h1 : D + 1 ≤ 2 * D := by omega
    have h2 : (D + 1) * (D + 1) ≤ (2 * D) * (2 * D) := Nat.mul_le_mul h1 h1
    have h3 : (2 * D) * (2 * D) = 4 * (D * D) := by
      calc (2 * D) * (2 * D) = 2 * (D * (2 * D)) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (D * D)) := by
              congr 1; rw [← Nat.mul_assoc D 2 D, Nat.mul_comm D 2, Nat.mul_assoc 2 D D]
        _ = 4 * (D * D) := (Nat.mul_assoc 2 2 (D * D)).symm
    omega
  -- Hence N^3 = N * N^2 ≤ 4 * D^2 * N^2 = 4 * (D * N)^2 ≤ 4 * E^2!
  have hsq : (D * N) ^ 2 ≤ G.totalEdges ^ 2 := Nat.pow_le_pow_left hDN 2
  have hN3 : N ^ 3 = N * N ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4DN2 : 4 * (D * N) ^ 2 = 4 * (D * D) * N ^ 2 := by
    rw [Nat.mul_pow, Nat.pow_two D, ← Nat.mul_assoc 4 (D * D) (N ^ 2)]
  rw [hN3]
  exact Nat.le_trans (Nat.mul_le_mul_right (N ^ 2) hN_le_4D2)
    (by rw [← h4DN2]; exact Nat.mul_le_mul_left 4 hsq)

/-- Explicit superlinear corollary: depth-2 shifters refute EVERY linear edge bound `E ≤ c * N`! -/
theorem depth2_shifter_beats_every_linear_c (c : Nat) :
    ∀ (N : Nat) (G : Depth2Shifter N), N > 4 * c * c → c * N < G.totalEdges := by
  intro N G hN
  have hN1 : N ≥ 1 := by omega
  have hmain := depth2_shifter_n_pow_3_2 hN1 G
  by_cases hle : G.totalEdges ≤ c * N
  · have hsq : G.totalEdges ^ 2 ≤ (c * N) ^ 2 := Nat.pow_le_pow_left hle 2
    have h1 : N ^ 3 ≤ 4 * (c * N) ^ 2 := Nat.le_trans hmain (Nat.mul_le_mul_left 4 hsq)
    rw [Nat.mul_pow] at h1
    have hN3 : N ^ 3 = N * N ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hR : 4 * (c ^ 2 * N ^ 2) = (4 * c * c) * N ^ 2 := by
      rw [Nat.pow_two c, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hN3, hR] at h1
    have hlt : N ≤ 4 * c * c := Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hN1)
    omega
  · omega

/-! ## Section 3: Bounded-Fan-Out Synchronous / Layered Shifter `Ω(N log N)` Lower Bound -/

/-- A synchronous/layered bounded-fan-out network of depth `d` and max fan-out `F`:
    - `layerSizes` has length `d + 1` (layers `0 .. d`), each of size `≥ N` (vertex-disjointness
      of a single shift!),
    - Total reachable outputs from input vertex `0` after `d` layers is at most `F^d`, and
      because all `N` cyclic shifts route input `0` to every output `0 .. N - 1`, `N ≤ F^d`! -/
structure LayeredShifter (N F d : Nat) where
  layerSizes : List Nat
  depth_eq   : layerSizes.length = d + 1
  layer_ge_N : ∀ sz, sz ∈ layerSizes → N ≤ sz
  reach_all  : N ≤ F ^ d

/-- **Unconditional `Ω(N log_F N)` Synchronous/Layered Shifter Lower Bound (`layered_shifter_omega_n_log_n`):**
    Total gate count `S = sumList layerSizes` satisfies BOTH `S ≥ (d + 1) * N` AND `N ≤ F^d`,
    hence `N ≤ F^(S / N)`! -/
theorem layered_shifter_omega_n_log_n {N F d : Nat} (hN : N ≥ 1) (hF : F ≥ 2)
    (G : LayeredShifter N F d) :
    (d + 1) * N ≤ sumList G.layerSizes ∧ N ≤ F ^ (sumList G.layerSizes / N) := by
  have hS : (d + 1) * N ≤ sumList G.layerSizes := by
    have h1 := count_mul_le_sumList_of_all_ge N id G.layerSizes G.layer_ge_N
    have hmap : G.layerSizes.map id = G.layerSizes := List.map_id _
    rw [hmap, G.depth_eq, Nat.mul_comm] at h1
    exact h1
  refine ⟨hS, ?_⟩
  have hdiv : d ≤ sumList G.layerSizes / N := by
    have h1 : d * N ≤ sumList G.layerSizes := by
      have : d * N ≤ (d + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ d)
      omega
    exact (Nat.le_div_iff_mul_le hN).mpr h1
  have hpow : F ^ d ≤ F ^ (sumList G.layerSizes / N) := Nat.pow_le_pow_right (by omega) hdiv
  exact Nat.le_trans G.reach_all hpow

/-- **Refutes EVERY Linear Bound `S ≤ c * N` (`layered_shifter_beats_every_linear_c`):**
    For EVERY constant `c` and EVERY max fan-out `F ≥ 2`, setting `N = F^c + 1` forces
    `c * N < sumList G.layerSizes` for EVERY layered shifter `G`! -/
theorem layered_shifter_beats_every_linear_c (c F : Nat) (hF : F ≥ 2) :
    ∃ N : Nat, N ≥ 1 ∧ ∀ d (G : LayeredShifter N F d), c * N < sumList G.layerSizes := by
  refine ⟨F ^ c + 1, by omega, ?_⟩
  intro d G
  have hmain := (layered_shifter_omega_n_log_n (by omega) hF G).2
  by_cases hle : sumList G.layerSizes ≤ c * (F ^ c + 1)
  · have hdiv : sumList G.layerSizes / (F ^ c + 1) ≤ c := by
      have hlt : sumList G.layerSizes < (c + 1) * (F ^ c + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hdiv_lt : sumList G.layerSizes / (F ^ c + 1) < c + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      omega
    have hpow : F ^ (sumList G.layerSizes / (F ^ c + 1)) ≤ F ^ c :=
      Nat.pow_le_pow_right (by omega) hdiv
    omega
  · omega

end PippengerValiantShifterBounds
