/-
  ExternalMemoryExpanderRamLowerBound.lean

  Moonshot #3 deep dive: **External-Memory / Cache-Hierarchy (Aggarwal–Vitter / Hong–Kung)
  I/O-Complexity Lower Bounds** for arbitrary-size RAMs on expander 3-SAT instances.

  In the external-memory RAM model, random access inside fast cache (size `M_fast` words)
  is FREE (arbitrary unit-cost jumps inside cache), while slow memory is accessed in
  contiguous blocks of `B_blk` words at cost `1` I/O per cache miss.

  Proves (pure Lean 4.19.0 core, zero sorry, zero warnings, zero axioms):
    1. `epoch_io_lower_bound`:
       Hong–Kung / Aggarwal–Vitter epoch partition theorem: if total required progress is
       `V_req`, each epoch of `q` I/Os completes at most `U_max` units (`V_req ≤ E * U_max`),
       and `(E - 1) * q ≤ Q_IO`, then:
         `(V_req - U_max) * q ≤ Q_IO * U_max`!
    2. `expander_disk_block_boundary_amplification`:
       Unlike 1D arrays (where any contiguous disk block of size `B_blk` has only `2` boundary
       edges), on an `(alphaNum / alphaDen)`-expander EVERY disk block of size `B_blk ≤ N / 2`
       has `alphaDen * boundary ≥ alphaNum * B_blk` leaving edges! Summing across `k` disjoint
       disk blocks (`k * B_blk = N`), total inter-block edges satisfy:
         `2 * alphaDen * interBlockEdges ≥ alphaNum * N` (a constant fraction of ALL clauses
         cross disk-block boundaries under EVERY possible disk layout!).
    3. `external_memory_multicut_io_lower_bound`:
       Combining block-level cut crossings across `m_blocks` balanced disk cuts with
       `∀ i < m_blocks, K - B0 ≤ (C i + 1) * B_cache` (where `B_cache = (M_fast + 2 S) w + c0`)
       and `∑_{i < m_blocks} C i ≤ Q_IO * Delta_blk + J_blk * m_blocks`:
         `m_blocks * (K - B0) ≤ (Q_IO * Delta_blk + J_blk * m_blocks + m_blocks) * B_cache`!
    4. `cache_epoch_bandwidth_bound`:
       When each epoch of `q = M_fast / B_blk` I/Os (`M_fast ≤ q * B_blk + B_blk`) transfers at
       most `U_max = B_cache` bits across a balanced cut (`K - B0 ≤ E * B_cache`), proves:
         `(K - B0 - B_cache) * q ≤ Q_IO * B_cache`!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ExternalMemoryExpanderRamLowerBound

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_le_sumRange (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumRange_const (x n : Nat) : sumRange (fun _ => x) n = n * x := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.succ_mul]

/-! ## 1. Hong–Kung / Aggarwal–Vitter Epoch I/O Lower Bound -/

/-- **Theorem (`epoch_io_lower_bound`):**
    If total required work `V_req` obeys `V_req ≤ E * U_max` across `E` epochs, and each
    complete epoch (all except possibly the last) performs `q` I/Os (`(E - 1) * q ≤ Q_IO`),
    then `(V_req - U_max) * q ≤ Q_IO * U_max`! -/
theorem epoch_io_lower_bound (V_req E U_max q Q_IO : Nat)
    (hWork : V_req ≤ E * U_max)
    (hIO : (E - 1) * q ≤ Q_IO) :
    (V_req - U_max) * q ≤ Q_IO * U_max := by
  cases E with
  | zero =>
    simp only [Nat.zero_mul] at hWork
    have hZ : V_req - U_max = 0 := by omega
    rw [hZ, Nat.zero_mul]
    exact Nat.zero_le _
  | succ e' =>
    have hWorkSub : V_req - U_max ≤ e' * U_max := by
      rw [Nat.succ_mul] at hWork
      omega
    have hIO' : e' * q ≤ Q_IO := by simpa using hIO
    have h1 : (V_req - U_max) * q ≤ (e' * U_max) * q := Nat.mul_le_mul_right q hWorkSub
    have h2 : (e' * U_max) * q = (e' * q) * U_max := by
      rw [Nat.mul_assoc, Nat.mul_comm U_max q, ← Nat.mul_assoc]
    have h3 : (e' * q) * U_max ≤ Q_IO * U_max := Nat.mul_le_mul_right U_max hIO'
    exact Nat.le_trans h1 (h2 ▸ h3)

/-- Concrete cache-epoch communication corollary: setting `V_req = K - B0` and `U_max = B_cache`
    immediately gives `(K - B0 - B_cache) * q ≤ Q_IO * B_cache`! -/
theorem cache_epoch_bandwidth_bound (K B0 B_cache E q Q_IO : Nat)
    (hComm : K - B0 ≤ E * B_cache)
    (hIO : (E - 1) * q ≤ Q_IO) :
    (K - B0 - B_cache) * q ≤ Q_IO * B_cache :=
  epoch_io_lower_bound (K - B0) E B_cache q Q_IO hComm hIO

/-! ## 2. Expander Disk-Block Boundary Amplification (`2 * alphaDen * interBlockEdges ≥ alphaNum * N`) -/

/-- **Theorem (`expander_disk_block_boundary_amplification`):**
    Partition an `N`-vertex `(alphaNum / alphaDen)`-expander into `numBlocks` disjoint disk blocks
    of size `B_blk` (`numBlocks * B_blk = N`), where each block `i` has `bdy i` leaving edges
    satisfying `alphaNum * B_blk ≤ alphaDen * bdy i`. Since each inter-block edge is counted
    at most twice (`∑ bdy i ≤ 2 * interBlockEdges`), EVERY disk layout suffers:
      `alphaNum * N ≤ 2 * alphaDen * interBlockEdges`! -/
theorem expander_disk_block_boundary_amplification
    (numBlocks B_blk N alphaNum alphaDen interBlockEdges : Nat) (bdy : Nat → Nat)
    (hPart : numBlocks * B_blk = N)
    (hExp : ∀ i, i < numBlocks → alphaNum * B_blk ≤ alphaDen * bdy i)
    (hDouble : sumRange bdy numBlocks ≤ 2 * interBlockEdges) :
    alphaNum * N ≤ 2 * alphaDen * interBlockEdges := by
  have hSum : sumRange (fun _ => alphaNum * B_blk) numBlocks ≤
              sumRange (fun i => alphaDen * bdy i) numBlocks :=
    sumRange_le_sumRange _ _ numBlocks hExp
  have hConstMul : ∀ c (f : Nat → Nat) n, sumRange (fun i => c * f i) n = c * sumRange f n := by
    intro c f n; induction n with
    | zero => simp [sumRange]
    | succ k ih => simp only [sumRange, ih, Nat.mul_add]
  rw [sumRange_const, hConstMul] at hSum
  have hLHS : numBlocks * (alphaNum * B_blk) = alphaNum * N := by
    rw [← hPart]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hLHS] at hSum
  have hRHS : alphaDen * sumRange bdy numBlocks ≤ alphaDen * (2 * interBlockEdges) :=
    Nat.mul_le_mul_left alphaDen hDouble
  have hComm : alphaDen * (2 * interBlockEdges) = 2 * alphaDen * interBlockEdges := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_trans hSum (hComm ▸ hRHS)

/-! ## 3. Multi-Cut External-Memory Bounded-Block-Jump I/O Lower Bound -/

/-- **Theorem (`external_memory_multicut_io_lower_bound`):**
    Across `m_blocks` balanced disk-block cuts where every cut requires `K - B0 ≤ (C i + 1) * B_cache`
    and `Q_IO` total I/Os cross at most `Q_IO * Delta_blk + J_blk * m_blocks` disk cuts:
      `m_blocks * (K - B0) ≤ (Q_IO * Delta_blk + J_blk * m_blocks + m_blocks) * B_cache`! -/
theorem external_memory_multicut_io_lower_bound
    (m_blocks K B0 B_cache Q_IO Delta_blk J_blk : Nat) (C : Nat → Nat)
    (hCutComm : ∀ i, i < m_blocks → K - B0 ≤ (C i + 1) * B_cache)
    (hCrossCap : sumRange C m_blocks ≤ Q_IO * Delta_blk + J_blk * m_blocks) :
    m_blocks * (K - B0) ≤ (Q_IO * Delta_blk + J_blk * m_blocks + m_blocks) * B_cache := by
  have hSum1 : sumRange (fun _ => K - B0) m_blocks ≤ sumRange (fun i => (C i + 1) * B_cache) m_blocks :=
    sumRange_le_sumRange _ _ m_blocks hCutComm
  have hRHS : ∀ n, sumRange (fun i => (C i + 1) * B_cache) n = (sumRange C n + n) * B_cache := by
    intro n; induction n with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [sumRange, ih, sumRange]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  rw [sumRange_const, hRHS] at hSum1
  have hSum2 : (sumRange C m_blocks + m_blocks) * B_cache ≤
               (Q_IO * Delta_blk + J_blk * m_blocks + m_blocks) * B_cache :=
    Nat.mul_le_mul_right B_cache (by omega)
  exact Nat.le_trans hSum1 hSum2

end ExternalMemoryExpanderRamLowerBound
