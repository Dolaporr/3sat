# Batch 107 — Razborov–Rudich Natural Proofs Barrier & Goldreich–Goldwasser–Micali (GGM) Tree-PRF Hybrid Reduction

**Track:** Moonshot #2 (Circuit Complexity Barriers & Williams Algorithmic Method)  
**Lean 4 Proof:** [RazborovRudichNaturalProofsBarrier.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/RazborovRudichNaturalProofsBarrier.lean) (`448` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [razborov_rudich_natural_proofs_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/razborov_rudich_natural_proofs_audit.py)

---

## 1. Main Theorems Proved Constructively in Pure `Nat`

1. **Direct PRF Break (`natural_property_breaks_prf`):**
   Any `C`-useful, $(L_{\text{num}}/L_{\text{den}})$-large natural property `P` on $N$-bit truth tables rejects EVERY output of ANY `C`-computable PRF family (`countTrue seeds (P.dec ∘ F) = 0`) and distinguishes uniform truth tables from `F` with exact integer advantage $\ge L_{\text{num}} / L_{\text{den}}$.
2. **Pure-`Nat` Hybrid Telescoping & Constructive Pigeonhole Extraction (`natDist_triangle`, `natDist_telescope`, `pigeonhole_hybrid_step`):**
   Using pure-`Nat` distance `natDist a b = (a - b) + (b - a)` and explicit `argmaxRange`, constructively extracts an explicit hybrid index $j < m$ satisfying $m \cdot |v(j) - v(j+1)| \ge |v(0) - v(m)|$.
3. **Full Razborov–Rudich PRG-Breaking Theorem (`sumPow2_eq_pred`, `razborov_rudich_breaks_prg`, `razborov_rudich_via_prf_endpoints`):**
   Across the $M = \sum_{i=0}^{n-1} 2^i = 2^n - 1$ internal nodes of a depth-$n$ Goldreich–Goldwasser–Micali (GGM) tree PRF, constructively extracts a SINGLE internal tree node $j < 2^n - 1$ at which `P.dec` distinguishes a single PRG call $(G_0(s), G_1(s))$ from two independent uniform seeds $(u, v)$ with advantage $\ge L_{\text{num}} / (L_{\text{den}} \cdot (2^n - 1))$.
4. **Campaign Barrier Diagnosis (`classifyCampaignBarrier`, `campaign_barrier_classification_verified`):**
   Formally explains why our Moonshot #2 lower bounds for `AC^0` (Batch 79) and `AC^0[p]` (Batch 67) are natural (consistent because `AC^0`/`AC^0[p]` cannot compute PRFs), why Monotone `CLIQUE` (Batch 95) evades the barrier (PRFs are non-monotone), and why Williams' Algorithmic Method (`NEXP ⊈ ACC^0`, Batch 76) evades the barrier by violating largeness/constructivity — whereas proving unrestricted `3-SAT ∉ P/poly` via a natural proof is blocked if subexponentially secure PRGs exist in `P/poly`.
5. **Kernel-Verified Concrete End-to-End Witness (`sample_razborov_rudich_ggm_verified`):**
   At $n = 2$ ($N = 4$, $16$ truth tables), verifies `nonAffine2` ($8/16 = 1/2$ large), exact GGM PRF break ($0/4$ accepted, advantage $1/2$), and exact single-node hybrid extraction $j = 1 < 3$ (`acc = [0, 0, 128, 128]` out of $\Omega = 256$, gap $128/256 = 1/2 \ge 1/6$) inside the Lean 4 kernel.
