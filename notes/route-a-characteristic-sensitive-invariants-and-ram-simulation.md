# Route A Characteristic-Sensitive Invariants & Exact RAM-to-Network Simulation Threshold

**Batch 191 (Wave 32 Unrestricted-RAM Moonshot #1)**
- Pure Lean 4.19.0 Core Proof: [`lean/RouteACharacteristicSensitiveInvariantsAndRamSimulation.lean`](../lean/RouteACharacteristicSensitiveInvariantsAndRamSimulation.lean) (`1,870` lines, zero imports, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`, zero warnings)
- Independent Audit: [`audits/routeA_char_sensitive_ram_sim_audit.py`](../audits/routeA_char_sensitive_ram_sim_audit.py) (**ALL 4 CHECKS PASSED**)
- Source & Context: [simulating-a-ram-step-by-exact-networks.md](simulating-a-ram-step-by-exact-networks.md) & [the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md](the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md)

## Verified Theorems

1. **Exact Unique-Witness Contraction & Characteristic-2 Pinning (`exact_unique_witness_contraction`, `unpinned_bit_cancels_in_char2`):**
   - Over EVERY ring `RingOps R` (regardless of characteristic), summing `[witness valid]` over internal wires yields `0` when no witness exists and `1` when a unique witness exists.
   - Over characteristic `2` (`1 + 1 = 0`), a single unpinned free bit duplicates the witness (`count = 2`) and cancels the contraction to `0`, formally proving why canonical pinning of quotient/remainder/idle/dummy fields is mandatory in exact `𝔽_2`-network RAM simulation.
2. **Exact All-`(T, A, V)` Memory-History Unique-Witness Theorem (`strictlySorted_length_T_eq_canonical`, `gatherCheck_iff_legal_on_suffix`, `memory_history_unique_witness_equiv`):**
   - Generalizes Check A of [simulating-a-ram-step-by-exact-networks.md](simulating-a-ram-step-by-exact-networks.md) from toy sizes (`T = 4, A = 2, V = 2`) to **ALL** trace lengths `T : Nat`, **ALL** address/value spaces, and **ALL** initial memories `init : Nat → Nat`:
     - Every legal chronological history has **EXACTLY ONE** accepting `(addr, time)`-sorted gather witness (`canonicalOrder hist`).
     - Every illegal history has **ZERO** accepting gather witnesses.
3. **Exact `c*_net(k) = 1 + γ_k` Simulation Threshold & Batcher Closed Form (`ram_sim_upper_from_gather`, `gather_upper_from_ram_sim`, `alternative_i_refuted_by_list_theorem`, `exact_network_sat_threshold_implies_ram_lb`, `batcherSort_closed_form`, `batcherSort_ratio_ge_quarter`):**
   - Formalizes the bidirectional equivalence `c*_net(k) = 1 + γ_k` between RAM-step network simulation and batched read-only word gather `G_w`.
   - Proves the refutation of Alternative (i) (`Sim(T) ≤ C_s T w^{1+η}` with `η < σ`) via the list-distinctness theorem on `D_w`, the exact SAT network threshold `vol_k(SAT_N) ≥ C_lb N^j L^{2+δ} → T(N) = Ω(N^j L^δ)`, and the exact Batcher odd-even mergesort comparator formula `4 (B(2^k) + 1) = (k² - k + 4) · 2^k` (`B(2^20) = 100,663,295`).
4. **Original Route A Characteristic-Sensitive Exact `𝔽_2`-Rank Separation & Multi-Cut Barrier (`f2_mobius_factorization`, `f2_zeta_involution`, `f2_mobius_diagonalization`, `exact_f2_rank_lower_bound`, `mobiusF2_mod3_triple`, `mod3_inner_product_f2_rank_exact`, `mod3_inner_product_f3_quadratic_decomp`, `f2_network_cut_width_ge_d`, `subadditive_balanced_cut_ceiling`):**
   - Proves for EVERY `d : Nat` and EVERY intersection predicate `g : Nat → Bool` that `M_g(x, y) = g(|x ∩ y|)` has exact Möbius diagonalization `M_g = U · diag(mobiusF2 g |S|) · Uᵀ` (`U² = I`) over `𝔽_2` and **EXACT `𝔽_2`-rank** equal to `#{S ⊆ [d] : mobiusF2 g |S| = true}` (matching upper and lower bounds via injective decoding!).
   - Instantiated to `M_d(x, y) = [⟨x, y⟩ ≡ 0 (mod 3)]`: proves the exact period-3 Möbius law `mobiusF2 mod3Eq0 n = (n = 0 ∨ n % 3 ≠ 0)`, giving **EXACT `𝔽_2`-rank `c₁ + c₂ + 1`** (`1, 2, 4, 7, 12, 22, 43, 86, ...`, satisfying `3 · rank_{𝔽_2}(M_d) ≥ 2^{d+1} + 1` and strictly `rank_{𝔽_2}(M_d) > 2^{d-1}` for all `d ≥ 1`), versus explicit quadratic **`𝔽_3`-rank `≤ 1 + d(d+1)/2`** (`1, 2, 4, 7, 11, 16, 22, 29, ...`)!
   - Deduces that **EVERY `𝔽_2`-network cut** separating `x` from `y` requires **`b ≥ d` crossing binary wires** (zero loss, versus `O(log d)` in `𝔽_3`), AND simultaneously proves the **Subadditive Balanced-Cut `O(N log N)` Ceiling** (`Phi(2^h) = C · h · 2^{h-1}`): showing formally why reaching the Route A superlinear `3-SAT` threshold (`vol_{𝔽_2}(G_d) ≥ d² (log d)^K` with `K ≥ 3` linear / `K ≥ 4` journal) MUST combine **characteristic-2 sensitivity** with a **non-subadditive global invariant**!
