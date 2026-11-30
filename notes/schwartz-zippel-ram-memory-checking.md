# Moonshot #1: Randomized Schwartz–Zippel Offline RAM Memory Checking & `AM` vs. Deterministic $\Sigma_3$ Separation

**Summary.** Resolves the exact barrier identified in Batch 21 (`RamSigmaSpeedupAndCatalyticBarrier.lean`): while **deterministic** short ($o(T)$-bit) $\Sigma_3$ commitments suffer pigeonhole collisions allowing read forgery (`sigma3_commitment_collision_barrier`), **randomized Arthur–Merlin (`AM`) / BEGKN streaming polynomial fingerprinting** verifies arbitrary indirect-addressing RAM memory traces in $O(\log p)$ space and $O(T)$ streaming time with exact soundness error $\le T / p$.

## Main Machine-Checked Theorems (`lean/SchwartzZippelRamMemoryChecking.lean`)

1. **Constructive Ruffini Factor / Remainder Theorem (`evalPoly_eq_sub_mul_divLinear`, `divLinear_leadCoeff`):**
   - Over **any** commutative integral domain $D$, synthetic division `divLinear D p r` satisfies:
     $$\mathrm{evalPoly}\ p\ x = (x - r) \cdot \mathrm{evalPoly}\ (\mathrm{divLinear}\ p\ r)\ x + \mathrm{evalPoly}\ p\ r,$$
     dropping degree by $1$ while preserving the nonzero leading coefficient.
2. **Fundamental Univariate Root-Counting Theorem (`poly_roots_le_deg`):**
   - Proved 100% from first principles in pure Lean 4: over any integral domain $D$, any nonzero canonical polynomial $p$ (`leadCoeff p ≠ 0`) has at most $\deg(p)$ roots in any list $S$ of pairwise distinct elements.
3. **BEGKN Streaming Multiset Completeness & Schwartz–Zippel Soundness (`evalPoly_charPoly`, `evalProd_swap`, `begkn_ram_schwartz_zippel_soundness`, `forged_read_accepted_at_most_T_challenges`):**
   - The streaming product fingerprint $\prod_{w \in W} (z - w)$ matches `evalPoly (charPoly W) z` with **perfect completeness** under all permutations of valid RAM traces.
   - For any forged trace whose read-multiset $R$ differs from its write-multiset $W$ ($|W|, |R| \le T$), across any set $S$ of $p$ distinct challenges in $D$, at most $T$ challenges satisfy $\prod_{w \in W} (z - w) = \prod_{r \in R} (z - r)$ — giving exact soundness error $\le T / p$ (and $< 1/T$ for $p > T^2$, using only $O(\log T)$ bits of verifier randomness and streaming space!).
4. **Concrete Prime-Field Instantiation (`fpDomain`):**
   - Instantiates `IntegralDomain (Fin p)` for every prime $p$.

## Honest Scope
- This formally proves why randomized `AM` memory checking bypasses the deterministic $\Sigma_3$ collision barrier of Batch 21. Turning this into an unconditional superlinear deterministic RAM lower bound for 3-SAT still requires either derandomizing the verifier challenge without re-introducing pigeonhole collisions or proving a strong enough non-deterministic/randomized time-vs-`AM` separation.

## Artifacts
- Lean proof: `lean/SchwartzZippelRamMemoryChecking.lean`
- Audit: `audits/schwartz_zippel_ram_memory_audit.py`
