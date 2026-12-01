# Batched Last Writers, Public Forward Probes, Single-Pin 3-CNF Verdicts, and Adaptive Cycle-Marking Decoding (Batch 172)

Zero-import pure Lean 4.19.0 core formalization of
[batched-last-writers-and-public-forward-probes.md](batched-last-writers-and-public-forward-probes.md), completely superseding the 124-line `import Std` stub `lean/BatchedLastWriterPrefix.lean`:

- **Proof:** [BatchedLastWritersAndPublicForwardProbes.lean](../lean/BatchedLastWritersAndPublicForwardProbes.lean) (`910` lines, 0 imports, 0 Std, 0 forbidden tokens, 0 warnings)
- **Audit:** [batched_last_writers_audit.py](../audits/batched_last_writers_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Zero-Import Causal Forecast Reconstruction & Injective Counting (§1):**
   - `forecast_recover_prefix` & `forecast_code_injective`: When challenge blocks receive common advice, local messages, all genuine preceding block answers, and all permitted public forward probes, identical codes force identical answers across all `h` first-half blocks.
   - `injective_nat_card_le`: Constructive finite pigeonhole proving any injection `{0, ..., N - 1} → {0, ..., M - 1}` forces `N ≤ M`.

2. **Low-Degree Counting, Cleared Without-Replacement Survival, & Falling-Factorial Injection Bound (§2):**
   - `markov_low_degree_count` & `half_positions_low_degree`: Average degree `≤ d / 2` forces at least `m / 2` forward positions of degree `≤ d`.
   - `without_replacement_step_ineq` & `without_replacement_survival_cleared`: Exact cleared-`Nat` without-replacement survival inequality `(h - 2d)^ℓ · (h)_ℓ ≤ h^ℓ · (h - d)_ℓ` for all `2d ≤ h`, `2ℓ ≤ h`.
   - `fallingFact_ge_pow_sub`, `injection_bits_lb`, & `bounded_error_bits_lb`: `(v - s)^s ≤ (v)_s ≤ 2^{S + ℓ b}`, plus the bounded-error repair bound `2^{S + ℓ b + ℓ(k + e · ceilLogM)}`.

3. **Single-Pin Proper 3-CNF Semantics & Online Prefix-Consistent Two-Color Embedding (§3):**
   - `proper_unit_exact` & `pinned_core_sat_iff_inv_even`: Four-clause proper ternary unit gadget `(l, ±a, ±b)` with filler clauses `(u, a, b)` makes variant `y` SAT iff `isEven (πInv y) = true`.
   - `assignColors_append_prefix`, `assignColors_recover_bits`, `assignColors_nodup`: Extending a bit pattern leaves every earlier target's full inverse position unchanged (zero leakage from earlier full inverse indices), preserves exact bit recovery, and assigns pairwise distinct positions.
   - `balanced_color_low_degree` & `two_color_sat_pin_bits_lb`: Each parity color has `≥ m / 4` positions of degree `≤ 2d`, forcing `s ≤ S + ℓ b`.

4. **Constructive Adaptive Cycle-Marking Inverse Decoder (`≤ 2t` Probes per Target, §4):**
   - `adaptiveInvDecode_probes_le_2t` & `adaptiveInvDecode_exact_and_probe_bound`: Executable two-phase cycle-marking decoder handling both marked targets (`≤ t` probes from `prevMark y`) and unmarked targets (short-cycle wraparound or walk-to-mark + `prevMark` walk, `≤ 2t` probes total), proving exact recovery `πInv y` for EVERY `y < m` and separating adaptive sequential probes from public-probe menus!
