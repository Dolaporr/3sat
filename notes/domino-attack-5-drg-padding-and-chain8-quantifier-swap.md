# Domino Attacks #5 & #8 (Cycle #2): DRG-Padding Obstruction on SAT-Trace Compression (Chain 5) & Quantifier-Order Mismatch on `Σ₂` Schwartz–Zippel (Chain 8)

## 1. Chain 5 Killed: The 3-Line DRG-Padding Obstruction

**Target Domino (Chain 5):** Bypass Chain 1's DRG barrier by compressing specifically the execution trace `Y_m` of an assumed linear-time `3-SAT` solver `S` on locally-indexed UNSAT formulas `F_x` below `M / (log M)^B`.

**Verdict:** **KILLED by DRG-Padding (same RO / `O(1)`-word-crypto barrier as Chain 1).**

**Proof (3 lines):** Given ANY globally correct linear-time `3-SAT` solver `S ∈ DTIME_RAM(O(n))`, define `S'(F)`:
1. Run `S(F)` in `O(N)` steps and save `ans ∈ {SAT, UNSAT}`.
2. Run the deterministic `O(1)`-instruction `det_exp` DRG + word-crypto mixing RAM from [Attack #1](domino-attack-1-unary-hard-table-drg-barrier.md) for `T = N / log N` steps in a disjoint scratch bank.
3. Return `ans`.

Then `S'` is still a globally correct `DTIME_RAM(O(n))` `3-SAT` solver, yet its chronological execution trace `Y'_m` on **EVERY** formula `F` (including EVERY locally-indexed UNSAT formula `F_x`) embeds the full `det_exp` DRG output and therefore satisfies `s + q = Ω(M / log M) ≫ M / (log M)^B` under RO / `O(1)`-word-crypto! Thus **NO** trace-compression theorem applying to arbitrary valid `O(n)`-time SAT solvers can bypass the DRG barrier.

---

## 2. Chain 8 Blocked: Quantifier-Order Mismatch on Exact `Σ₂` Schwartz–Zippel Memory Checking

**Target Domino (Chain 8):** Merge exact deterministic Schwartz–Zippel memory checking (`∀ r ∈ 𝔽_p, ∏ (r - read_i) = ∏ (r - write_i)` for `p > T`, taking only `O(T log T log log T)` gates = `O(T log² T log log T)` 3-CNF bits) into existing `∀` blocks of FLMV / `sat-time-space-band.md` to shave `A = a + 3 → a + 2 + o(1)` and shatter the unconditional SAT time–space band `6.15484525`.

**Verdict:** **BLOCKED by Quantifier-Order Mismatch (`∃ τ ∀ r` vs `∀ r ∃ τ`).**

1. **Exact `NTIME` form is `∃ τ ∀ r` (`Σ₂`):** `M(x) = 1 ⇔ ∃ τ, ∀ r ∈ 𝔽_p, Φ_SZ(x, τ, r)`. A single `3-SAT` call cannot eliminate `∃ τ ∀ r`.
2. **Swapping to `∀ r ∃ τ` (`Π₂`) is 100% unsound:** Given ANY fixed challenge `r ∈ 𝔽_p` and ANY illegal memory step (true write `e_w`, forged read `e_r ≠ e_w`), the cheating prover adds ONE dummy pair `(d_w, d_r)` satisfying the linear equation `(r - e_r)(r - d_r) ≡ (r - e_w)(r - d_w) (mod p)` (solvable for EVERY `r ∈ 𝔽_p`!). Verified **1009 / 1009** challenges forged in [`audits/domino_chain6_and_8_attack.py`](../audits/domino_chain6_and_8_attack.py).
3. **`coNTIME` form `∀ τ ∃ r` fails to flip quantifiers:** Complementing gives `M(x) = 0 ⇔ ∀ τ, ∃ r ∈ 𝔽_p, ¬Φ_SZ(x, τ, r)`. Here `∃ r` IS a single `O(T L² log L)`-bit 3-SAT call, **but** the outer `∀ τ` leaves the simulation in `coNTIME`, failing to perform the `NTIME → coNTIME` quantifier flip required by FLMV / Williams alternation trading!
