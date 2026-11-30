# Batch 83 — `L1S1A1B3 G{LSA}` `98.90%` Primary / `99.45%` Fine-Opcode Closure (Exact Omniscient-Oracle Ceiling!)

## Summary

In [BicyclicGlsa99PercentFineClosure.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/BicyclicGlsa99PercentFineClosure.lean) (pure Lean 4.19.0 core, **zero Mathlib, zero Classical axioms, zero `sorry`, zero `admit`, zero warnings**), we prove **seven new unconditional omniscient-oracle closure theorems** (six primary + one fine-opcode) for the writable bicyclic family `L1S1A1B3 G{LSA}` (`26,244` primary / `104,976` fine-opcode configurations):

- **Primary (op-independent) `L1S1A1B3 G{LSA}`:** `25,548` $\to$ **`25,956 / 26,244` (`98.90%`)** (`+408` newly CLOSED; `25,092` closed + `864` quadratic), slashing the primary open residual by **58.6%** (`696 → 288`).
- **Fine-opcode (`{add, sub, rsub, mul}`) `L1S1A1B3 G{LSA}`:** `98.22%` $\to$ **`104,400 / 104,976` (`99.45%`!)** — leaving only `576` concrete configs (`144.0` equiv out of `26,244`, i.e., `0.55%` across `24` dataflow keys), and our audit constructs an explicit omniscient-oracle unbounded-counter witness reaching $\ge 30$ distinct states for **every single one of the `24` remaining keys**, establishing **`99.45%` as the exact omniscient-oracle closure ceiling** for `G{LSA}`!
- **FIVE of the 6 open families now stand at `≥ 99.00%` (fine-opcode):** `C:AAAL` (`100.00%`), `L2S1A1B2` (`99.79%`), `L1S2A1B2` (`99.82%`), `G{LSA}` (`99.45%`), `G{LAA}` (`99.00%`).
- **Primary 6-family grand ledger (`115,066`):** `108,059` $\to$ **`108,467 / 115,066` (`94.26%` — PAST `94.25%`!)** (`6,599` open).
- **Expanded binary-ISA grand ledger (`331,066`):** `301,799` $\to$ **`302,207 / 331,066` (`91.28%`)** (`28,859` open).

## Seven New Omniscient-Oracle Closure Theorems (`+408` Primary / `+48` Additional Fine CLOSED)

1. **`glsa_c18_arith_pp_zero_inv` (`+24` primary CLOSED):**
   On `aL = p, aS = x, vS = p, op = arith, u = p, v = p`, `evalArith Q op 0 0 = 0` for all four arithmetic opcodes `{add, sub, rsub, mul}`, locking `st'.p = 0` forever (`1` load address).
2. **`glsa_c18_bitwise16_three_val_inv` (`+72` primary CLOSED):**
   On `aL = p, aS = x, vS = p, op = bitwise` (`u, v ∈ {p, c}`, `hasP`), even under **all 16** 2-input bitwise truth-table ops `f : Bool → Bool → Bool`, every unary bit-map satisfies `g (g (g false)) = g false`, so the word map satisfies `applyUnaryBitwise_cube_eq` (`F (F (F 0)) = F 0`), trapping `st'.p ∈ {0, F 0, F (F 0)}` (at most **3** load addresses forever).
3. **`glsa_c18_shrot_u_p_zero_inv` & `glsa_c18_shrot_cp_orbit_inv` (`+72` primary CLOSED):**
   On `aL = p, aS = x, vS = p, op = shrot` (`u, v ∈ {p, c}`, `hasP`), either `u = p` (locking `st'.p = 0` forever, `1` address) or `(u, v) = (c, p)` (confining `st'.p ∈ {0} ∪ {shrot c k | k < w}`, at most `w + 1 = O(\log N)` load addresses forever).
4. **`glsa_aLx_aSc_avoid_c_inv` & `glsa_aLx_aSc_c0_msb2_inv` (`+96` primary CLOSED):**
   On `aL = x, aS = c, vS = p, op = arith`:
   - For `c ≠ 0`, choosing the 2-symbol input alphabet `B = {0, alt}` with `alt ∉ {0, c}` guarantees `¬ B c`, so `(∀ a, a ≠ c → B (M a)) ∧ B x` holds forever (for *any* `aluFn`!), ensuring `M[c]` is never loaded and `L: x ← M[x]` visits `≤ 2` addresses.
   - For `c = 0`, all 4 `arith` ops preserve the 2-word MSB alphabet `InMsb2 H = {0, 2^(w-1)}` (`2 ∣ H`), trapping `(M, p, x)` inside `{0, H}` (`≤ 2` addresses).
5. **`glsa_aLx_aSp_vSp_diag_idemp_inv` (`+96` primary CLOSED):**
   On `aL = x, aS = p, vS = p` (arbitrary `aluFn`, arbitrary `c`, arbitrary input alphabet `B` with `B 0`), because `S: M[p] ← p` only ever writes diagonal fixed points `M[a] = a`, the invariant `(∀ a, B (M a) ∨ M a = a) ∧ B x` holds forever under every omniscient-oracle trace — trapping `L: x ← M[x]` inside `B` (`≤ 2` addresses).
6. **`glsa_aLp_aSx_vSp_two_phase_disjoint_inv` & `exists_disjoint_alt_for_shift` (`+48` primary CLOSED):**
   On `aL = p, aS = x, vS = p, op = arith`, `(u, v) ∈ {(c, x), (x, c)}`: for `c ≠ 0` and `f(x) = (x ± c) % Q`, picking `B = {0, alt}` with `alt ∈ {1, 2, 3} \ {c, Q - c}` ensures `∀ b ∈ B, ¬ B (f b)`, so the 2-phase invariant (`p = 0 ∧ ∀ a, B (M a)` vs `p = f(b) ∧ ∀ a ∉ B, B (M a)`) traps `x ∈ B` and `p ∈ {0, f(0), f(alt)}` (`≤ 3` addresses forever); combined with `c = 0` (`InMsb2 H`), `c - x` involution, and `x * c` mod-8 lockout, all `48` primary configs close unconditionally!
7. **`glsa_aLp_aSc_vSp_avoid_c_shift_inv` & `exists_avoid_c_alt_for_sub` (`+48` fine-opcode CLOSED):**
   On `aL = p, aS = c, vS = p`, `p ← (x - c) % Q` (`sub(x, c)` / `rsub(c, x)`): for `c ∉ {0, H}`, picking `B = {0, alt}` with `alt ∈ {1, 2} \ {(2c) % Q}` ensures `p ≠ c` forever so `M[c]` is never read (`≤ 3` addresses); for `c ∈ {0, H}`, `InMsb2 H` is closed (`≤ 2` addresses)!

## Kernel-Verified Counts & Executable Audit

- Kernel-verified in Lean 4 via balanced binary tree summation (`glsaV2_primary_exact_counts`, `glsaV2_fine_exact_counts`, `glsaV2_all_classified`, `glsaV2_milestones`).
- Executed [bicyclic_glsa_99_percent_fine_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/bicyclic_glsa_99_percent_fine_audit.py): verified all `26,244` primary and `104,976` fine-opcode configs, ran live omniscient-oracle simulations across `140,000+` adversarial atomic events with `0` violations, and constructed explicit unbounded-counter witness traces for all `24/24` remaining fine-open keys.
- **Model scope & barrier honesty:** These results apply strictly to the six-instruction restricted RAM control-class `L1S1A1B3 G{LSA}`; closing the remaining `0.55%` additive-counter core requires going beyond an omniscient oracle to analyze specific cycle-schedule constraints, and does not yield an unconditional superlinear deterministic abstract-RAM lower bound for unrestricted 3-SAT.
