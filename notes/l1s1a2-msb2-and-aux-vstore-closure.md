# `L1S1A2B2` MSB-2-Element `{arith, shrot}` & `vS ≠ main` Auxiliary-Store Closures: Crossing `200,000` (`87.67%`) & `300,000` (`91.15%`)! (Batch 73)

## 1. Objective & Breakthrough

Following Batch 65 (`90.28%` expanded binary-ISA, `29,384` adaptive configs remaining in `L1S1A2B2`), Batch 73 closes **`+2,900` NEW ALL-ISA unconditional configurations** of writable 1-cycle `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` at **every speed ($D \ge 1$)** under an **omniscient atomic-event oracle**:

- **`L1S1A2B2` binary-ISA resolution:** `199,096` $\to$ **`201,996 / 230,400` (`87.67%`)** (`189,588` closed + `12,408` superlinear/quad; `26,484` adaptive + `1,920` non-local remaining) — **crossing `200,000` resolved configs!**
- **Expanded 6-family binary-ISA grand ledger:** `298,877` $\to$ **`301,777 / 331,066` (`91.15%`)** — **crossing BOTH `300,000` AND `91.00%`!**

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/L1S1A2Msb2AndAuxVStoreClosure.lean`](../lean/L1S1A2Msb2AndAuxVStoreClosure.lean) — pure Lean 4.19.0 core (zero Mathlib, zero `sorry`, zero warnings, zero global axioms).
- **Executable audit:** [`audits/l1s1a2_msb2_aux_vstore_audit.py`](../audits/l1s1a2_msb2_aux_vstore_audit.py) — exits 0 (exhaustive `230,400`-config enumeration + `200/200` live omniscient-oracle trials across `80,000` adversarial atomic events).

## 3. Four Machine-Checked Omniscient-Oracle Closure Theorems

1. **Rule 1 (`l1s1a2_msb2_arith_shrot_inv` — `+1,572` configs = `1,488` `vS ≠ c` + `84` `aS = c ∧ vS = c`):**
   - For any power-of-2 word width $w \ge 4$ ($H = 2^{w-1}$, so $w \mid H$ and $2 \mid H$), the 2-word MSB alphabet $A = \{0, H\}$ is closed under **all 4 arithmetic operations** $\{+, -, \mathrm{rsub}, \times\} \bmod 2H$ (`msb2_add_closed`, `msb2_sub_closed`, `msb2_mul_closed`) **and all 4 shift/rotate operations** $\{\mathrm{shl}, \mathrm{shr}, \mathrm{rotl}, \mathrm{rotr}\}$ (`msb2_shrot_closed`, since $0 \bmod w = 0$ and $H \bmod w = 0$!).
   - Whenever `opP, opY ∈ {arith, shrot}` with no constant operands (`!hasBit sp 8 ∧ !hasBit sy 8`), `aL ≠ c`, and either `vS ≠ c` or `(aS = c ∧ vS = c)`, the registers `(p, y, x)` and loaded address `aL` stay inside `{0, H}` **forever** — visiting at most **2** memory cells out of $N$!
2. **Rule 2 (`l1s1a2_vS_ne_p_bit_shrot_orbit` — `+384` configs):**
   - Extends Batch 65's `vS ∈ {x, c}` closure to **`vS ≠ p`** (`vS ∈ {y, x, c}`, symmetrically `vS ≠ y`): when `y` is independent of `p` and bitwise, the entire subsystem `(M, y, x)` preserves `BitEq` on $H \cup \{0, c_Y, c_S\}$ (size $O_P(1)$), trapping `p = shrot(...)` inside a single-direction `ShiftOrbit` of size $O_P(\log N) \ll N$.
3. **Rule 3 (`l1s1a2_vS_ne_p_acyc_main` — `+816` configs):**
   - When `vS ≠ p`, `y` is bounded (`sy = {c}` or `!hasBit sy 1 ∧ opY ∈ {bitwise, shrot}`), and `p` is acyclic (`!hasBit sp 1` — even when `opP = arith`!), `(M, y, x)` stay in $Q_y$ of size $O_P(\log N)$, trapping `p` inside $\{0\} \cup \mathrm{fn}_P(Q_y, Q_y)$ of size $O_P((\log N)^2) \ll N$.
4. **Rule 4 (`l1s1a2_const_aux_decoupled_aL` — `+128` configs):**
   - When `aL ∈ {y, x}`, `vS ≠ p`, and `sy = {c}` (even when `opY = arith` and `opP = arith` is fully cyclic!), `(M, y, x)` stay inside $H \cup \{0, c_Y, c_S\}$ of size $O_P(1)$, so `aL` never reads more than $|H| + 3$ cells.
5. **Exhaustive v7 Classification (`l1s1a2V7_all_classified`, `l1s1a2V7_grand_milestones`):**
   - Formally proves `0` uncovered configs across all `230,400` `L1S1A2B2` tuples and machine-verifies the `87.67%` / `91.15%` ledger milestones.
