# Batch 99 — `L1S1A2B2` 2-Bit-Supercell MSB-Oblivious Reduction (`+3,414` ALL-ISA → `L1S1A2B2` `91.66%` & Expanded Binary-ISA PAST `94.00%` at `94.06%`!)

**Track:** Six-Instruction RAM Control Map (`L1S1A2B2 {C:AALS, C:AASL, C:ALAS}`)  
**Lean 4 Proof:** [L1S1A2SupercellMsbOblivious91Percent.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/L1S1A2SupercellMsbOblivious91Percent.lean) (`1,185` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [l1s1a2_supercell_msb_oblivious_91_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/l1s1a2_supercell_msb_oblivious_91_audit.py)  

---

## 1. Key Insight: 2-Bit-Supercell Pairing & Unified Congruence Modes

On a $W$-bit word RAM ($2^W = 2H$, $H = 2^{W-1}$), pair every address $i \in [0, H)$ with its MSB twin $i + H$ into a single **2-bit supercell** $S[i] = (M[i] / H,\ M[i + H] / H) \in \{0, 1\}^2$.

Define the three congruence functions $f(a) = \mathrm{congF}(H, c_S, \text{mode}, a) < H$:
1. **`modeX` (`vS = x`):** $f(a) = 0$, input family $M_0[a] \in \{0, H\}$.
2. **`modeC` (`vS = c`):** $f(a) = c_S \bmod H$, input family $M_0[a] \in \{c_S \bmod H,\ (c_S \bmod H) + H\}$ (valid for **ALL** $c_S < 2H$, including $c_S = 0$ AND $c_S \neq 0$, with **ZERO reserved cells**!).
3. **`modeDiag` (`aS = vS`, diagonal store `M[a] ← a`):** $f(a) = a \bmod H$, input family $M_0[a] \in \{a \bmod H,\ (a \bmod H) + H\}$.

In ALL three modes, every memory cell carries **1 full arbitrary input bit** ($2^{2H} = 2^N$ total inputs, zero reserved cells!), and EVERY store preserves $M_t[a] \equiv f(a) \pmod H$ and $M_t[a] < 2H$ — **EVEN WHEN `aS ∈ {p, y}` WRITES ACROSS THE ENTIRE MEMORY!**

---

## 2. Theorems Proved in Pure Lean 4

1. **Rule 1 (`supercell_both_modH_inv` & `supercell_oblivious_exact_simulation` — `+2,828` ALL-ISA SUPERLINEAR):**
   Whenever `opP, opY ∈ {arith, bitwise}` and `(vS = x ∨ vS = c ∨ aS = vS)` (for ANY `aL`, ANY `aS ∈ {p, y, x, c}`, ANY `sp, sy`):
   - `(p_t % H, y_t % H, x_t % H)` are **100% memory-independent public** across all $2^{2H}$ inputs;
   - **Exact Bit-for-Bit Simulation (`supercell_oblivious_exact_simulation`):** `runSupercell` (an **OBLIVIOUS** 2-bit-cell read/write RAM with only **3 bits** of secret CPU state `(bP, bY, bX)` accessing ONLY the input-independent public supercell `pubIdx(t) ∈ [0, H)` at every load and store) reconstructs `(st.p, st.y, st.x, st.M)` bit-for-bit on all $2H$ cells!
   - By the Alon–Maass oblivious read/write RAM lower bound, every such configuration requires $\Omega(N \log N / \log \log N)$ steps at every speed $D \ge 1$.

2. **Rule 2 (`supercell_pub_aux_inv` & `supercell_dead_aux_inv` — `+466` ALL-ISA SUPERLINEAR):**
   Extends Rule 1 whenever one ALU is Mod-$H$ compatible (`arith`/`bitwise`) and the other register is either 100% memory-independent public (`!hasBit s 1 ∧ !hasBit s 4`) or 100% dead (`aL ≠ aux ∧ !hasBit sMain aux ∧ aS ≠ aux ∧ vS ≠ aux`), for **ANY `opAux ∈ {arith, bitwise, cmp, shrot}`** (only **2 secret CPU bits**!).

3. **Rule 3 (`supercell_dead_cmp_aS_inv` — `+96` ALL-ISA SUPERLINEAR):**
   When `aL = p`, `opP ∈ {arith, bitwise}`, `!hasBit sp 2` (`y` dead to `fnP`), `opY = cmp` (`y ∈ {0, 1}`), `aS = y`, and `vS ∈ {x, c, y}` (and symmetric `p ↔ y`): `M_t[a] = M_0[a]` for all $a \ge 2$, yielding a read-only oblivious RAM with a **5-bit secret CPU cache** `(p/H, x/H, y, M[0]/H, M[1]/H)`.

4. **Rule 4 (`supercell_zero_reg_vS_inv` — `+24` ALL-ISA SUPERLINEAR):**
   When `vS = y`, `yZero` (`sy = 1 ∧ opY ∈ {arith, shrot}` $\implies y_t = 0$ forever), and `opP ∈ {arith, bitwise}` (and symmetric `p ↔ y`): `2`-bit secret CPU supercell oblivious RAM.

5. **Kernel-Verified Exhaustive v10 Ledger (`classifyL1S1A2V10`, `l1s1a2V10_all_classified`, `l1s1a2V10_witness_rules`, `l1s1a2V10_milestones`):**

| Metric | Prior (v9 / Batch 93) | New (v10 / Batch 99) | Delta |
|---|---:|---:|---:|
| **`L1S1A2B2` Binary-ISA Resolved** | `207,766 / 230,400` (`90.18%`) | **`211,180 / 230,400` (`91.66%`)** | **`+3,414`** (`+1.48%`) |
| `L1S1A2B2` Open Residual | `22,634` | **`19,220` (`< 20,000`!)** | **`-3,414`** |
| **Expanded 6-Family Binary-ISA** | `307,977 / 331,066` (`93.03%`) | **`311,391 / 331,066` (`94.06%`)** | **`+3,414`** (`+1.03%`) |
| Expanded Binary-ISA Open Residual | `23,089` | **`19,675` (`< 20,000`!)** | **`-3,414`** |

---

## 3. Honest Scope

- Every lower bound proved here applies unconditionally to the restricted 6-instruction writable RAM configurations listed in `classifyL1S1A2V10` under the omniscient atomic-event oracle model (every speed $D \ge 1$).
- `19,220` open `L1S1A2B2` configurations remain (primarily `vS ∈ {p, y}` with `aS ≠ vS` where writes can inject non-congruent low bits, or mixed `shrot`/`cmp` feedback loops); an unconditional superlinear deterministic abstract-RAM lower bound for unrestricted 3-SAT remains open.
