# MSB Half-Space Oblivious Reduction on Writable 1-Cycle `L1S1A2B2` Adaptive Cores (`+2,040` ALL-ISA Superlinear -> `85.55%` `L1S1A2B2` / `89.68%` Expanded Ledger)

**Batch 60 — Extending the MSB Half-Space Oblivious Technique from Read-Only `C:AAAL` to Writable 1-Cycle `L1S1A2B2`**

- **Lean 4 formalization:** [`lean/L1S1A2MsbObliviousSuperlinear.lean`](../lean/L1S1A2MsbObliviousSuperlinear.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/l1s1a2_msb_oblivious_superlinear_audit.py`](../audits/l1s1a2_msb_oblivious_superlinear_audit.py) (all 2 checks passed)

---

## 1. Main Breakthrough: Writable 1-Cycle No-Op & $O(1)$-Cell MSB Oblivious Reduction

We port Batches 57–58's **MSB Half-Space Oblivious Reduction (`Q = 2H, H = 2^m`)** directly onto the **writable** 1-cycle adaptive core of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`230,400` binary-ISA configs), proving that **all 4 arithmetic ops `{add, sub, rsub, mul}`**, **all 16 bitwise truth-table ops** (via `band`, `bor`, `bxor`, `bnot` mod `2H`), and **left shift `shl`** (at power-of-2 word widths `w ∣ H`) are 100% mod-`H`-compatible (`IsModHCompat`), and resolving **`+2,040` NEW ALL-ISA configs** (plus **`+2,688` `shl`-refined configs**) under an **omniscient atomic-event oracle**:

| Rule (`L1S1A2V5Rule`) | Store Form | Hidden State / Dirty Cells | New ALL-ISA Count | Status |
| :--- | :--- | :--- | ---: | :--- |
| `msbFixedScratchConstNoop` | `M[c] ← c` | **`0` dirty cells (`M_t = M_0` NO-OP!)**, **3-bit** hidden state `(p/H, y/H, x/H)` | **`596`** | **SUPERLINEAR** $\Omega(N \log N / \log\log N)$ |
| `msbSelfAddrConstNoop` | `M[x] ← c` | **`0` dirty cells (`M_t = M_0` NO-OP!)**, **3-bit** hidden state `(p/H, y/H, x/H)` | **`596`** | **SUPERLINEAR** $\Omega(N \log N / \log\log N)$ |
| `msbFixedScratchXStore` | `M[c] ← x` | **$\le 1$ dirty cell `M[c] ∈ {0, H}`**, **4-bit** hidden state `(p/H, y/H, x/H, M[c]/H)` | **`424`** | **SUPERLINEAR** $\Omega(N \log N / \log\log N)$ |
| `msbSelfAddrXStore` | `M[x] ← x` | **$\le 2$ dirty cells `M[0], M[H] ∈ {0, H}`**, **5-bit** hidden state | **`424`** | **SUPERLINEAR** $\Omega(N \log N / \log\log N)$ |
| **Total Batch 60 ALL-ISA** | `aS ∈ {c,x}, vS ∈ {x,c}` | **$\le 5$-bit hidden state, 100% public `(p%H, y%H, x%H)`** | **`+2,040`** | **`197,104 / 230,400 = 85.55%`** |

---

## 2. Exact Mechanisms Formalized (`L1S1A2MsbObliviousSuperlinear.lean`)

1. **Mod-`H` Compatibility Across Full Arith/Bitwise/Shift-Left (`Section 1`):**
   - `add_mod_H_compat`, `sub_mod_H_compat`, `mul_mod_H_compat` (all 4 arithmetic ops mod `2H`);
   - `band_mod_two_pow_compat`, `bor_mod_two_pow_compat`, `bxor_mod_two_pow_compat`, `bnot_mod_H_compat` (all 16 binary bitwise ops on `(m+1)`-bit words);
   - `shl_mod_H_compat` (left shift whenever `w ∣ H`, covering `+2,688` additional `shl`-refined configs).
2. **Exact No-Op Writable Collapse (`l1s1a2_msb_fixed_scratch_const_noop`, `l1s1a2_msb_self_addr_const_noop`):**
   - For `M[c] ← c`: initialize `M_0[c] = M_0[c + H] = c` and `M_0[a] ∈ {0, H}` elsewhere. Then `M[c] ← c` leaves `M_t = M_0` pointwise forever AND `M_0[a] % H = M_0[a + H] % H` for every `a`, yielding a 100% public `(p_t % H, y_t % H, x_t % H)` trace with a **3-bit** hidden state!
   - For `M[x] ← c`: initialize `M_0[0] = M_0[H] = M_0[c] = M_0[c + H] = c` and `M_0[a] ∈ {0, H}` elsewhere. Then `x_t ∈ {0, H, c}` at every step, so `M[x] ← c` NEVER modifies a single cell (`M_t = M_0` forever!) with a **3-bit** hidden state!
3. **1-Cell & 2-Cell MSB Scratch Invariants (`l1s1a2_msb_fixed_scratch_x_store`, `l1s1a2_msb_self_addr_x_store`):**
   - For `M[c] ← x` (resp. `M[x] ← x`), starting from `M_0[a] ∈ {0, H}` preserves `∀ a, M_t[a] ∈ {0, H}` forever and restricts all writes to `{c}` (resp. `{0, H}`), yielding a 100% public `(p_t % H, y_t % H, x_t % H)` trace with strictly **4-bit** (resp. **5-bit**) hidden state!
4. **Alon–Maass Superlinear Lower Bound:**
   Pairing the 100% public mod-`H` read schedule and `≤ 5`-bit hidden state (`≤ 64` states including a halted bit) with Batch 57's first-principles Alon–Maass epoch-disjoint pigeonhole theorem yields an unconditional $\Omega(N \log N / \log\log N)$ time lower bound on 1-bit-per-word MSB-encoded 3-SAT instances.

---

## 3. Updated Progress & Scientific Honesty

- `L1S1A2B2` binary-ISA resolution rises from `84.66%` (`195,064 / 230,400`) to **`85.55%` (`197,104 / 230,400`: `184,696` closed + `12,408` superlinear/quad; `31,376` adaptive + `1,920` non-local remaining)**.
- The expanded binary-ISA 6-family grand ledger rises from `89.06%` to **`89.68%` (`296,885 / 331,066`)**.
- **Honest boundary:** When `aS ∈ {p, y}` and `vS ∈ {x, c}`, writes occur across $\Theta(N)$ cells and can encode 1 bit per cell (either directly via `vS = x` or via the choice of erasing `M[a_pub]` vs `M[a_pub + H]` when `vS = c`), so those writable-array cores do NOT collapse to $O(1)$-bit hidden state and are explicitly kept in `openL1S1A2AdaptiveCoreV5`.
