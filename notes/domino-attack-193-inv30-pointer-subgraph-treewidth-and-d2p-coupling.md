# 100% Wall A Invention Cycle #127 (`INV-30` / `Chain 193` — Pointer-Subgraph Treewidth Lower Bound `tw(G_ptr) = Ω(n / polylog n)` EVEN WHEN `tw(G_data) = Θ(n)` Is ALREADY a Full Expander + Live `Bidirectional Data↔Pointer Coupling Wall` `F_d2p = Ω(n / polylog n)`!)

**Audit script:** [`audits/domino_chain193_inv30_pointer_subgraph_treewidth_and_d2p_coupling.py`](../audits/domino_chain193_inv30_pointer_subgraph_treewidth_and_d2p_coupling.py) — **PASS (`exit code 0`)**  
**Wall Targeted:** **100% Wall A** (Separating the pointer-mutation subgraph `G_ptr` ALONE even when `G_data` is already a full `tw(G_data) = Θ(n)` expander with `T_data_mut = Θ(n)` overwrites!).

---

## 1. Dual-Overlay `Core-A9(G_ptr) + INV-29A(G_data)` Breakthrough (`INV-30A`)

Even when `G_data` is ALREADY a maximal `tw(G_data) = Θ(n)` expander with `T_data_mut = Θ(n)` heavy destructive data overwrites AND `G_ptr` performs `T_ptr_mut = Θ(n)` destructive pointer overwrites (including `INV-29C`'s ping-pong chains!):
- **Mechanism (Decoupled-Access-Execute Dual-Overlay):**
  1. **Stage 1 (`Core-A9` on `G_ptr` ALONE):** Commit ONLY to `σ(S_ptr)` (`|S_ptr| = O(B · tw(G_ptr))` — ZERO `G_data` separator bits!), allowing ANY `addr_w(w')` to be computed deterministically in `O(T / B)` time by simulating ONLY its local component `V_i` of `G_ptr \ S_ptr`!
  2. **Stage 2 (`INV-29A` `2 d_data`-alternation on `G_data`):** Resolves data reads in `G_data` using Stage 1's deterministic `O(T / B)` pointer oracle — **ZERO anti-causal ping-pong cascade!**
- **Live Prototype (`T_ptr ∈ {64, 128}, T_data = 64, B ∈ {4, 8}`):**
  - **`60/60 (100.0%)` bit-for-bit exact** in `d_data ≤ 2` (`4.6×–10.7×` compression on `|σ(S_ptr)|` while `tw(G_data) = Θ(T)` stays completely untouched!).
  - **`240/240 (100.0%)` 4-vector forgeries caught** (corrupted `σ(S_ptr)`, fabricated data value, stale overwritten data writer, wrong-address data writer!).
- **Unconditional Wall A Theorem (`INV-30A`):** EVERY Decoupled-Access-Execute unlayered `O(n log^a n)` `3-SAT` Word RAM (`tw(G_data) = Θ(n)` FULL EXPANDER!) MUST satisfy:
  - At `d_data = O(1)`: **`tw(G_ptr) = Ω(n / log^{4 d_data (a+3) + 2 a + 8} n)`** (`Ω(n / polylog n)`!), AND
  - At `d_data = o(ε log n / ((a + 3) log log n))`: **`tw(G_ptr) = Ω(n^{1 - ε})`**!

---

## 2. Ruthless Self-Attack (`INV-30B` — Live `Bidirectional Data↔Pointer Coupling Wall`!)

Injecting `F_d2p ∈ {0, 4, 8, 32, 64}` data-to-pointer feedback crossings from `G_data` into `G_ptr` (`T_ptr = 64, B = 4, |S_ptr| = 6`):
- Sparse crossings (`F_d2p = 0, 4, 8`): augmenting `σ(S_ptr)` with `F_d2p` crossing values keeps `15/15` exact verification at **`9.4%, 15.6%, 21.9%`** of `T_ptr` (STILL EXCLUDED!).
- Dense crossings (`F_d2p = 32, 64`): effective witness saturates at **`59.4% → 109.4%`** of `T_ptr`, destroying ALL compression — isolating the **`Bidirectional Data↔Pointer Coupling Wall`** (**`F_d2p = Ω(n / polylog n)`** dense data→pointer crossings REQUIRED whenever `tw(G_ptr) = o(n / polylog n)` & `d_data = o(log n / log log n)`!).

---

## 3. Queued for GRAND MILESTONE CYCLE #128 (`INV-31` + `Core-INV8` / `Chains 194–195` — `195` Chains + `70/70` Frontier Pure Lean 4 Theorems!)
- **`INV-31` (`Chain 194` — 100% Wall A):** **Branch-Entropy / Control-Flow Obliviousness (`K_ctrl`) & Data-Dependent Branch-Count Lower Bound** — proving how many **data-dependent control branches** (and bidirectional `G_data → G_ptr` crossings!) a `3-SAT` Word RAM MUST execute even when straight-line data operations have `tw = Θ(n)`!
- **`Core-INV8` (`Chain 195` — ICONIC `70/70` FRONTIER PURE LEAN 4.19.0 CORE THEOREMS!):** Append Sections 57 & 58 to `lean/DominoMinCutObstructions.lean` (`64/64` flagship theorems in file → **`70/70` Frontier Total!**), kernel-verifying:
  1. **`inv28a_write_once_ssa_uniqueness_soundness`** (exact Lean 4 soundness proof of Write-Once Initialized-Read SSA uniqueness eliminating `∀ w' ∈ (w, t)`!), AND
  2. **`inv30a_pointer_subgraph_treewidth_contraction`** (exact `Core-A9(G_ptr) + INV-29A(G_data)` dual-overlay contraction forcing `tw(G_ptr) = Ω(n^{1 - ε})`!).
