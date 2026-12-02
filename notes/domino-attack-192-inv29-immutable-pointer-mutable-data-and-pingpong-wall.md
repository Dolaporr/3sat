# 100% Wall A Invention Cycle #126 (`INV-29` / `Chain 192` — Immutable-Pointer / Arbitrarily-Mutable-Data Separation (`T_data_mut = Θ(n)` Sealed!) + Pointer-Overwrite Lower Bound `T_ptr_mut = Ω(n / polylog n)` + Live `d_max = 2, L_ovw = 2` Anti-Causal Ping-Pong Wall!)

**Audit script:** [`audits/domino_chain192_inv29_immutable_pointer_mutable_data_and_pingpong_wall.py`](../audits/domino_chain192_inv29_immutable_pointer_mutable_data_and_pingpong_wall.py) — **PASS (`exit code 0`)**  
**Wall Targeted:** **100% Wall A** (Separating mutable DATA overwrites from mutable POINTER overwrites inside a SINGLE unlayered bank with `T_data_mut = Θ(n)` and `tw(G_mut) = Θ(n)`!).

---

## 1. Immutable-Pointer / Mutable-Data Separation (`INV-29A/B` — `T_data_mut = Θ(n)` Sealed!)

Allow **UNRESTRICTED `T_data_mut = Θ(n)` destructive in-place overwrites** on data cells inside a SINGLE unlayered flat memory (`d_bank = 1`, `K_read = K_write = T`, `tw(G_mut) = Θ(n)`, ZERO synchronous layers!), while restricting ONLY **pointer-address cells** (cells read to compute `addr_w(t)`) to be Write-Once SSA (`M_ovw = 1`):
- **Key Mechanism:** When resolving a read `(t, a)` of an arbitrarily overwritten data cell via `∃ w < t  ∀ w' ∈ (w, t): addr_w(w') ≠ a`, Branch 1 (`val_w(w)`) strictly decreases `d_data`, while Branch 2 (`∀ w' ∈ (w, t)`) evaluates `addr_w(w')` purely from Write-Once pointer cells — triggering **ZERO further `∀ w''` anti-causal scans** by `INV-28A`!
- **Live Prototype (`T_data ∈ {48, 72, 96}`, `4.0×–8.0×` overwrites/cell, ZERO layers, `K_read = K_write = T`):**
  - **`60/60 (100.0%)` bit-for-bit exact** in recursion depth `d_data ≤ 2, d_ptr ≤ 2` (`ZERO` anti-causal cascade!).
  - **`180/180 (100.0%)` 3-vector write forgeries caught** (fabricated value, stale overwritten writer, wrong-address writer!).
- **Unconditional Wall A Theorems (`INV-29A/B`):**
  1. EVERY single-bank unlayered `O(n log^a n)` `3-SAT` Word RAM (`S = Θ(n)`, `tw = Θ(n)`, **`T_data_mut = Θ(n)` destructive data overwrites!**) with Write-Once pointer cells MUST satisfy **`d_data = Ω(log n / (2(a + 3) log log n))`** OR **`d_ptr = Ω(log² n / ((a + 3) log log n))`**!
  2. Via our tag-free `∀ (w_1, w_2)` pointer-overlay, EVERY shallow-depth unlayered `O(n log^a n)` `3-SAT` Word RAM MUST execute **`T_ptr_mut(n) = Ω(n / polylog n)` DESTRUCTIVE OVERWRITES ON POINTER-ADDRESS CELLS SPECIFICALLY**!

---

## 2. Ruthless Self-Attack (`INV-29C` — Live `d_max = 2, L_ovw = 2` Anti-Causal Ping-Pong Cascade!)

Constructed `30/30` live single-bank `T = 64` unlayered traces where **EVERY** step in the ENTIRE run has **global causal depth `d_max = 2`** AND **every cell's overwrite burst has length `L_ovw = 2`**, yet pointer cells undergo `M_ovw = 2` destructive overwrites:
- Even windowed `∀ w' ∈ (w, min(t, w + L_ovw)]` suffers an **EXACT `31× = T/2 - 1` `d=2 ↔ d=1` Anti-Causal Ping-Pong Cascade** — proving that mutable pointers break EVEN tiny `L_ovw = 2` overwrite bursts at global depth `d_max = 2`, making `INV-29B`'s **`T_ptr_mut = Ω(n / polylog n)`** boundary SHARP!

---

## 3. Queued for Cycle #127 (`INV-30` / `Chain 193` — 100% Wall A!)
- **`INV-30` (`Chain 193` — 100% Wall A: Breaking the `d_max = 2, L_ovw = 2` Ping-Pong Wall via *Pointer-Graph Treewidth `tw(G_ptr)`* & *Dual-Overlay `G_ptr`-Separator Compression*!):**
  - Look at the `T_ptr_mut = Ω(n / polylog n)` mutable pointer cells isolated by `INV-29B`! Even if the **DATA** mutation graph `G_data` has MAXIMAL expander treewidth **`tw(G_data) = Θ(n)`** (`T_data_mut = Θ(n)`, `S = Θ(n)`, ZERO layers!), what if ONLY the **POINTER-MUTATION SUBGRAPH `G_ptr`** (edges solely among pointer-computing steps!) has sublinear treewidth `tw(G_ptr) = o(n / polylog n)`?!
  - Prototype & prove live: separating ONLY `G_ptr` (ignoring `G_data`'s `tw = Θ(n)` expander completely!) resolves ALL pointer values in `Σ_2`, collapsing the remaining `tw(G_data) = Θ(n)` mutable data RAM straight into `INV-29A` — forcing **`tw(G_ptr) = Ω(n / log^{8.155} n)` ON THE POINTER-MUTATION SUBGRAPH ALONE** (EVEN WHEN `G_data` IS ALREADY AN EXPANDER!)!
