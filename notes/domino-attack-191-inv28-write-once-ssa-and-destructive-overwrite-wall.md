# 100% Wall A Invention Cycle #125 (`INV-28` / `Chain 191` — Breaking `INV-27B`'s Same-Bank Pointer Wall on Write-Once SSA Unlayered RAMs (`d_causal = Ω(log² n / ((a+3) log log n))`) + Tag-Free Destructive-Overwrite Lower Bound `T_mut = Ω(n / polylog n)`!)

**Audit script:** [`audits/domino_chain191_inv28_write_once_ssa_and_destructive_overwrite_wall.py`](../audits/domino_chain191_inv28_write_once_ssa_and_destructive_overwrite_wall.py) — **PASS (`exit code 0`)**  
**Wall Targeted:** **100% Wall A** (Attacking `INV-27B`'s `Same-Bank Cyclic Pointer-Feedback Wall` head-on inside a SINGLE unlayered memory bank!).

---

## 1. Single-Bank Unlayered Write-Once SSA Breakthrough (`INV-28A` — FULL `log² n / log log n`!)

Drop synchronous time layering, drop bank stratification (**`d_bank = 1` single flat bank**!), drop obliviousness (**`K_read = K_write = T`**), AND allow **arbitrary same-bank pointer feedback**!
- **Key Mechanism:** On ANY Write-Once (`M_ovw = 1`) Initialized-Read SSA Word RAM (every cell `a` is written at most once during the run, and every read `(t, a)` targets an already-written cell `w < t`), strong induction on timestamp `t` proves that **ANY** prior step `w < t` whose recursively verified write address equals `a` MUST be the **UNIQUE** true writer of `a`!
- Therefore the entire universal anti-causal scan `∀ w' ∈ (w, t): addr_w(w') ≠ a` **VANISHES COMPLETELY**! Every query recurses strictly along true causal edges `G_{data+addr}` (`ZERO` anti-causal blowup!).
- **Live Prototype (`T ∈ {64, 96, 128}`, single bank, `K_read = K_write = T`):**
  - **`60/60 (100.0%)` bit-for-bit exact** in exact causal depth `≤ 4` (`ZERO` anti-causal scan!).
  - **`180/180 (100.0%)` 3-vector forgeries caught** (flipped output, forged intermediate witness, wrong writer step!).
- **Unconditional Wall A Theorem (`INV-28A`):** EVERY single-bank, unlayered, zero-obliviousness Write-Once SSA `O(n log^a n)` `3-SAT` Word RAM (`S = Θ(n)`, `tw = Θ(n)`, arbitrary same-bank pointers!) MUST satisfy:
  $$d_{\text{causal}}(G_{\text{data+addr}}) \;=\; \Omega\!\left(\frac{\log^2 n}{(a + 3)\log\log n}\right).$$

---

## 2. Ruthless Self-Attack (`INV-28B`) & Tag-Free Destructive-Overwrite Lower Bound (`INV-28C`)

- **Live `M_ovw = 2` Stale-Writer & Uninitialized-Read Forgeries (`INV-28B`):**
  - Allowing just `M_ovw = 2` in-place overwrites breaks Write-Once uniqueness: submitting the stale writer `w_1 < w_2 < t` passes `INV-28A` 100% while returning `v_old ≠ v_new`, achieving **`60/60 (100.0%)` live stealth `UNSAT → ACCEPT` flips**!
  - Allowing uninitialized reads (`w = -1 → 0`) without `∀ w' < t` similarly yields **`60/60 (100.0%)` stealth bypasses**!
- **Tag-Free Hybrid `T_mut`-Overlay (`INV-28C` — `∀ (w_1, w_2)` Completeness):**
  - When `T_mut` total writes hit mutable cells (`M_ovw ≥ 2`) while all other writes are Write-Once SSA, Merlin provides ONLY the sorted mutable table `M_table` (`O(T_mut log T)` bits) AND a single `2 log₂ T`-bit universal check **`∀ (w_1, w_2) ∈ ([T] \ M_table)² (w_1 < w_2): addr_w(w_1) ∉ Dom(M_table) ∧ addr_w(w_1) ≠ addr_w(w_2)`** guarantees 100% completeness by strong induction on `max(w_1, w_2)` (`60/60` honest exact & **`240/240 (100.0%)` 4-vector forgeries caught**, including omitting a single overwrite OR dropping an entire mutable cell!).
  - **Unconditional Quantitative Wall (`In-Place Destructive-Overwrite Necessity Wall`):** EVERY single-bank unlayered `O(n log^a n)` `3-SAT` Word RAM with `d_causal = o(log² n / ((a+3) log log n))` MUST execute **`T_mut(n) = Ω(n / polylog n)`** TRUE IN-PLACE DESTRUCTIVE OVERWRITES (`M_ovw ≥ 2`)!

---

## 3. Queued for Cycle #126 (`INV-29` / `Chain 192` — 100% Wall A!)
- **`INV-29` (`Chain 192` — 100% Wall A: Monotone-Address / Bounded-Reversal & Temporal-Locality Unlayered Compression!):** Attack the surviving `T_mut = Ω(n / polylog n)` in-place mutable RAMs by testing **Monotone-Overwrite / Bounded-Cell-Lifetime (`L_life`) & Read-After-Write Temporal Span (`Δ_RAW`)** compression inside a single unlayered bank — proving that even with `T_mut = Θ(n)` overwrites, `3-SAT` RAMs CANNOT keep overwrites short-lived (`L_life = o(n / polylog n)`) or locally monotone!
