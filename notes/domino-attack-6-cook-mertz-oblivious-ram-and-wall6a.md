# Domino Attack #6 (Cycle #2): Single-Word Cook–Mertz `O(√T log T)` Space on Oblivious RAMs & Exact Wall 6A (`(T/h) · 2^{√(h log b log log T)} > T`)

**Target Domino (Chain 6):** Extend Williams (STOC 2025, `DTIME_TM(T) ⊆ DSPACE(O(√(T log T)))` via Cook–Mertz Tree Evaluation) to unrestricted word RAMs to tip `3-SAT ∉ DTIME_RAM(O(n))` via Batch 199's linear-SAT `NSPACE` speedup `S · 2^{O(√(log T_space · log log S))}`.

**Verdict:** **GENUINE POSITIVE DISCOVERY on Oblivious RAMs (`O(√T log T)` bits, shattering `Ω(T / log T)` black pebbling!), YET BLOCKED for `3-SAT ∉ DTIME_RAM(O(n))` by Wall 6A + Wall 6B → Refined to Chain 9!**

---

## 1. Positive Discovery: `O(√T · log T)`-Bit Catalytic Space for EVERY Oblivious `T`-Step Word RAM!

Even for an oblivious `T`-step word RAM whose memory-access DAG is an explicit `(T / log T, T)`-DRG (`det_exp`) or a Paul–Tarjan–Celoni stacked superconcentrator requiring **`black(G) = Ω(T / log T)`** black pebbles:
- Group `G` into `N_blk = T / b` consecutive blocks of `b` steps.
- Define a Tree Evaluation instance where each node `(j, off)` returns ONLY the **single requested `w`-bit word** `X_{j·b + off}` (`w = O(log T)` bits, NOT all `b · w` bits of block `j`!).
- **Height:** `h ≤ T / b` (every cross-block edge points to a strictly earlier block `j' < j`).
- **Fan-in:** `d ≤ 2b` (at most `2b` cross-block single-word inputs into block `j`, ALL known non-adaptively!).
- **Cook–Mertz (2024) Space:**
  $$S_{\mathrm{CM}} = O\bigl(d \cdot w + h \cdot \log(d \cdot w)\bigr) = O\!\left(b \log T + \frac{T}{b} \log(b \log T)\right) \text{ bits}.$$
- Setting `b = √T` yields **`S_CM = O(√T · log T)` bits = `O(√T)` words** — shattering the `Ω(T / log T)` black-pebbling ceiling on oblivious word RAMs! (Verified on `det_exp` at `T = 1024, b = 32`: `h = 32, d = 25 ≤ 64` in [`audits/domino_chain6_and_8_attack.py`](../audits/domino_chain6_and_8_attack.py).)

---

## 2. Exact Two-Wall Obstruction Blocking Chain 6 from Tipping `3-SAT ∉ DTIME_RAM(O(n))`

Even on multitape Turing machines (Williams 2025) and oblivious RAMs, `DSPACE(O(√T log T))` does **NOT** tip `3-SAT ∉ DTIME_RAM(O(n))` because of **Wall 6A**:
1. **Wall 6A (Super-Exponential Time-Space Mismatch):** Batch 199's linear-SAT `NSPACE` simulation of a space-`S`, time-`T_space` machine runs in time `S · 2^{O(√(log T_space · log log S))}`, which requires **`T_space < 2^{o((log T)² / log log T)}`** to beat `T`!
   - Cook–Mertz on height `h = T / b`, fan-in `d = O(b)` runs in time `T_space = (O(b))^h = 2^{Ω(h log b)}`, while `S ≥ b = T / h`.
   - For **EVERY** `h ∈ [1, T]`:
     $$\frac{T}{h} \cdot 2^{\sqrt{h \cdot \log b \cdot \log\log T}} \gg T$$
     (confirmed across all `log_2 h ∈ {0..30}` at `T = 2^60` in [`domino_chain6_and_8_attack.py`](../audits/domino_chain6_and_8_attack.py): minimum `log_2(Time / T) = +18.83 > 0`, NEVER negative!).
2. **Wall 6B (Adaptive Indirect Addressing):** On general (non-oblivious) word RAMs, load `r` inside block `j` depends on the unmasked value of load `r - 1`, whereas Cook–Mertz holds only catalytically masked values `τ + λ · z`.

## Refined Bypass (**Chain 9**)

To tip `3-SAT ∉ DTIME_RAM(O(n))` via space compression, we need **simultaneous time–space compression**: `DTIME_RAM(T) ⊆ NSPACE_RAM(T / 2^{ω(√(log T log log T))},\ 2^{o((log T)² / log log T)})` (specifically breaking Cook–Mertz's `2^h` exponential time factor down to polynomial/quasipolynomial time!).
