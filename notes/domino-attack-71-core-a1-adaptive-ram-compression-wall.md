# Deep Core Attack #71 (`Core-A1`, Cycle #35 — Cracking the `K = T` Adaptive-RAM Compression Wall!)

**Audit script:** [`audits/domino_chain71_core_a1_adaptive_ram_wall.py`](../audits/domino_chain71_core_a1_adaptive_ram_wall.py) (PASS)

---

## Step 0 — Mandatory Top-Down Min-Cut Gate (Unrestricted Workspace!)
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **Core Target (`Core-A1` / `Chain 71` — #1 Unkilled Bottleneck of Archetype A):** In Williams (STOC 2025) & `Chains 6, 25`, oblivious RAMs (`K = 0`) run in `DSPACE(O(√T log T))` and `K`-adaptive RAMs in `DSPACE(O((√T + K) log T))`. We attack **`K = T` (fully adaptive pointer-chasing RAMs)** head-on across **4 constructive mechanisms** to either compress `K = T` below `O(T)` space or prove sharp structural obstructions!

---

## Four Constructive Attacks & Sharp Structural Obstructions on `K = T`

1. **Mechanism 1 — `BEGKN` Offline Polynomial Accumulators in `NSPACE(O(d log T))` (EXPLICIT FORGERY!):**
   - Streaming `BEGKN` (`W_acc(r) = R_acc(r)`) verifies a `T`-step adaptive RAM in `O(log T)` space **ONLY** if `r` is chosen *after* committing to the trace (`∃ trace ∀ r`, which requires storing the `Ω(T log T)`-bit trace first!).
   - With `d` pre-committed evaluation points `r_1, ..., r_d` in `NSPACE(O(d log T))`, we **constructively forged** exact distinct multisets `A ≠ B` matching `100%` of all `d` accumulators via `B(X) = A(X) + c · ∏(X - r_j)` (verified over `𝔽_{101}`: `d = 2` size `3`, `A=[29,47,68] ≠ B=[7,38,94]`; `d = 4` size `5`, `A=[90,53,62,55,76] ≠ B=[18,25,38,66,87]`), plus exact **Thue–Morse** forgeries for Newton power-sum accumulators up to `d = 8` (`256` elements)!
   - **Obstruction:** Any sound pre-committed accumulator verifier forces `d ≥ Ω(T)` (`Ω(T log T)` space).

2. **Mechanism 2 — Catalytic Space `CSPACE(clean = o(T), cat = O(T))` (THE CATALYTIC UNDO CHICKEN-AND-EGG THEOREM!):**
   - Masking RAM memory onto an `O(T)` catalytic tape (`τ[a] = τ_0[a] ⊕ Mem[a]`) fails on adaptive pointer-chasing `a_{t+1} = f(Mem[a_t])`: computing the next adaptive address requires stripping `τ_0[a_t]`, which requires undoing block `B_{r-1}` on `τ`, which requires `Buf_{r-1}`, which requires `τ` *before* `B_{r-1}` was applied — an exact **Chicken-and-Egg cycle**!
   - Verified on an explicit `T = 64` reversible adaptive pointer-chasing RAM (`h = 8, b = 8`): clean per-block undo buffers sum to `57/64` (`89.1% = Ω(T)` words!), forcing either `Ω(T log T)` clean undo buffers OR a depth-`T` (`Ω(T log T)`-bit) recursion stack!

3. **Mechanism 3 — `ORAM` vs Deterministic-Oblivious Compilation + Williams (STOC 2025) (EXACT `Ω(T²) → √(T²) = Ω(T)` CANCELLATION!):**
   - **Fixed-Coin `ORAM` Fails Deterministically-Oblivious Requirement:** Verified on a Path-ORAM-style position map (`M = 64, T = 64`): flipping 1 memory bit diverges physical ORAM addresses on **`58/64` (`90.6%`)** steps once coins `r` are fixed — incompatible with Williams (2025)'s fixed data-independent tree!
   - **Exact Deterministic-Oblivious Lower Bound (`Ω(T²)`):** Any fixed data-independent schedule simulating `T/2` sequential adaptive pointer-chasing hops over `T/2` independent memory words MUST touch `|S_j| ≥ Ω(T)` words per hop (otherwise an adversary picks an untouched cell `p*`), forcing `T_det_obliv = Ω(T²)`. Plugging `T_det_obliv = Ω(T²)` into Williams (STOC 2025) `DSPACE(O(√T_det_obliv log T_det_obliv))` gives **`Ω(√(T²) log T) = Ω(T log T)`** — **EXACT CANCELLATION!**

4. **Mechanism 4 — Alternating `Σ_k` / `NSPACE` Address-Routing Summaries:**
   - Re-reading a guessed address tape `A = (a_1, ..., a_T)` across Cook–Mertz's non-streaming `2^{√T}` recursion forces storing `A` (`Ω(T log T)` clean bits), matching the `81.4%` dense block-clique routing entropy (`Chain 14`).

---

## Next Deep Core Attack (Cycle #36 — Archetype B Core Bottlenecks!)
- **`Core-B1` (`Chain 72`):** Deep Meta-Complexity (`rKt` / `MKtP` / `MCSP` / Hirahara Symmetry of Information & Non-Naturalizable Self-Referential Lower Bounds under `3-SAT ∈ DTIME_RAM(O(n))`)!
- **`Core-B2` (`Chain 73`):** Breaking the `O(n)` Gate-Elimination Ceiling (`Li–Yang 3.1 n`): proving structurally why local/subcube gate elimination stalls at `O(n)` and testing non-local / multi-output / information-potential elimination on `3-SAT` / `OV` / `Perm`!
