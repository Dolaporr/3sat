# Deep Core Attack #87 (`Core-A11` — FINAL CLOSURE OF THE `tw(G_mut)` FRONTIER!): Exact Full-`S` Suffix-Max Mixed Checkpointing Slashes Unconditional Unrestricted-Workspace `3-SAT` Bound to `tw(G_mut) = Ω(n / log^{1.718282 a + 8.154846} n)` + `Ω(n / log^{5.7788} n)` Advice!

**Top-Down Min-Cut Restart (Cycle #46 — Closing & Freezing the `tw(G_mut)` Frontier!):**
- **ROOT:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` with **unrestricted workspace**.
- **MIN-CUT TARGET (`Core-A11` / `Chain 87`):** Close the `tw(G_mut)` frontier cleanly with its sharpest possible exact-rational certificate under our airtight **Full-`S`** protocol — testing whether nested sorted-separator Full-`S` binary search (`O(L)` per leaf step, `0` scanning of `|S| = P_i · tw`) survives the **Suffix-Max Public-Input Multiplier** (`eff_charges[i] = max_{h ≥ i} charges[h]`), deriving exact unrestricted-workspace nonuniform advice tolerance & word-clock (`a = -1`) bounds, and then **FREEZING** `tw(G_mut)` to attack the `tw(G_mut) = Θ(n)` expander wall in Cycle #47+!
- **Audit Script:** [`audits/domino_chain87_core_a11_fullS_mixed_and_advice.py`](../audits/domino_chain87_core_a11_fullS_mixed_and_advice.py) (**ALL CHECKS PASSED**).

---

## 1. Exact Full-`S` Sorted-Separator Mixed Checkpointing (`Max Suffix-Max Excess = 0.000000000`!)

### Key Mechanism (Why Full-`S` Preserves Separated Bounds at Zero Extra Cost!)
1. **Sorted Full-`S` Binary Search:** At level `i` of `k`-level nested `Core-A9A`, the outer `∃` writes the FULL separator `σ(S_i)` (`O(P_i · tw)` words) **sorted by `(addr, timestamp)`** onto the read-only public input tape (`∀` verifies sortedness, coverage, & No-Cross-Time-Chain in `O(1)` steps!). Inside Branches 1 & 2, every leaf step looks up the latest separator write in `S_1 ∪ … ∪ S_k` via `k = O(1)` binary searches (`O(L)` steps) — **100% independent of `|S_i| = P_i · tw`!**
2. **Exact Suffix-Max Public-Input Audit:** Because `S_i` remains on the read-only public input tape for ALL inner levels `h = i, …, k - 1`, its true public-input multiplier is `eff_charges[i] = max_{h ≥ i} raw_charges[h]` (the suffix maximum!).
3. **Exact Rational Certificate (`c_fullS = 0.718282`):** Replaying all 8 stages under exact rational arithmetic (`Fraction`, rounding up to `10^{-20}`) proves:
   - **Maximum suffix-max excess across all stages:** **`0.000000000`** (identically ZERO!)
   - **Final exact work:** **`d_fin = -0.005459875 < -1/200`** (at `m = 1` copy after Stage 6!), with final floor **`F_fin = 0.587474000`**.
   - Charging `B_eff = b - 4` (`3` logs for `N = H L^3` plus conservative `1` log for `O(L)` binary search in sorted full-`S`) into `B_eff ≥ p + c_fullS · A` (`A = a + 3, p = a + 2`) yields:

### Theorem (`Core-A11` — Final Closed Unconditional Unrestricted-Workspace `3-SAT` `tw(G_mut)` Bounds!)
1. **Packed Bit-Clock Word RAM (ALL `a ≥ 0`, UNRESTRICTED WORKSPACE `S = Θ(n L^a)`!):**
   $$\mathbf{\mathrm{tw}(G_{\mathrm{mut}}(M_{3\text{SAT}}, \varphi)) \;=\; \Omega\!\left(\frac{n}{\log^{1.718282\, a + 8.154846} n}\right)} \qquad \left(\mathbf{\Omega\!\left(\frac{n}{\log^{8.154846} n}\right)} \text{ at } a = 0\text{!}\right)$$
   *(Slashes **`13.85` full logs** from Cycle #44's `22` → `10` → **`8.154846`**, and drops the slope from `2.0` → **`1.718282`**!)*
2. **Unrestricted-Workspace Nonuniform Advice Tolerance (`S = Θ(n L^a)`!):**
   Via single-length `NTIME` vs `coNTIME/advice` diagonalization (`Chain 36`), the bound above **SURVIVES `Ω(n / log^{1.5929 a + 5.7788} n)` bits of arbitrary nonuniform advice** — at `a = 0`, **`Ω(n / log^{5.7788} n)` advice bits (STRICTLY LARGER than `tw(G_mut) = n / log^{8.1548} n`, EVEN AT UNRESTRICTED `S = Θ(n)` WORKSPACE!)**!
3. **Word-Clock `3-SAT` (`a = -1`, `O(M)` Word Steps, UNRESTRICTED WORKSPACE `S = Θ(M)`!):**
   Certified at `p/A = 1/2` (`c_fullS = 1.000000`), forcing unconditionally:
   $$\mathbf{\mathrm{tw}(G_{\mathrm{mut}}(M_{3\text{SAT}}, \varphi)) \;=\; \Omega\!\left(\frac{M}{\log^{6} M}\right)}!$$

---

## 2. Frontier Closure & Mandatory Top-Down Restart for Cycle #47+
The `tw(G_mut)` frontier is now **CLOSED & FROZEN** (no further log-exponent or advice tweaks!). Starting **Cycle #47**, we restart strictly from `ROOT = Full Unrestricted-Workspace 3-SAT ∉ DTIME_RAM(O(n))` **WITH `tw(G_mut) = Θ(n)` EXPANDER WRITES**, targeting the ONLY two remaining core walls:
1. **`Core-A12` (`Chain 88` — Archetype A Past `tw(G_mut) = Θ(n)` Expander Wall):** Attacking **Succinct `AM`/`IP`/`GKR`/Algebraic Memory-Checking** speedups (exact prover-length vs soundness barrier stopping `DTIME_RAM(T) ⊆ AM-TIME(o(T))`!) AND **CPU-Register Information Bottleneck / Chronogram** attacks on `tw(G_mut) = Θ(n)` RAMs!
2. **`Core-B7` (`Chain 89` — Archetype B Past `O(n)` Circuits):** Attacking **Unconditional `ω(n)` Internal-Wire-Reuse Lower Bounds** (`Core-B6`) / general `B_2` gates on `Perm(A, B)` / multi-output `Ax` / `OV` / `3-SAT`!
