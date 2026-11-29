# Exhaustive reduction of `L2S1A1B2 C:ASLL` to the `|d| ≥ 3` two-hop shifted crossed scan

This note analyzes the writable two-load single-cycle `OPEN` class `L2S1A1B2 C:ASLL` (`720` labeled graphs, `14` fine classes, `0` prologue-branch graphs; cyclic data order `A → S → L_1 → L_2`, `off = {}`) and proves at **every admissible width $D \ge 1$** that **every** distinct-register configuration except the single `|d| ≥ 3` two-hop shifted crossed scan (`p ← p + d; M[x_2] ← p; x_1 ← M[p]; x_2 ← M[x_1]`) fails to decide ordinary ASCII DIMACS 3-CNF at any speed — and that even the remaining `|d| ≥ 3` two-hop scan keeps non-site memory completely independent of private signs throughout Lap 1 (and through 3 full laps on padded files, excluding `d = 1` at every speed).

---

## 1. Exhaustive classification of all `16,384` distinct-register `C:ASLL` configurations

Let $A: p \gets F(u, v)$, $S: M[a_s] \gets v_s$, $L_1: x_1 \gets M[a_1]$, $L_2: x_2 \gets M[a_2]$ with distinct destinations $(p, x_1, x_2)$. `asll3Reg_all_classified` in [TwoLoadOneStoreAsllReduction.lean](../lean/TwoLoadOneStoreAsllReduction.lean) proves that all $4^6 \cdot 4 = 16{,}384$ syntactic tuples fall into ten cases with **zero** uncovered cases:

1. **`a_s = p` (`mpStoreDestroysP`):** Because $S$ executes immediately between $A$ and $(L_1, L_2)$, `asll_mp_store_destroys_p` shows $M[p]$ is overwritten before either load can read it (leaving no original file reads through $p$, and as in `C:ASSL` self-addressed loads cannot recover overwritten $M[s_i]$).
2. **`a_s = c` (`fixedScratchBounded`):** The single fixed scratch cell $M[c]$ is unconditionally overwritten once per turn between iterations of $(L_1, L_2)$, wiping all history older than the immediately preceding private probe and yielding at most $(6t+6)^{12t+7} < 2^{2^t}$ truth tables for $t \ge 11$ ([SixTwoLoadFiveSlotClasses.lean](../lean/SixTwoLoadFiveSlotClasses.lean)).
3. **`a_s ∈ {x_1, x_2}`, `v_s ≠ p` (`nonPPayloadBounded`):** Every written address and value lies in $B = H \cup \{0, c\}$ ($|B| = O_P(1)$) on the translated $t$-site table-indexing family. This kills the entire bounded-payload family — **including** the 6-instruction $O(N)$ distinct-name equality hash-table (`x_1 ← M[p]; x_2 ← M[x_1]; M[x_1] ← 1; p ← p + 1`) — via $O_P(1) \ll \Omega(2^t/t^2)$ live contexts per private site ($D \ge 1$).
4. **Constant / `Cmp` ALU (`constOrCmpAlu`):** $p$ visits at most $2$ addresses.
5. **No cursor loads (`noCursorLoads`):** Neither $L_1$ nor $L_2$ queries $p$.
6. **Binary ALU with no literal (`binaryNoLitMod4OrOw`):** Since $v_s = p$ and $A$ uses two registers from $\{p, x_1, x_2\}$ (no literal!), there is **no odd literal anywhere in $A$ or $S$**: on the `00`-low-bits base, `Arith` stays $\equiv 0 \pmod 4$, `Bitwise` stays in $\{0, 3\} \pmod 4$ (and is block-constant of size $O_P(1)$), and `ShRot` stays inside the $O_P(w)$ shift/rotation orbit of $H \cup \{0\}$ ($D \ge 1$).
7. **Unary raw ALU `p ← f(x_i)` (`unaryXMarkValueOrPub`):**
   - If `a_s = x_i` and `L_i` is self-addressed `x_i ← M[x_i]`: `asll_x1_self_inc_public` proves $(p, x_i)$ evolves along the 100% public orbit $f^t(0)$, completely independent of $M$; only the other load $x_j = M[p]$ sees private data, killed at every speed by 2-bit XOR!
   - Otherwise `M[x_i] ← f(x_i)` is "Mark the value read" ([adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md)), where every written cell holds public $f(a)$ and the read/write orbit-prefix description uses $O_P((h+1)w)$ bits.
8. **Unary cursor `p ← F(p)` with `a_s = x_2` and `a_2 ∈ {x_2, c}` (`unaryPConstOrSelfL2`):**
   - If `a_2 = x_2`: `S: M[x_2] ← p` overwrites `M[x_2]` immediately before `L_2: x_2 ← M[x_2]`, forcing `x_2 = p` (100% public) and overwriting all memory on Lap 1 to public `p + d` (stabilizing by Lap 2).
   - If `a_2 = c`: `x_2` reads a single fixed cell $M[c]$ (stabilizing in $\le 2$ laps).
9. **Unary cursor `p ← p + d` with one-hop store `M[x_1] ← p`, `x_1 ← M[p]`, `x_2 ← M[x_1]` (`unaryPOneHopScan`):**
   Use the shifted crossed-scan equality family of [arbitrary-stride-private-sign-erasure.md](arbitrary-stride-private-sign-erasure.md) (choosing each marker $B_i$ so $B_i + d$ is also an untouched zero cell). Although $L_2: x_2 \gets M[x_1]$ reads Alice's still-unerased sign $M[i] = U_{u_i}$ at the erasure step $p = B_i$, **$x_2$ never feeds into $A$, $S$, or $L_1$**, and `asll_bi_erasure_bob_independent` proves that at $p = B_i$ the live register tuple is $(B_i, i, U_{u_i})$ (100% independent of Bob's input $v$!) and on step $B_i + d$ the store $M[i] \gets B_i + d$ completely erases $M[i]$. Thus Alice simply pre-checks all $k$ steps $p = B_i$ privately, sends the single earliest exit (if any) in $O(w)$ bits alongside the cut state, and Bob simulates through Lap 2 with $M[i]$ erased — excluding `unaryPOneHopScan` at **every** speed ($D \ge 1$)!
10. **Sole remaining syntactic core (`unaryPTwoHopScan`, `18` of `16,384` tuples):** `p ← p + d` ($d$ odd), `S: M[x_2] ← p`, `L_1: x_1 ← M[p]`, `L_2: x_2 ← M[x_1]`.
    - **For `d = 1` — excluded at EVERY speed ($D \ge 1$):** `asll_d1_two_hop_file_step`, `asll_d1_two_hop_enter_zero`, `asll_d1_two_hop_zero_step`, and `asll_d1_two_hop_wrap` prove that over any file $[0, L)$ with $M_0[i] \ge L$ and $M_0[a] = 0$ for $a \ge L$, Lap 1 modifies **only** $M[0] \gets L$ (with $M[L] \gets 0$ restored at wraparound), returning to $(p, x_1, x_2) = (0, L, 0)$ completely independent of all private bits! Hence Lap 2 repeats Lap 1 forever and 2-bit XOR excludes `d = 1` at every speed.
    - **For `|d| ≥ 3`:** During Lap 1 every file word $M_0[p] \ge L$ yields $x_2 = 0$, writing only to $M[0]$ and $[L, L+|d|)$ (completely independent of private bits in $[|d|, L-|d|)$), and Check 5 verifies non-site memory remains 100% independent of private bits through 3 full laps — leaving only multi-lap ($> 3 Q$) runs of the `|d| ≥ 3` two-hop crossed scan open.

---

## 2. Verification

- **Lean 4.19.0:** [TwoLoadOneStoreAsllReduction.lean](../lean/TwoLoadOneStoreAsllReduction.lean) compiles with exit `0`, zero `sorry`s, and zero warnings (`asll_mp_store_destroys_p`, `asll_x1_self_inc_public`, `asll_bi_erasure_bob_independent`, `asll_d1_two_hop_file_step`, `asll_d1_two_hop_enter_zero`, `asll_d1_two_hop_zero_step`, `asll_d1_two_hop_wrap`, `asll3Reg_all_classified`).
- **Audit:** [two_load_one_store_asll_audit.py](../audits/two_load_one_store_asll_audit.py) passes all 5 checks.
- **Standard tests:** Explicitly scoped to `L2S1A1B2 C:ASLL`; leaves `|d| ≥ 3` multi-lap 2-hop crossed scans explicitly open.
