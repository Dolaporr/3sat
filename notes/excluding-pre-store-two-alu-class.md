# Excluding `L1S1A2B2 C:AAL pre:S` closes all 1,005 `REDUCES` classes in the six-instruction map (`1,005/0/14`)

**Theorem.** At the standard logarithmic word width $D = 1$ ($w = 16\lceil\log_2(N+2)/16\rceil$), no program in the six-instruction class `L1S1A2B2 C:AAL pre:S` (`480` labeled control graphs, `288` two-verdict graphs) decides ordinary comment-free ASCII DIMACS 3-CNF, at any running time.

This closes the **final** remaining `REDUCES` class in the `1,019`-class six-instruction control map:
- Conceptual ledger advances from `1,004/1/14` to **`1,005/0/14`** (**98.6% of all `1,019` classes excluded**; **100% of all `1,005` `REDUCES` classes closed**; **100% of the one-site slice** and **100% of the five-slot-schedule slice** closed).
- Only the `14` `OPEN` multi-cycle / writable-cycle six-instruction classes from `audits/six_slot_control_classes.tsv` remain open.

## Control reduction, mod-8/mod-16 filtering, and Ordering 2

Every two-verdict graph in `L1S1A2B2 C:AAL pre:S` has two binary branches (`B = 2`), one `LOAD` (`L = 1`), two arithmetic sites (`A = 2`) on the unique simple cycle (`C:AAL`), and one `STORE` in the branch-free prologue (`pre:S`). By the `B2` branch-free prologue lemma ([six two-load five-slot classes](excluding-six-two-load-five-slot-classes.md)), `pre:S` executes once deterministically before entering the cycle, performing `M[a*] ← v*` with $a^*, v^* \in \{0, N, w\} \cup \Lambda$ while all registers start at $0$ (except immutable $N, w$).

1. **Register aliasing and Cases 1–4a.** Adding the single planted payload $v^*$ to the raw reply alphabet ($h' = h + 1$) and skipping the at most one translation where $a^*$ hits a private site extends the translated-probe bound ($M \le (w+1)(h+1)Q$, $1 \le D < 2$) and the public-orbit equality proof ($D \ge 1$) to $\le 2$ cycle registers, Case 1, Case 2, and Case 4a unchanged. For Case 3 (`p ← F(p, x)`), arithmetic `+`, `-`, `*`, `revSub` with a single planted cell are already ruled out mod 8 ([three pre:S classes](excluding-three-pre-store-classes.md), [pre:A, pre:S](excluding-pre-arith-pre-store-class.md)), and Lean's `case3_bitwise_preS_misses_mod8` verifies that all $16$ binary bitwise gates $B(p, x)$ reach at most `4` of `8` residue classes mod 8 from $p_0 = 0$ for every $(a^*, v^*) \in (\mathbb{Z}_8)^2$.
2. **Mod-8 filtering and `a* = n` mod-16 lockout.**
   - On a `0 mod 8` base, if $v^* \equiv 0 \pmod 8$ (covering $v^* \in \{0, N, w\}$ and all $8 \mid c$) or if $(G, F)$ lies outside the $15$ pairs
     $$\mathcal{S}_{15} = \{y+x,\ y-x,\ x-y\} \times \{p+y,\ p-y,\ y-p,\ p \oplus y,\ \neg(p \oplus y)\},$$
     the cursor visits at most `4` of `8` residues modulo `8`. Hence $v^* = c \in \Lambda$ is a fixed nonzero program literal ($|c| = O_P(1)$) with $v^* \not\equiv 0 \pmod 8$, and $(G, F) \in \mathcal{S}_{15}$.
   - **Eliminating $a^* = N$ (`mod16_lockout_never_hits_n`).** Choose odd byte length $B$ (appending one trailing space byte in the zero-padded last word), so $N = 8B \equiv 8 \pmod{16}$, on a `0 mod 16` base (`M[0]` starts with `'p' = 0x70 ≡ 0 mod 16`, every body word starts with `' ' = 0x20` or `'0' = 0x30`, and `0` outside $[0, L)$). For all $15$ pairs in $\mathcal{S}_{15}$ starting at $(0, 0)$, `(p mod 16, y mod 16)` remains inside `{(0, 0), (15, 0)}` forever and **never** reaches $p \equiv 8 \pmod{16}$. Thus $a^* = N$ is impossible, leaving $a^* \in \{0, w\} \cup \Lambda$ ($|a^*| = O_P(w)$ or $Q - O_P(1)$).
3. **Ordering 2 (`L → A_p → A_y`) alternating-parity trap (`ord2_odd_aStar_bound`, `ord2_even_aStar_bound`).**
   - If $a^*$ is **odd**, use the alternating-parity base (`M[even]` even, `M[odd]` odd, with $\Theta(N/w)$ compulsory odd sign-edit words). Starting from $(0, 0)$, the Lyapunov budget `budgetOddAStar` caps compulsory odd input visits at `0` (for arithmetic/XOR) and `<= 1` (for XNOR).
   - If $a^*$ is **even**, use the flipped alternating-parity base (`M[odd]` even everywhere, `M[even \ {0, a*}]` odd, with $\Theta(N/w)$ compulsory even sign-edit words). Even $a^*$ never modifies any odd address, and `budgetEvenAStar` caps compulsory even input visits at `<= 2` (for arithmetic/XOR) and `<= 1` (for XNOR).
   - Thus Ordering 2 fails at every width $D \ge 1$.

## Ordering 1 (`L → A_y → A_p`): four closed-orbit families covering all 15 pairs

Every remaining pair $(G, F) \in \mathcal{S}_{15}$ in Ordering 1 belongs to one of four explicit families, each admitting an $O_P(1)$-cell closed periodic orbit from $(p_0, y_0) = (0, 0)$ (avoiding $a^*$ whenever $a^* \ne 0$, and respecting $M[0] = v^*$ whenever $a^* = 0$):

1. **Family A — Five standard-map pairs $\{(y\pm x, p\pm y), (x-y, y-p)\}$.**
   Because $(p_0, y_0) = (0, 0)$ is *already* a backward mirror ($y_0 = 0$), a single `75`-word forward mirror (`standard_double_mirror_confined`, `alt_double_mirror_periodic` of [PreArithTwoAluExclusion.lean](../lean/PreArithTwoAluExclusion.lean)) closes the entire infinite orbit at $(0, 0)$ within $\le 76$ cells of $[0, L)$. When $a^* \ne 0$, shifting the byte-3 drift buffer (`buf_b3 ∈ {1, 2}`) avoids the single address $a^*$.
2. **Family B — Four difference-recurrence pairs $\{(y\pm x, y-p), (x-y, p\pm y)\}$.**
   All four satisfy $p_{t+1} - p_{t-1} \equiv \pm M[p_t] \pmod Q$. By `diff_step_rev_duality`, `-M` is the exact time-reverse of `+M` (under coordinate swap), so any closed orbit of `+M` identically closes `-M`. By `diff_bounce_two_step`, while $p_{\text{odd}} \in [L, Q)$, $p_{\text{even}}$ remains pinned and $p_{\text{odd}}$ advances by $+M[p_{\text{even}}]$.
   - For $a^* = 0$, $v^* = c$ ($|c| = O_P(1)$): setting $M[i] = U = (Q-1)/5 = 0\text{x}33\dots33$ ($5U \equiv -1 \pmod Q$) on $\{1, \dots, |c|\}$ (inside multi-word `<num_vars>` blocks) and $\{L-|c|, \dots, L-1\}$ with $|c| \mid (Q - L)$ closes `(0, 0)` in at most $2|c| + 1 = O_P(1)$ cells.
   - For $a^* \ne 0$: setting $M[0] = 0\text{x}20\dots2070$ ($255 M[0] \equiv +20368$), $M[20368] = W_2 = 0\text{x}33\dots3323333$ ($5 W_2 \equiv -327681$), and stepping $20368$ down to $0$ in $8$ hops of $-2546$ via $W_{\text{step}} = 0\text{x}33\dots333136$ ($5 W_{\text{step}} \equiv -2546$) closes `(0, 0)` in **17 cells** total (shifting $M[0]$ or one hop if $a^*$ coincides with any of those 16 nonzero addresses).
3. **Family C — Four XOR/XNOR bouncing pairs $\{(y\pm x, p\oplus y), (y\pm x, \neg(p\oplus y))\}$.**
   By `xor_step_rev_duality`, `(y-x, p^y)` is the exact time-reverse of `(y+x, p^y)`; by `xnor_arith_conjugacy`, `(y±x, ~(p^y))` is algebraically conjugate via $\tilde y = \neg y = -1 - y$ to `(y∓x, p^y)` starting at $(0, -1)$. By `xor_bounce_two_step`, outside $[0, L)$ each two steps leave $p = a$ pinned and advance $y \mapsto y + M[a]$.
   - For $a^* \ne 0$: with $M[0] = 0\text{x}20\dots2070$, $W_1 = 0\text{x}33\dots3337$ ($5 W_1 \equiv +19$), $W_2 = 0\text{x}33\dots3323333$ ($5 W_2 \equiv -327681$), and $W_3 = 0\text{x}39\dots39$ ($85 W_3 \equiv -19$), `four_cell_xor_xnor_identities` certifies the exact **4-cell closed orbits** $\{0, 51, 20368, b_1\}$ (XOR, with $b_1 \equiv 16 \pmod{64}$) and $\{0, 45, 20367, b_1\}$ (XNOR, with $b_1 \equiv 15 \pmod{64}$), with $7$ alternative $(c_1, W_1, W_3)$ choices to dodge any single $a^*$.
   - For $a^* = 0$, $v^* = c$ ($c \not\equiv 0 \pmod 8$): Lean's `xor_a0_table_mod32` and `xnor_a0_table_mod32` certify a carry-free universal **3- or 4-cell closed orbit** $\{0, c, c_1, b_1\}$ for every residue $c \bmod 32$ ($8 \nmid c$), embedding $c, c_1$ inside multi-word `<num_vars>` digit blocks.
4. **Family D — Two time-reversible XOR/XNOR mirror pairs $\{(x-y, p\oplus y), (x-y, \neg(p\oplus y))\}$.**
   Lean's `xym_xor_mirror_periodic` and `xym_xnor_mirror_periodic` prove that `(0, 0)` is already a backward mirror for both pairs (period $2T+2$ for XOR with forward mirror $y' = 0$, and period $2T+3$ for XNOR with forward mirror $y' = Q-1$, returning via $(Q-1, 0) \to (0, 0)$). Shrinking $y$ via `U + b0 + 256*b1` ($5 W \equiv -1 + 5(b_0 + 256 b_1)$) plus at most one mod-5 shift word from $\{0\text{x}32\dots32, 0\text{x}39\dots39, 0\text{x}36\dots36, 0\text{x}34\dots34\}$ hits the forward mirror in $\le 15$ cells (valid identically at every $W \ge 4$).

In every case the infinite execution visits only $O_P(1)$ words of $[0, L)$, missing almost all $\Theta(N/w)$ compulsory sign-edit clauses. This rules out every program in `L1S1A2B2 C:AAL pre:S` at width $D = 1$, completing the exclusion of all `1,005` `REDUCES` classes.

## Verification

- Lean 4.19.0 proof (core + `Std`, zero `sorry`, zero warnings): [PreStoreTwoAluExclusion.lean](../lean/PreStoreTwoAluExclusion.lean)
- Executable audit (TSV check, Case 3 bitwise mod-8, Ordering 2 alternating-parity, mod-16 lockout, and exact closed-orbit verifications for Families B, C, and D): [pre_store_two_alu_exclusion_audit.py](../audits/pre_store_two_alu_exclusion_audit.py)
