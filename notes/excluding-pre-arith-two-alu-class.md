# Excluding `L1S0A3B2 C:AAL pre:A` via alternating parity and double time-reversal mirrors

**Theorem.** At the standard logarithmic word width $D = 1$ ($w = 16\lceil\log_2(N+2)/16\rceil$), no program in the six-instruction class `L1S0A3B2 C:AAL pre:A` (`1,440` labeled control graphs, `864` two-verdict graphs) decides ordinary comment-free ASCII DIMACS 3-CNF, at any running time.

Together with the previously closed `1,003` classes in the `1,019`-class six-instruction control map, this moves the conceptual ledger from `1,003/2/14` to **`1,004/1/14`**, leaving only the single `REDUCES` class `L1S1A2B2 C:AAL pre:S` (`480` labeled, `288` two-verdict).

## Control reduction and non-surviving operand pairs

Every two-verdict graph in `L1S0A3B2 C:AAL pre:A` has two binary branches (`B = 2`), zero `STORE`s (`S = 0`), a single `LOAD` (`L = 1`), and three numerical instructions—two on the unique simple cycle (`C:AAL`) and one in the branch-free prologue (`pre:A`). By the `B2` branch-free prologue lemma ([six two-load five-slot classes](excluding-six-two-load-five-slot-classes.md)), `pre:A` executes once deterministically before entering the cycle, producing a public initial register word $c_0 \in \mathbb{Z}_Q$ computed from $\{0, N, w\} \cup \Lambda$ while leaving memory unmodified.

1. **Register aliasing and cases 1–4a.** Because memory is read-only ($S = 0$) and $c_0$ is fixed at length $N$, every subcase of [the read-only five-instruction theorem](read-only-five-instructions-on-ordinary-sat.md) outside Case 4b carries over unchanged:
   - $\le 2$ distinct mutable cycle registers, Case 1 (`A_p` ignores old $p$), Case 4a (`A_y` ignores old $y$, or `A_p` is shift/rotation with $p$ as count): ruled out by the translated-probe criterion $M \le (w+1)hQ$ at $1 \le D < 2$.
   - Case 2 (`A_p` depends only on $p$ and fixed words): public unary orbit equality proof at every $D \ge 1$.
   - Case 3 (`A_p` uses $p, x$): on a `0 mod 8` base, arithmetic (`+`, `-`, `revSub`, `*`) keeps $p \bmod 8$ in $\le 2$ residues; every binary bitwise gate $B(p, x)$ evolves the low three bits by the fixed unary map $g(b) = B(b, 0)$ (with $g^3 = g$), visiting $\le 2$ residues; shifts, rotations, moves, and comparisons visit $O(hw)$ addresses.
   - Case 4a (`A_y` bitwise, shift, rotation, move, or comparison; or `A_p` move, comparison, or shift with $p$ as data): $y$ takes $O(2^{2^{h+2}} + hw)$ values or $p$ takes $O(w)$ values, contradicting the private-probe bound or compulsory reads.
2. **Reduction to two cyclic orderings and five pairs.** The sole remaining form has three distinct mutable destinations: `L` writes $x \gets M[p]$, `A_y` writes $y \gets G(y, x)$ with $G \in \{y+x, y-x, x-y, y\cdot x\}$, and `A_p` writes $p \gets F(p, y)$ with $F \in \{p+y, p-y, y-p, p\cdot y\}$ or one of the $16$ binary bitwise gates $B(p, y)$.
   - **Mod-8 elimination (`ord1_arith_non_survivor_misses_mod8`, `ord1_bit_misses_mod8_*`, `ord2_*`, `zero_y0_misses_mod8`):** On any `0 mod 8` base, from every $(p_0, y_0) \in (\mathbb{Z}_8)^2$, every $(G, F)$ pair outside the five pairs
     $$\mathcal{S}_5 = \{(y+x, p+y),\ (y+x, p-y),\ (y-x, p+y),\ (y-x, p-y),\ (x-y, y-p)\}$$
     closes its mod-8 orbit within 18 steps and visits at most `4` of the `8` residue classes modulo `8`. Moreover, if $y_0 \equiv 0 \pmod 8$ (which includes `pre:A` writing $p$, or writing $x$ with entry before `L` or `A_p`), every $(G, F)$ pair visits at most `2` residues modulo `8`.
   - Thus we may assume $(G, F) \in \mathcal{S}_5$ and `pre:A` initializes an odd $y_0$ (either directly into $y$, or into $x$ before `A_y` on the entry partial turn). All three cycle entry points reduce to entering `L` at $(p_1, y_1)$ with $p_1 \in \{0, y_0, -y_0\}$ and $y_1 = \pm y_0$.

## Ordering 2 (`L → A_p → A_y`): alternating-parity trap

In cyclic ordering `L → A_p → A_y`, the update at the cut before `L` is $(p, y) \mapsto (F(p, y), G(y, M[p]))$. Unlike Ordering 1, this map is **non-bijective** when $M[p] \bmod 2$ depends on $p \bmod 2$.

Construct a comment-free ASCII DIMACS 3-CNF of word length $W = w/8$ in which every even word starts with an even byte (`'p' = 0x70` at word `0`, `' ' = 0x20` at every body even word) and every odd word starts with an odd byte (`'1' = 0x31` at word `1` for the clause count, `'1' = 0x31` or `'-' = 0x2d` at every body odd word), with $\Theta(N/w)$ compulsory sign-edit clauses whose sensitive literal sits at the odd word (`"1  0   \n"` vs. `"-1 0   \n"`). Outside $[0, L)$, $M[p] = 0$ is even.

Define the Lyapunov budget $\Phi(p \bmod 2, y \bmod 2)$ by $\Phi(0, 0) = 0$, $\Phi(0, 1) = \Phi(1, 1) = 1$, and $\Phi(1, 0) = 2$. Lean's `runOrd2Alt_budget_bound` proves that for all five pairs $(G, F) \in \mathcal{S}_5$ and every trace length $n$,
$$\Phi(\text{state}_t) + \mathbf{1}[p_t \text{ odd and } p_t < L] \le \Phi(\text{state}_{t-1}).$$
Specifically, $(0, 0)$ is an absorbing even-address trap, and any hit of an odd input cell from $(1, 1)$ immediately transitions to $(0, 0)$. Hence any run visits at most **2** odd input words in total, missing almost all $\Theta(N/w)$ compulsory odd sign-edit words. This eliminates Ordering 2 at every width $D \ge 1$.

## Ordering 1 (`L → A_y → A_p`): double time-reversal mirrors

In cyclic ordering `L → A_y → A_p`, the update is $(p, y) \mapsto (F(p, G(y, M[p])), G(y, M[p]))$, which is a bijection on $\mathbb{Z}_Q^2$ for every memory $M$—no absorbing trap is reachable from outside. The five pairs in $\mathcal{S}_5$ reduce to three second-order time-reversible recurrences on $\mathbb{Z}_Q$:
- **Standard map (`+M`):** $(y+x, p+y)$ and $(y-x, p-y)$ satisfy $p_{t+1} - 2p_t + p_{t-1} \equiv +M[p_t] \pmod Q$.
- **Negated standard map (`-M`):** $(y-x, p+y)$ and $(y+x, p-y)$ satisfy $p_{t+1} - 2p_t + p_{t-1} \equiv -M[p_t] \pmod Q$.
- **Alternating map (`xy_yp`):** $(x-y, y-p)$ satisfies $p_{t+1} + 2p_t + p_{t-1} \equiv M[p_t] \pmod Q$.

### Time-reversal mirror theorems (`PreArithTwoAluExclusion.lean`)

1. **Standard maps (`standard_mirror_retraces`, `standard_double_mirror_confined`).** With involution $\mathrm{rev}(p, y) = (p, -(y + \sigma M[p])) \bmod Q$, $\mathrm{step}(\mathrm{rev}(\mathrm{step}(s))) = \mathrm{rev}(s)$. Whenever a state hits a **mirror** ($y_{T+1} \equiv 0 \pmod Q$), $\mathrm{step}(s_T) = \mathrm{rev}(s_T)$, so the orbit retraces its exact addresses backward: $p_{T+1+k} \equiv p_{T-k} \pmod Q$. With both a forward mirror and a backward mirror (`s_back` with $y = 0$), the infinite orbit is periodic of period $2(T+1)$ and every address ever visited lies in $\{p_0, \dots, p_T\}$.
2. **Alternating map (`alt_mirror_retraces`, `alt_double_mirror_periodic`).** With involution $\mathrm{rev}_{\mathrm{alt}}(p, y) = (p, M[p] - y) \bmod Q$, hitting a mirror $(M[p_T] - y_T) \equiv 0 \pmod Q$ at $p_T \in [1, L)$ sends $p_{T+1} = -p_T \in [L, Q)$ (where $M[-p_T] = 0$), which bounces back on the very next step to $(p_T, 0) = \mathrm{rev}_{\mathrm{alt}}(s_T)$ and retraces backward. With both mirrors, the orbit has period $2T+4$ and visits only $\{p_0, \dots, p_T\}$ inside $[0, L)$.

### Exact `pre:A` rational-form construction at $w = 2^{r+4}$, $N = 2^{w-15}$

Choose $w = 2^{r+4}$ ($r \ge 2$) and $N = 2^{w-15}$ bits ($B = 2^{w-18}$ bytes, $L = B/W = Q / (32768\,w)$ words). By `standard_width_power_of_two`, $16 \mid w$, $2^{w-16} < N+2 \le 2^w$ (so the standard width formula equals $w$ at $D = 1$), and $w \mid N$. Because $N = Q/2^{15}$ and $w = 2^{r+4}$ are powers of two with $w \mid N$, inspecting every binary ALU operation on $\{0, N, w\} \cup \Lambda$ shows that every odd $y_0$ computable by a single `pre:A` instruction has the rational-plus-small form
$$y_0 \equiv \frac{j \cdot Q}{2^k} + c_0 \pmod Q, \qquad 0 \le k \le K_P = O_P(1),\quad |c_0| = O(w).$$
Set $M[0] = \text{"p"} \cdot \text{" "}^{W-1}$ (`0x2020...2070`), which satisfies $255\,M[0] \equiv +20368 \pmod Q$ by `rep255_mul_255` (or `"p cnf "` + `'3'`s when word `1` must also be free inside `<num_vars>`). Take $r$ large enough that $Q / (255 \cdot 2^s) > 4L$ where $s = 8\lceil \max(k, 15)/8\rceil$.

Every planted word $W_i \in \{\text{'1'}, \dots, \text{'9'}\}^W$ is embedded at its target word address $a_i$ inside a disjoint 5-word tautology clause `" <v_i> -<v_i> 1 0\n"` (where `<v_i>` is the $W$-digit decimal variable $W_i$, declared via `<num_vars> = 10^W - 1`), leaving satisfiability and clause count unchanged. Using $K = 75$ words of the form
$$W_i = b_i \cdot \frac{Q - 1}{255} + \mathrm{top}_i \cdot \frac{Q}{2^s} + \mathrm{low}_i, \qquad b_i \in [0\text{x}33, 0\text{x}37],$$
with each top/low offset byte in $[-2, +2]$ so every byte of $W_i$ lies in $[0\text{x}31, 0\text{x}39]$:
- $\sum b_i$ spans width $75 \cdot 4 = 300 > 255$, matching any residue mod `255` (canceling $M[0]$'s $32/255$ fraction);
- $\sum \mathrm{top}_i$ matches any residue mod $2^s$, with a $\pm 1$ buffer on `(W_0, W_{K-1})` ensuring every partial denominator is even for `(x-y, y-p)` so every hop has even hitting time $t_i$ and updates $y \mapsto y - W_i$ without sign flips;
- $\sum \mathrm{low}_i$ matches the exact $O(w)$ residual, with a $\pm 2^{24}$ byte-3 buffer on `(W_0, W_{K-1})` forcing strictly increasing forward addresses in $(0, L/4)$ and strictly decreasing backward addresses in $(L/2, L)$, all separated by $> 100$ words.

By `rational_step_no_early_hit`, no intermediate step $1 \le t < d$ enters $[0, L)$ along any hop. Thus the entire infinite execution stays inside at most $2K + 1 = 151$ input words, missing all remaining $\Theta(N/w)$ compulsory sign-edit clauses. This rules out every program in `L1S0A3B2 C:AAL pre:A` at width $D = 1$.

## Verification

- Lean 4.19.0 proof (core + `Std`, zero `sorry`, zero warnings): [PreArithTwoAluExclusion.lean](../lean/PreArithTwoAluExclusion.lean)
- Executable audit (TSV check, exhaustive mod-8 & Ordering 2 parity check, 36-case $w = 2048$ double-mirror verification, full $W = 2$ step-by-step cycle closure, and concrete DIMACS parser check): [pre_arith_two_alu_exclusion_audit.py](../audits/pre_arith_two_alu_exclusion_audit.py)
