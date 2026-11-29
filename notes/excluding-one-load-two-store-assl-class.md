# Excluding the writable single-cycle `OPEN` class `L1S2A1B2 C:ASSL` moves the six-instruction map to `1,008/0/11`

**Theorem.** For every fixed admissible word-width coefficient $D \ge 1$ (including standard $D = 1$), no program in the writable single-cycle `OPEN` six-instruction class `L1S2A1B2 C:ASSL` (`720` labeled control graphs, `14` fine classes, `0` prologue-branch graphs) decides ordinary comment-free ASCII DIMACS 3-CNF, at any running time.

Following the exclusion of the two read-only two-load `OPEN` classes `L2S0A2B2 {C:ALAL, C:AALL}` in [excluding-read-only-two-load-two-alu-classes.md](excluding-read-only-two-load-two-alu-classes.md):
- Conceptual ledger advances from `1,007/0/12` to **`1,008/0/11`** (**98.9% of all `1,019` active classes excluded**; first writable single-cycle `OPEN` class closed at **every** admissible width $D \ge 1$).
- Only `11` `OPEN` classes remain across the entire six-instruction map: `L1S0A3B2 C:AAAL` (`1`), `L1S2A1B2 {C:ALSS, C:ASLS}` (`2`), `L2S1A1B2 {C:ALLS, C:ALSL, C:ASLL}` (`3`), `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`3`), and the two bicyclic `B3` classes (`2`).
- No time lower bound for unrestricted 3-SAT is claimed; this is a static six-instruction program-size exclusion at every speed.

---

## 1. Control structure and register partitions

Every graph in `L1S2A1B2 C:ASSL` has `L = 1`, `S = 2`, `A = 1`, `B = 2`, `off = {}`, and `prologue_branch_graphs = 0`. Single-verdict graphs are excluded by Lemma V. Every two-verdict graph enters a single simple cycle executing `(A, S_1, S_2, L)` in fixed cyclic order (with arbitrary entry point among the four data sites):
- One numerical instruction $A: p \gets F(u, v)$,
- Two stores $S_1: M[a_1] \gets v_1$ and $S_2: M[a_2] \gets v_2$,
- One load $L: x \gets M[a_L]$.

There are at most two mutable registers ($p$ and $x$), both initialized to $0$. Because **both** stores $S_1, S_2$ execute immediately between $A$ and $L$, neither store can target the upcoming load address without overwriting every original file word immediately before $L$ reads it.

1. **Coincident destinations ($p = x$, 1 mutable register; `cassl1Reg_all_covered`):**
   - If $a_L = c$ (fixed): $L$ reads at most one original cell.
   - If $a_L = p$ and $a_1 = p$ or $a_2 = p$: $S_1$ or $S_2$ overwrites $M[p]$ immediately before $L$ reads it, leaving at most one original read on the entry turn.
   - If $a_L = p$ and $a_1 = c_1, a_2 = c_2$ (two fixed scratch cells): between any two loads, both $M[c_1]$ and $M[c_2]$ are unconditionally overwritten from $p$ alone, leaving at most one effective query state per private site on the 2-site equality family ([TwoPrivateProbeSites.lean](../lean/TwoPrivateProbeSites.lean)).

2. **Distinct destinations ($p \ne x$, 2 mutable registers; `cassl2Reg_all_covered`):**
   - **Fixed load address ($a_L = c$):** Reads at most one original cell.
   - **Self-addressed load ($a_L = x$, i.e. $L: x \gets M[x]$):**
     - If $a_1 = x$ or $a_2 = x$: $M[x]$ is overwritten immediately before $L$ reads it.
     - If $a_1, a_2 \in \{c_1, c_2\}$ (both fixed scratch): both cells are overwritten every turn from $(p, x)$, and as in [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md) probing a private site $s_i \notin H \cup \{0, c_1, c_2\}$ fixes $x = s_i$ and the preceding store `M[c_j] ← p` fixes $p = s_i$, leaving at most one context per private site.
     - If $a_1 = p$ or $a_2 = p$ (and neither is $x$): if neither payload is $p$, all memory values stay in $H \cup \{0, c_1, c_2\}$; if both $a_1 = a_2 = p$, $S_1$ is dead (reduces to 5-slot `C:ASL`, where `M[p] ← p` only creates self-loop fixed points); if one store is `M[c] ← p` and the other is `M[p] ← v_p`, then on the first turn that `M[c] ← p` places a private site $s_i \notin H \cup \{0, c\}$ into $M[c]$, $p = s_i$, so `M[p] ← v_p` **already overwrites $M[s_i]$ on that same turn** (`self_load_mp_destroys_private_order1/2`) before the next turn's $L: x \gets M[x]$ can ever read $M[s_i]$.

---

## 2. Distinct registers with $L: x \gets M[p]$

It remains that $p \ne x$ and $L: x \gets M[p]$. Since $S_1, S_2$ sit immediately between $A$ and $L$:

- **Rule 3a ($a_1 = p$ or $a_2 = p$):** $M[p]$ is overwritten immediately before $L$ reads $M[p]$, leaving at most one original read.
- **Rule 3b ($a_1 = c_1$ and $a_2 = c_2$):** Both fixed scratch cells are wiped between every two loads, giving one context per private site on 2-site equality.
- **Rule 3c ($a_1 = x$ and $a_2 = x$):** $S_2$ immediately overwrites $S_1$ (and no exit path contains a `LOAD`), so $S_1$ is dead and the program reduces identically to 5-slot `C:ASL` ([writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md)).

Thus exactly one store targets $x$ (`M[x] ← v_x`) and the other targets a fixed scratch cell $c$ (`M[c] ← v_c`).

- **Rule 3d ($v_x \in \{x, c'\}$):** On the translated table-indexing family ($|H| = h = O(1)$), every write to $B \setminus \{c\}$ ($B = H \cup \{0, c, c'\}$) writes a value in $B$ (at most $(|B|+1)^{|B|} = O_P(1)$ states), while `M[c]` is unconditionally overwritten between every two loads and is therefore dead at every private probe. Translating the $t$ private sites away from $B$ yields $O_P(1) \ll \Omega(2^t/t^2)$ live contexts per private site ($D \ge 1$).

Hence $v_x = p$, i.e. the two stores are **`M[x] ← p`** (writing $p_{\mathrm{new}}$ through $x_{\mathrm{old}}$) and **`M[c] ← v_c`** ($v_c \in \{p, x, c'\}$), in either order. We exhaust all operand supports and opcodes of $A: p \gets F(u, v)$:

- **Rules 3e–3f (constant $A$ or `Cmp`):** $p$ visits at most $2$ addresses.
- **Rule 3g (unary cursor $p \gets F(p)$):** On the `00`-low-bits base, every non-translation unary op misses $\Theta(N/w)$ compulsory reads, leaving $p \gets p + d$ for an odd literal $d$. Use the shifted crossed-scan equality family of [arbitrary-stride-private-sign-erasure.md](arbitrary-stride-private-sign-erasure.md), choosing all $2k$ private sites and markers to avoid the single address $c$. By `shifted_scan_mc_off_c_identical`, at every step $p \ne c$, the store `M[c] ← v_c` leaves every cell $a \ne c$ and the loaded word $M[p]$ completely unchanged compared to the pure shifted crossed scan `M[x] ← p`. Only at the two steps $p = c$ (once on Lap 1, once on Lap 2) can `M[c]` enter $x$, contributing at most $b = 2$ exceptions across the first two laps (plus $1$ word $M[c]$ at the cut). By [arbitrary-stride-private-sign-erasure.md](arbitrary-stride-private-sign-erasure.md), $k \le s + O((b+1)w) = O_P(w)$, a contradiction at every $D \ge 1$.
- **Rule 3h (unary raw map $p \gets f(x)$):** Here `M[x] ← f(x)` is the "Mark the value read" schedule of [adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md) plus `M[c] ← v_c`. Whenever $L$ reads $M[c]$ (so $p = c$):
  - if $v_c = p$, $L$ always reads $c$ (`mark_value_mc_vp_reads_c`);
  - if $v_c = c'$, $L$ reads $c$ or $c'$ (`mark_value_mc_vc_reads_seed`);
  - if $v_c = x$ (with `M[c] ← x` after `M[x] ← p`, or $x_{\mathrm{old}} \ne c$), $L$ reads $x_{\mathrm{old}}$ satisfying $f(x_{\mathrm{old}}) = c$, which immediately traps the continuing execution in the 1-cycle $(p, x) = (c, x_{\mathrm{old}})$ forever (`mark_value_mc_vx_traps_forever`).
  Hence `M[c]` adds at most two fixed seeds $\{c, c'\}$ to the $O_P((h+1)w)$-bit orbit-prefix description of [adaptive-five-slot-prefixes-without-a-clock.md](adaptive-five-slot-prefixes-without-a-clock.md), contradicting the parity-pin expander splice at every $D \ge 1$.
- **Rule 3i (binary `Bitwise` on $(p, x)$, no literal in $A$):** On the bounded-alphabet base, partition the $w$ bit positions into at most $2^{h+2}$ classes by their column tuples in $H \cup \{0, c'\}$. Every initial register, original word, and written literal is constant on each class, and every binary Boolean gate preserves bit equality across positions in the same class (`bitwise_preserves_bit_eq`). By induction $p$ takes at most $2^{2^{h+2}} = O_P(1)$ values total, missing $\Theta(N/w)$ compulsory reads.
- **Rule 3j (binary `ShRot` on $(p, x)$, no literal in $A$):** With $p$ as data, $p_0 = 0$ stays $0$ forever. With $x$ as data and $p$ as count, same-direction shifts and rotations compose additively (`shr_compose`, `shl_mod_compose`, `shr_ge_width_zero`, `shl_ge_width_zero`, and identically for `sar`, `rol`, `ror`), so by induction all register and memory values remain inside the $(h+2)(w+1) = O_P(w)$ shifts/rotations of $H \cup \{0, c'\}$, missing $\Theta(N/w)$ compulsory reads.
- **Rule 3k (binary `Arith` on $(p, x)$, no literal in $A$):**
  - If $F$ is multiplication ($p \gets p \cdot x$), $p_0 = 0$ forces $p = 0$ after the first `A`, reading at most one original cell.
  - If $v_c \in \{p, x\}$ or $v_c = c' \equiv 0 \pmod 4$, every memory word stays $\equiv 0 \pmod 4$ on the `00`-low-bits base, missing residues $1, 2, 3 \pmod 4$.
  - If $v_c = c' \in \Lambda$ ($c' \not\equiv 0 \pmod 4$, $|c'| = O_P(1)$) and $F \in \{p+x, p-x, x-p\}$, use a `00`-low-bits compulsory-read base with $N \le Q/16$ (so every metadata/literal address $c \in \{0, N, w\} \cup \Lambda$ satisfies $|c| < Q/16$) and every original file word in $[Q/8, Q/2)$ (with header word $M_0[0] \approx Q/8$, so $2 M_0[0] \in (Q/8, Q/2)$).
    - If $c \not\equiv 0 \pmod 4$, $p$ stays $\equiv 0 \pmod 4$ and never hits $c$.
    - If $c \equiv 0 \pmod 4$, $c \ne 0$: entry at $A, S_1$ traps at $(0, 0)$ immediately; entry at $L$ (or $S_2$ right before $L$) reads $h_0 = M_0[0] \in [Q/8, Q/2)$, after which $p - x$ hits $q = -h_0$, $p + x$ hits $q = 2 h_0$, and $x - p$ bounces on $\{0, h_0\}$.
    - If $c = 0$: if `M[0] ← c'` runs before `M[x] ← p`, entry away from $L$ overwrites $M[0] \gets 0$ and traps at $(0, 0)$, while entry at $L$ reads $h_0$ and traps identically (for $x - p$, entering the 2-cycle $(0, c') \leftrightarrow (c', c')$); if `M[0] ← c'` runs after `M[x] ← p`, `x - p` traps in $(0, c') \leftrightarrow (c', c')$, `p - x` either hits $-c'$ (zero outside file) or reads one original word $h_r$ at $r = -c'$ and jumps to $q = r - h_r$, and `p + x` overwrites $M[c'] \gets c'$ before reading it, then hits $2c'$ (either zero outside file or reading one original word $h$ and jumping to $q = 2c' + h$).
    - In every case, once $p$ lands on a zero cell $q \notin [0, L) \cup \{0, c\}$ (with $-q \notin [0, L) \cup \{0, c\}$ for $x - p$), `arith_zero_trap_add_sub` and `arith_zero_trap_revSub` prove that $p$ is permanently trapped in $\{q\}$ or $\{q, -q\}$ forever — after reading at most **one** original file word!

All cases fail at all sufficiently large lengths. $\square$

---

## 3. Verification and standard tests

- **Pure Lean 4.19.0 formalization:** [OneLoadTwoStoreAsslExclusion.lean](../lean/OneLoadTwoStoreAsslExclusion.lean) compiles with exit code `0`, zero `sorry`s, and zero warnings (`cassl2Reg_all_covered`, `cassl1Reg_all_covered`, `self_load_mp_destroys_private_order1/2`, `mark_value_mc_vp_reads_c`, `mark_value_mc_vc_reads_seed`, `mark_value_mc_vx_fixed_point`, `mark_value_mc_vx_traps_forever`, `bitwise_preserves_bit_eq`, `shr_compose`, `shl_mod_compose`, `shr_ge_width_zero`, `shl_ge_width_zero`, `arith_zero_trap_add_sub`, `arith_zero_trap_revSub`, `shifted_scan_mc_off_c_identical`).
- **Executable audit:** [one_load_two_store_assl_audit.py](../audits/one_load_two_store_assl_audit.py) passes all 5 checks: (1) TSV cross-check (`720` labeled, `14` fine, `0` prologue-branch, leaving `11` `OPEN` classes); (2) exhaustive check of all `8,748` `p ≠ x` and `8` `p = x` configurations (`0` uncovered); (3) all-4-entry-point trap audit across `Q = 512, L = 40` (`Arith` max `1/40`, `Bitwise` max `2/40`, `ShRot` max `3/40`); (4) 2-lap simulation of Case 3g across `204` `(d, c, vc, order)` configurations verifying exact off-`c` equivalence to the `b = 2` exception model and 100% 2-lap private-sign erasure; (5) Case 3h fixed-seed collapse and `v_c = x` 1-cycle trap verification.
- **Standard tests:** Program-size exclusion at every speed for every admissible $D \ge 1$ (not an unrestricted-RAM superlinear lower bound); passes the same three standard checks as [writable-five-slots-without-a-clock.md](writable-five-slots-without-a-clock.md).
