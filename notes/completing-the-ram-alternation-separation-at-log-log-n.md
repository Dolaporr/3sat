# Completing the unconditional RAM alternation separation $A_{\mathrm{RAM}}\notin\mathrm{DTIME}_{\mathrm{RAM}}[o(N\log\log N)]$

The seeded write-once array note [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) proved $\mathrm{DTIME}_{\mathrm{RAM}}[T]\subseteq\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(T/\log\log T)]$ on the native-band RAM ($w(m)=12\lceil\log_2(m+2)\rceil$, $m\le T\le m^6$), and left three explicit gaps before claiming its unconditional RAM time separation **Consequence (A)** (the journal's target (U)):

1. **Paul–Tarjan–Celoni / Dymond–Tompa recurrence solution** (Section 11): cited from Dymond–Tompa without re-derivation.
2. **Complete width bookkeeping for Consequence (A)** (Section 6): simulating a decider $D$ at guest width $w(N)\le 2w(n)$ inside a diagonal opponent $E$ at host width $w(n)$ with $O(1)$ overhead per step.
3. **Instrumented word steps and sparse bit-scan table** (Section 11): the earlier simulators counted memory probes and used Python integers rather than half-word limb Barrett reductions and the $B$-cell sparse bit-scan table.

This note closes all three gaps with Lean 4.19.0 formalizations and executable audits, yielding a self-contained proof of the unconditional log-word RAM separation:
$$
A_{\mathrm{RAM}}\ \notin\ \mathrm{DTIME}_{\mathrm{RAM}}\bigl[o(N\log\log N)\bigr],
\qquad
\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(N)]\ \not\subseteq\ \mathrm{DTIME}_{\mathrm{RAM}}\bigl[o(N\log\log N)\bigr].
$$
This separates deterministic from word-priced alternating RAM time (with unbounded alternations). It does **not** separate $\mathrm{NTIME}_{\mathrm{RAM}}[n]$ from $\mathrm{DTIME}_{\mathrm{RAM}}[n]$ and gives no superlinear bound for 3-SAT; the companion note [named-writer-pebble-games-on-write-once-rams.md](named-writer-pebble-games-on-write-once-rams.md) proves why generic named-writer pebbling on write-once RAMs cannot feed the few-block alternation dichotomy for SAT. [Seeded write-once array](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) · [Recurrence Lean proof](../lean/DymondTompaPebbleRecurrence.lean) · [Width & Barrett Lean proof](../lean/NativeBandWidthSimulation.lean) · [Executable audit](../audits/native_band_width_and_barrett_audit.py)

## 1. Self-contained proof of the $O(e/\log_2 e)$ 2-person pebble game bound

Let $G$ be any topologically ordered in-degree-2 DAG on $n$ vertices with $e$ edges (and **arbitrary out-degree**). For each cut $t\in\{0,\ldots,n\}$, let $L(t)$ count edges with both endpoints $<t$, $R(t)$ count edges with both endpoints $\ge t$, and $D(t)=e-L(t)-R(t)$ count crossing edges from $<t$ to $\ge t$. Since $L(0)=0\le R(0)$, $L(n)=e>0=R(n)$ (for $e\ge 1$), and $L(t+1)\le L(t)+2$ by in-degree $\le 2$, the last index $t^*<n$ with $L(t^*)\le R(t^*)$ satisfies (`balanced_edge_split` in [DymondTompaPebbleRecurrence.lean](../lean/DymondTompaPebbleRecurrence.lean)):
$$
2L(t^*)\le e-D(t^*), \qquad R(t^*+1)\le L(t^*)+1 \implies 2R(t^*+1)\le e-D(t^*)+2.
$$

In the batch 2-person pebble game on $G$, Pebbler begins by placing **one** pebble on vertex $v_{t^*}$ (which immediately satisfies every outgoing edge of $v_{t^*}$, regardless of out-degree!). Let $d=D(t^*)$ and $k=\lfloor\log_2 e\rfloor$ (for $e\ge 1024$, so $k\ge 10$). The remaining edges decompose into $G_1=\{0,\ldots,t^*-1\}$ ($L(t^*)$ edges), $G_2=\{t^*+1,\ldots,n-1\}$ ($R(t^*+1)$ edges), and at most $d$ crossing edges from $G_1$ to $G_2$ (plus the $\le 2$ incoming edges of $v_{t^*}$ from $G_1$).

- **Case 1 ($d\le 3e/k$).** Pebbler places pebbles on all $\le d$ source endpoints of the crossing edges in $G_1$. Whichever vertex Challenger selects ($v_{t^*}$, a crossing source in $G_1$, or staying in $G_2$), the remaining active sub-DAG has at most $e/2+1$ edges. Thus
  $$
  q(e)\ \le\ q(\lfloor e/2\rfloor+1) + \lfloor 3e/k\rfloor + 1.
  $$
- **Case 2 ($d > 3e/k$).** Pebbler does **not** pebble the cut. Instead, Pebbler plays the optimal $G_2$-strategy (treating crossing edges as sources), costing at most $q(\lfloor(e-d)/2\rfloor+1)$ placements. If Challenger ends at a vertex $w\in G_2$ with unpebbled parents across the cut, there are at most two such parents $u_1,u_2\in G_1$; Pebbler places pebbles on $\{u_1,u_2\}$ ($+2$ placements) and plays the optimal $G_1$-strategy (costing at most $q(\lfloor(e-d)/2\rfloor)$ placements). Together with the initial pebble on $v_{t^*}$,
  $$
  q(e)\ \le\ 2\,q\bigl(\lfloor(e-d)/2\rfloor+1\bigr) + 3.
  $$

**Theorem 1 (`pebble_recurrence_bound`).** Any function $q:\mathbb N\to\mathbb N$ satisfying $q(e)\le e$ for $e<1024$ and the two-case recurrence above for $e\ge 1024$ obeys
$$
q(e)\ \le\ \frac{12\,e}{\lfloor\log_2 e\rfloor}
\qquad\text{for every }e\ge 1024.
$$

*Proof sketch (fully checked in Lean 4 without real numbers).* Using $3e/k$ instead of $2e/k$ absorbs even a drop of two in $\lfloor\log_2 e'\rfloor$ when $e'\ge 2^{k-2}$: $(1-3/k)/(k-2)=(k-3)/(k(k-2))<1/k$ (`case2a_step`). When $e'<2^{k-2}$ and $e'\ge 1024$, monotonicity of $2^{m+1}/m$ for $m\ge 2$ (`pow2_div_mono`) gives $q(e')\le 12\cdot 2^{k-2}/(k-3)=3\cdot 2^k/(k-3)\le 3e/(k-3)$, so $2q(e')+3\le 6e/(k-3)+3\le 12e/k$ (`case2b_step`). Case 1 gives $(6e/k)\cdot k/(k-1)+3e/k+1\le 12e/k$ for $k\ge 10$ (`case1_step`). For a $\beta$-step in-degree-2 named-writer DAG ($e\le 2\beta$), this supplies $O(\beta/\log\beta)$ placements directly, with no external citation to Paul–Tarjan–Celoni's recurrence solution.

## 2. Complete width bookkeeping for Consequence (A)

Recall from [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md#6-consequences): the diagonal $J\in\mathrm{DTIME}_R[O(n^2)]$ has an alternating program $\pi_J$ halting on all branches within $s(n)=O(n^2/\log\log n)$ word steps at width $w(n)=12\lceil\log_2(n+2)\rceil$. Suppose a deterministic native-band program $D$ decides $A_{\mathrm{RAM}}=\{(\pi,x,1^h):\pi\text{ accepts }x\text{ in }\le h\text{ steps at width }w(|x|)\}$ in time $f(N)=o(N\log\log N)$. Define a deterministic program $E(x)$ at host width $w(n)$ that simulates $D$ on the virtual input $Y=(\pi_J,x,1^{s(n)})$ of bit length $N=\Theta(n^2/\log\log n)$:

1. **Two host limbs per guest word (`guest_width_le_two_host`).** For all sufficiently large $n$, $N+2\le (n+2)^2$, which implies $w(N)\le 2w(n)$ identically. Every $w(N)$-bit guest word of $D$ therefore fits in two $w(n)$-bit host words $(\mathrm{lo},\mathrm{hi})$ (four base-$H$ digits with $H=2^{w(n)/2}$).
2. **$O(1)$-step arithmetic and Knuth Algorithm D division.** Addition (`two_limb_add_exact`), subtraction, bitwise operations, shifts, comparisons, and schoolbook low-$w(N)$-bit multiplication on four base-$H$ digits each take $O(1)$ host instructions. Unsigned division of a 4-digit guest dividend by a $\le 4$-digit guest divisor uses Knuth's Algorithm D with native $w(n)$-bit (2-digit by 1-digit) host division, performing at most $4$ quotient-digit iterations and at most $2$ correction decrements per digit—strictly $O(1)$ host instructions per guest division.
3. **Constant-depth 4-level radix trie (`half_width_pow_ge_sixth`, `trie_fits_in_host_memory`).** Split each $w(N)$-bit guest address into four $w(n)/2$-bit chunks. Allocate blocks of $H=2^{w(n)/2}$ cells for internal trie nodes and $2H$ cells for leaf blocks storing $(\mathrm{lo},\mathrm{hi})$, starting at root offset $H$ (with $0$ as the null/unallocated sentinel, requiring zero initialization in zero-initialized host memory). Each guest load or store visits at most $4$ levels and allocates at most $5H$ cells. Since $H=2^{w(n)/2}\ge (n+2)^6$ while $D$'s runtime satisfies $T=f(N)=o(n^2)$, we have $5T+1 < H$ for all large $n$, so $(5T+1)H < H^2=2^{w(n)}$: the entire trie fits inside $E$'s host address space with an $\Omega(n^4)$ safety factor and $O(1)$ host steps per guest memory access.
4. **$O(1)$-step virtual input words.** On a guest read of input word $j$ of $Y=(\pi_J,x,1^{s(n)})$, $E$ computes the bit range $[j\,w(N),(j+1)w(N))$: bits inside the fixed prefix $\pi_J$ come from constant immediates, bits inside $x$ span at most $3$ packed words of $E$'s own read-only input (extracted by $O(1)$ shifts and masks), and bits inside $1^{s(n)}$ are synthesized directly by bitmasks.

Hence $E$ simulates $D(Y)$ in $O(f(N))=o(N\log\log N)=o(n^2)$ host steps at width $w(n)$, deciding $J(x)$ within $n^2$ steps on all sufficiently long inputs and contradicting the deterministic diagonal $J$. Since $A_{\mathrm{RAM}}\in\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(N)]$ by a universal alternating interpreter, this completes the proof of $A_{\mathrm{RAM}}\notin\mathrm{DTIME}_{\mathrm{RAM}}[o(N\log\log N)]$.

## 3. Formal Barrett bound and instrumented word steps

The remaining audit items of [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md#11-what-is-not-proved) are also checked:

- **Exact Barrett reduction proof (`barrett_lower_bound`, `barrett_upper_bound`):** Formalized in Lean 4 that for $2^{k-1}<p<2^k$, $\rho=\lfloor 2^{2k}/p\rfloor$, $z<p^2$, $z_1=\lfloor z/2^{k-1}\rfloor$, and $\hat q=\lfloor z_1\rho/2^{k+1}\rfloor$, we have $\hat q p\le z < (\hat q+3)p$, so exactly two conditional subtractions of $p$ yield $z\bmod p$ with constant step count.
- **Instrumented audit ([native_band_width_and_barrett_audit.py](../audits/native_band_width_and_barrett_audit.py)):**
  - Verified 6,007 4-digit Knuth Algorithm D divisions (including the add-back corner cases and all four divisor-digit lengths) with 0 mismatches.
  - Verified 500 random 4-level radix trie guest loads/stores against a reference map and exact virtual word synthesis of $(\pi_J,x,1^s)$ with 0 mismatches.
  - Instrumented the seeded Model-W write-once array with half-word limb Barrett step counts and the sparse $B$-cell bit-scan table $\mathrm{TAB}[2^i]=i$ (`u & -u`) across all six workload families (`uni`, `rep`, `ap`, `cons`, `hot`, `absent`), observing 0 W-violations, 0 read errors, and maximum word-step ratio $35.68$ per operation per level.

## Reproducing the checks

From `audits/`:
```sh
python3 native_band_width_and_barrett_audit.py
```

From `lean/`:
```sh
lean DymondTompaPebbleRecurrence.lean
lean NativeBandWidthSimulation.lean
```
