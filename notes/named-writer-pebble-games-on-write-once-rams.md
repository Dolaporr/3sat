# Why named-writer pebble games on write-once RAMs cannot feed the alternation dichotomy for SAT

The seeded write-once array construction [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) proves $\mathrm{DTIME}_{\mathrm{RAM}}[T]\subseteq\mathrm{ATIME}^{\mathrm{word}}_{\mathrm{RAM}}[O(T/\log\log T)]$ by converting a $T$-step RAM into a Model-W write-once RAM of $\beta=O(T\log T/\log\log T)$ steps and playing Dymond–Tompa's batch 2-person named-writer pebble game on its in-degree-2 step DAG. It left open whether this route could be sharpened to feed the few-block alternation dichotomy [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md), which excludes linear-time DIMACS SAT from a $k$-block speedup of $J$ with $(n+s+b)\cdot L^{3k}/n^2\to 0$ (or excludes $\mathrm{NTIME}_R[n]=\mathrm{DTIME}_R[n]$ from $k=o(\log\log n)$ blocks and $s+b=O(n^2/(\log n)^\epsilon)$).

This note proves that **even if the Model-W conversion overhead $\log T/\log\log T$ were reduced to $O(1)$**, generic named-writer pebble games over Model-W step DAGs are unconditionally blocked on both fronts:

1. **Black pebbling bounds the unbounded-round batch 2-person game.** For every finite topologically ordered DAG $G$ with sink $c$,
   $$
   \mathrm{BlackPebble}(G,c)\ \le\ \mathrm{BatchGame}(G,c) + 1.
   $$
   Hence, by Paul–Tarjan–Celoni's $\Omega(T/\log T)$ black-pebbling lower bound on $T$-vertex in-degree-2 DAGs, every generic named-writer strategy on Model-W step DAGs—even with unboundedly many alternations—requires $\Omega(T/\log T)$ word placements, i.e., $\Omega(T)$ **bits** at $w=\Theta(\log T)$. No bit-priced sublinear gain is possible through generic DAG pebbling of Model-W runs.
2. **Bounded-round obstruction against the alternation dichotomy.** A single fixed 3-step-per-vertex Model-W write-once RAM evaluates any $T$-vertex in-degree-2 DAG given in topological order on its read-only input, writing every cell exactly once and never loading before writing, with exact vertex-to-step path lifting. Feeding stacked linear-size strong grates [mixed-tape-pebble-frontier.md](mixed-tape-pebble-frontier.md) (or Kalyanasundaram–Schnitger's $\Omega(T/\log R)$ DAGs) forces $\Omega(T/R)$ placements in $R$ rounds ($k=2R$ alternating blocks) and $\Omega(T/(R(1+\log R)^2))$ simultaneously for every $R\ge 1$. Because $R < L^{6R}$ for every $L\ge 2$ and $R\ge 1$, this strictly violates both Theorem 1 ($(s+b)L^{6R}/T\to 0$) and Corollary 4 ($R=o(\log\log T)$, $s+b=O(T/(\log T)^\epsilon)$) of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md).

Nothing here proves a running-time lower bound for 3-SAT. It identifies the exact structural boundary of the write-once named-writer route (Route B/C): any few-block alternating speedup capable of attacking SAT must exploit either a non-pebbling verification mechanism or a language-specific normal form whose step DAGs avoid stacked grates. [Lean proof](../lean/WriteOncePebbleBounds.lean) · [Executable audit](../audits/write_once_pebble_game_bounds.py)

## 1. Exact reduction from the batch 2-person game to black pebbling

Let $G$ be a topologically ordered DAG on $\{0,\ldots,n-1\}$, so every parent $u$ of $v$ satisfies $u<v$. In the batch 2-person pebble game (named-writer game of [ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md#5-the-normal-form-the-named-writer-game-and-the-inclusion)), a position is $(P,c,b)$ where $P$ is the set of already-pebbled vertices, $c$ is the challenged vertex, and $b$ is the remaining placement budget. Pebbler wins immediately if every parent of $c$ lies in $P$; otherwise Pebbler names a nonempty, topologically sorted list $Q=(q_1<\cdots<q_k)$ with $k\le b$, and must win from $(Q\cup P,c,b-k)$ (Challenger stays) and from $(Q\cup P,q_j,b-k)$ for every $q_j\in Q$ (Challenger jumps to $q_j$).

**Theorem 1.** If Pebbler wins from $(P,c,b)$, then starting with pebbles on $P$, one can black-pebble $c$ (keeping every vertex of $P$ pebbled throughout) using at most $|P|+b+1$ simultaneous black pebbles. Setting $P=\emptyset$ gives $\mathrm{BlackPebble}(G,c)\le\mathrm{BatchGame}(G,c)+1$.

*Proof.* First observe (`batchWin_sublist` in [WriteOncePebbleBounds.lean](../lean/WriteOncePebbleBounds.lean)) that vertices $\ge c$ in $P$ never affect whether $(P,c,b)$ is winning, because every ancestor of $c$ has index $<c$ and any move $Q$ can be filtered to $Q'=Q\cap\{0,\ldots,c-1\}$ without increasing budget (if $Q'=\emptyset$, Challenger's stay branch already wins from $P$ with budget $b-|Q|\le b$).

Now induct strongly on $b$ (`blackPebble_le_batchWin_plus_one`). In the terminal case, all parents of $c$ lie in $P$, so placing one pebble on $c$ uses $|P|+1\le |P|+b+1$ pebbles. In the move case, $Q=(q_1<\cdots<q_k)$ has $k\ge 1$, so $b'=b-k<b$. We black-pebble $q_1,\ldots,q_k$ sequentially in increasing topological order, leaving each pebbled on the board (`pebble_batch_seq`):

- When pebbling $q_j$, the board holds $P_{j-1}=P\cup\{q_1,\ldots,q_{j-1}\}$ of size $|P|+j-1$. Because $q_j<q_\ell$ for all $\ell>j$, every vertex of $Q\cup P$ strictly below $q_j$ already lies in $P_{j-1}$. By `batchWin_sublist`, $(P_{j-1},q_j,b')$ is winning. By the induction hypothesis, $q_j$ is black-pebbled from $P_{j-1}$ with peak simultaneous pebbles
  $$
  (|P|+j-1)+b'+1 \le (|P|+k-1)+(b-k)+1 = |P|+b.
  $$
- After all $q_1,\ldots,q_k$ are pebbled, the board holds $P\cup Q$ of size $|P|+k$. Applying the induction hypothesis to the stay branch $(P\cup Q,c,b')$ black-pebbles $c$ with peak simultaneous pebbles
  $$
  (|P|+k)+(b-k)+1 = |P|+b+1. \qquad\square
  $$

## 2. Exact Model-W write-once RAM embedding of arbitrary in-degree-2 DAGs

Fix a deterministic Model-W write-once RAM program $E_{\mathrm{W}}$ whose read-only input specifies a topologically ordered in-degree-2 DAG $G$ on $n$ vertices (two parent indices $u_1(v),u_2(v)<v$ per vertex $v=0,\ldots,n-1$, with a sentinel for sources). For each $v=0,\ldots,n-1$ in order, $E_{\mathrm{W}}$ executes three steps:

1. Step $3v$: load cell $u_1(v)$ (or idle if $v$ has no first parent).
2. Step $3v+1$: load cell $u_2(v)$ (or idle if $v$ has fewer than two parents).
3. Step $3v+2$: combine the loaded registers and store the result into work cell $v$.

Because $3v+2$ is injective in $v$ (`writeStep_injective`), every work cell is stored at most once; because $u<v$ implies $3u+2<3v$ and $3u+2<3v+1$ (`parent_written_before_loads`), no cell is ever loaded before it is stored. Thus $E_{\mathrm{W}}$ is 100% Model-W legal on every valid DAG input, runs in $T=3n$ steps, and every directed edge $u\to v$ of $G$ lifts to a directed path $3u+2 \to 3v+\text{slot} \to 3v+2$ in the step DAG of $E_{\mathrm{W}}$ (using the unique named-writer arc followed by at most two chronological arcs).

Any pebble placed on one of the three steps $\{3v,3v+1,3v+2\}$ can be charged to vertex $v$ of $G$, so a batch pebble strategy on the step DAG of $E_{\mathrm{W}}$ induces a batch strategy on $G$ with at most the same number of rounds and placements.

## 3. Consequences for both unbounded-round and bounded-round speedups

1. **Bit-priced ceiling at unbounded alternations.** Feeding Paul–Tarjan–Celoni's explicit $n$-vertex in-degree-2 DAGs of black-pebbling number $\Omega(n/\log n)$ into $E_{\mathrm{W}}$ gives $T=3n$ Model-W steps whose named-writer game requires $\Omega(T/\log T)$ word placements by Theorem 1. At word width $w=\Theta(\log T)$, every path guesses $\Omega(T)$ bits—confirming unconditionally that generic named-writer games on Model-W runs cannot achieve a bit-priced sublinear speedup even if the Model-W simulation overhead $\log T/\log\log T$ were eliminated completely.
2. **Failure of bounded-round named-writer games against the alternation dichotomy.** Feeding the $R$-stage concatenated strong grates of [mixed-tape-pebble-frontier.md](mixed-tape-pebble-frontier.md#several-rounds-in-the-ppst-game) into $E_{\mathrm{W}}$ gives a Model-W run of $T=\Theta(RM)$ steps whose $R$-round named-writer game ($k=2R$ alternating blocks) requires $\Omega(T/R)$ placements (and $\Omega(T/(R(1+\log R)^2))$ simultaneously for every $R\ge 1$ on the multi-scale union).
   - For Theorem 1 of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md), we need $(s+b)\cdot L^{3k}/T\to 0$ with $k=2R$. Because $R < L^{6R}$ for every $L\ge 2$ and $R\ge 1$ (`polylog_dominates_rounds`), we always have $(T/R)\cdot L^{6R}/T = L^{6R}/R > 1$, diverging for every choice of $R=R(T)\ge 1$.
   - For Corollary 4 (the native milestone $\mathrm{NTIME}_R[n]\neq\mathrm{DTIME}_R[n]$), $k=o(\log\log T)$ requires $s+b=O(T/(\log T)^\epsilon)$, whereas $T/(R(1+\log R)^2)=\omega(T/(\log\log T)^2)\gg T/(\log T)^\epsilon$.

## 4. Three standard tests and proof status

- **(a) Fast solver on a hard family?** Not applicable; this is a barrier against generic named-writer pebbling of Model-W runs, not a SAT lower bound.
- **(b) Same bound for 2-SAT?** Yes: $E_{\mathrm{W}}$ ignores its output semantics, so the graph obstruction applies equally to trivial languages realized via write-once DAGs.
- **(c) Relativization?** Holds unconditionally as a graph/pebbling lower bound on Model-W step DAGs.

**Proof status.** Theorem 1 (`blackPebble_le_batchWin_plus_one`), the Model-W legality lemmas (`writeStep_injective`, `parent_written_before_loads`), and the bounded-round exponent inequality (`polylog_dominates_rounds`) are formally checked in Lean 4 [WriteOncePebbleBounds.lean](../lean/WriteOncePebbleBounds.lean). The audit [write_once_pebble_game_bounds.py](../audits/write_once_pebble_game_bounds.py) computes exact black-pebbling and $R$-round batch-game values across chains, binary trees, pyramids, and 50 random in-degree-2 DAGs ($0$ violations of $\mathrm{BlackPebble}\le\mathrm{BatchGame}+1$) and checks Model-W legality and path lifting through a 128-node layered DAG. The asymptotic Paul–Tarjan–Celoni and stacked strong-grate lower bounds are cited from [mixed-tape-pebble-frontier.md](mixed-tape-pebble-frontier.md).

## Reproducing the checks

From `audits/`:
```sh
python3 write_once_pebble_game_bounds.py
```

From `lean/`:
```sh
lean WriteOncePebbleBounds.lean
```
