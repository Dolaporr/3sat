# An affine gap insertion orbit beyond one-counter automata

Start with the two symbols $(0,1)$ over $\mathbb F_{23}$. Choose any gap with neighboring symbols $a,b$ and insert the single symbol $7b-6a+9$. Let $D$ consist of all finite descendants, including the seed. **No one-way nondeterministic one-counter automaton recognizes $D$, even with zero tests and epsilon moves.** The input to the automaton is the sequence of field elements itself. This extends the journal's comparison with finite automata. [Three-symbol nonregular example](three-symbols-suffice-for-a-nonregular-algebraic-insertion-orbit.md)

## Words of differences

Encode an edge $(a,b)$ by $g=b-a$. An insertion replaces that edge by the two differences $h(g), g-h(g)$, where $h(g)=7g+9$. Starting with the single edge 1 gives exactly the edge words for descendants. Starting at vertex 0 and taking prefix sums modulo 23 recovers the vertices in one pass with finite control.

Use the following names for residues.

| $S$ | $A$ | $B$ | $A'$ | $B'$ | $L_0$ | $R_0$ | $L_1$ | $R_1$ |
|---|---|---|---|---|---|---|---|---|
| 1 | 16 | 8 | 6 | 12 | 5 | 10 | 19 | 11 |

First retain only words over $T=\{S,A,B,L_0,R_0,L_1,R_1\}$. To see which intermediate edges could produce such a word, start with $T$ and repeatedly adjoin every residue whose two children already belong to the set. Induction on the height of the expansion tree gives exactly the residues admitting a finite expansion with leaves in $T$. The first pass adds $6,12,13$. The next adds none. The only splits within the resulting set are

$$
S\to A\,B,\quad A\to A'\,R_0,\quad A'\to L_0\,S,\quad
B\to L_1\,B',\quad B'\to S\,R_1,\quad 13\to B\,L_0 .
$$

No split from the first five types introduces 13. Each $L_i,R_i$ must remain a leaf because at least one of its children falls outside the computed set. The four child pairs, in the order $L_0,R_0,L_1,R_1$, are $(21,7),(10,0),(4,15),(17,17)$. The audit checks all 23 residues and the original vertex law on all 529 endpoint pairs. [Standalone finite audit](../audits/affine_gap_mirrors.py)

Further require that, on omitting $S,A,B$, all $L$ symbols precede all $R$ symbols. This is a regular restriction before the erasure. At any split $S\to AB$, expanding both arms creates an $R_0$ from the left arm before an $L_1$ from the right, violating the restriction. A sole expanded $A$ must expand its $A'$ and hence encloses an $S$ between $L_0,R_0$. A sole expanded $B$ gives $L_1,S,R_1$. Freezing $S$ or both arms erases to the empty word. Conversely either enclosure may be chosen at each depth and the other arm left alone. The filtered, erased image is precisely

$$
  \{L_{i_1}\cdots L_{i_m} R_{i_m}\cdots R_{i_1}
           \mid m\ge0,\ i_j\in\{0,1\}\}.
$$

## A counter cannot match the two halves

Consider a one-counter automaton with a nonnegative counter, finite control, unit changes and tests for zero. For an accepting input of length $n$ append a final drain state so that an accepting run finishes with zero counter after consuming the input. Write $q$ for the resulting state count. A shortest accepting run has height at most $q^2(n+1)^2+1$.

Indeed fix a time at its maximum height. At each positive level record the last visit to that level at or before the maximum and the first visit at or after it. Record the control state and input position at both visits. If two different levels $i<j$ have the same pair of records, splice out the two segments between the corresponding ascending and descending visits. Lower the retained central segment by $j-i$. That segment always had height at least $j$ and now has height at least $i>0$, preserving all zero tests. The splice preserves the consumed input because the positions agree at both joins. Both removed segments have positive length, contradicting shortestness. Epsilon moves are covered by the position records. Stronger shortest-path estimates are known. [Chistikov, Czerwiński, Hofman, Pilipczuk and Wehar](https://lmcs.episciences.org/5251)

Choose such a run for each typed mirror with $m$ opening symbols. At the boundary after the first $m$ symbols there are only $O_q(m^2)$ state-and-counter pairs and $2^m$ possible prefixes. Two different prefixes share a pair for large $m$. Follow the first run to that pair and then the second run to its end. This accepts a mismatched mirror.

If $D$ had a one-counter automaton, finite-state prefix sums would give one for its edge language. Finite-state product imposes the two regular filters. An automaton for the erased image guesses erased letters in epsilon steps and simulates the original automaton on them. That would recognize the typed mirrors, a contradiction. Morphic representations of context-free languages by insertion systems have a substantial prior literature. Priority for this explicit affine residue rule has not been established. [Fujioka, *Morphic characterizations with insertion systems controlled by a context of length one*](https://doi.org/10.1016/j.tcs.2012.10.003)

The mirror itself has a deterministic linear-time stack test. In the full orbit, interval parsing can test whether a vertex interval has a legal first insertion by trying each internal position and recursively checking its two subintervals. Tabulation takes cubic time for this fixed alphabet. The calculation supplies no unrestricted RAM time lower bound for orbit recognition or for SAT.


## A quadratic one-tape clock on actual vertex words

The same affine orbit unconditionally needs $\Omega(n^2)$ worst-case time on a deterministic single-head, single-tape Turing machine with its input written initially on that tape. Define the physical edge blocks $O_0=L_0$, $C_0=R_0B$, $O_1=AL_1$, $C_1=R_1$. For binary words $s,t$ of even length $m$, each containing $m/2$ ones, use the edge word
$$
 O_{s_1}\cdots O_{s_m}\;O_0^m\,S\,C_0^m\; C_{t_m}\cdots C_{t_1}.
$$
It is in the orbit exactly when $s=t$. The accepting derivation recursively wraps the inner $S$, expanding a sole $A$ or $B$ arm for each bit. A mismatch fails the typed-mirror condition above. All these strings have the same length $n=\Theta(m)$. Encode them as actual vertices by prefix summation from zero. The left block lengths and sums depend only on the counts of bits. Thus the whole central block is aligned and identical on all files. At any cut in that block, taking the left part from $(s,s)$ and the right part from $(t,t)$ gives exactly the vertex file for $(s,t)$.

For each fixed central cut the crossing sequences of all $\binom m{m/2}$ affirmative diagonal runs are distinct. Otherwise splicing the left visits from one computation and the right visits from the other yields an accepting run on a mismatch. At each crossing the arrival state and direction determine which local run to continue; writes stay with the side where they occurred. The starting head is on the left. If the common sequence has even length both runs halt on the left, and otherwise both halt on the right. The finite machine has only exponentially many crossing sequences of length below $\ell$, with a constant exponential base. On a uniformly chosen diagonal the expected number of crossings of this cut is therefore $\Omega(m)$. Summing over $\Theta(m)$ different central cuts gives an affirmative vertex file taking $\Omega(m^2)$ steps. A step crosses at most one cut. This is the classical crossing-sequence argument applied to an explicit affine orbit. A RAM checks this mirror promise in $O(n)$ operations by reading the two blocks from opposite ends. [Hennie, *One-Tape, Off-Line Turing Machine Computations*](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf)
