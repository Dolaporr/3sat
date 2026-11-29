# A packed scan for random consistent signs on dense proper wirings

Let $m=3q$ occurrence slots specify $q$ triples of names. Each triple contains three different names. Repeated triples count with multiplicity. Fix the wiring, write $v$ for the number of names, and give each occurrence an independent fair polarity. For every fixed $A>0$, if $v\le A\sqrt{m/\ln m}$, a deterministic test taking $O(m)$ word-RAM steps detects a refutation with probability at least

$$1-\exp[-m^{1-o(1)}].$$

The estimate is uniform over these wirings. With that probability the input has a refutation supported on $O_A(\ln m/\ln\ln m)$ rows. An exact deterministic solver consequently has expected $O(m)$ steps even when the product permutation in the two-matching experiment is conditioned on all source triples being proper and its edge signs are conditioned on cycle consistency. On the canonical packed file this is $O(N/w)$ for encoded length $N$ and word size $w=\Theta(\log N)$. The probability concerns independent occurrence polarities before their projection to consistent edge signs. A source with prescribed polarities is a different distribution. [Encoding and packed parsing](random-signs-on-the-two-matching-sat-files.md)

## The test

For each name $x$ and each $b\in\{0,1\}$, keep the rows containing $x$ whose $x$-literal is false at $x=b$. Delete that literal in each retained row. Call the resulting 2-CNF $L_{x,b}$. If its implication graph puts a literal in the same strongly connected component as its negation, every satisfying assignment must set $x=1-b$. Reject when the two values are excluded for some $x$. A clause contributes to exactly three of the graphs. For each hub, keep a list of its incident rows and use a timestamp array indexed by name to initialize only its active neighbors when building the two implication graphs. The incidence lists, all graph initializations and all component searches together cost $O(m)$. The test is sound on every signed proper wiring. [Aspvall, Plass and Tarjan, 1979](https://doi.org/10.1016/0020-0190(79)90002-4)

## Packing refutable subformulas independently of signs

Consider any residual set of at least $q/2$ rows. If one unordered scope occurs at least eight times, use eight copies. There is a signing of those rows with one forbidden triple for each of the eight truth patterns. Under that signing either value of any hub in the scope leaves all four forbidden patterns on the two remaining names. The test rejects. In an implementation grouping repeats, the forbidden-pattern mask accumulates by bitwise OR in a common ordering of names. Repeated equal masks forbid a pattern only once.

Otherwise every scope occurs at most seven times. Some hub $x$ occurs at least $m/(2v)$ times. Its simple undirected link, with the other two names as endpoints of each edge, has at least $m/(14v)$ distinct edges and at most $v-1$ vertices. Repeatedly delete vertices of degree less than the initial number of edges divided by the initial number of vertices. A nonempty subgraph survives, by counting deleted edges. Its minimum degree $D$ is at least $m/(14v^2)\ge \ln m/(14A^2)$.

Put $r=\lceil\ln(v+1)/\ln(D/2-1)\rceil+2$ for sufficiently large $m$. In any remaining graph of minimum degree at least $D/2$, the breadth-first ball of radius $r$ from any vertex contains a cycle of length at most $2r+1$. Otherwise tree expansion inside the ball would exceed $v$ vertices. A non-tree edge and its two tree paths to their common ancestor give the short cycle. In particular $r=O_A(\ln m/\ln\ln m)=o(D)$.

Find such a cycle $C$ and delete its vertices temporarily. Some vertex of $C$ has a neighbor $u$ outside $C$. The degree loss is at most $2r+1$. Find a second cycle inside the radius-$r$ ball about $u$ in the remaining graph. Join $C$ to this cycle by the edge to $u$ followed by a shortest path from $u$ to the second cycle, trimmed at the first meeting. This gives two disjoint simple cycles and a path between them with no internal vertex on either cycle. It uses at most $5r+3$ edges. Delete this entire subgraph and repeat once. At every breadth-first search only $O(r)$ vertices have been removed, so the remaining minimum degree is still at least $D/2$. Choose one physical row for each link edge of the two resulting vertex-disjoint subgraphs.

To sign one such pair of cycles as an unsatisfiable 2-CNF, take the path endpoint $a$ on its first cycle. Ordered around that cycle, the clauses

$$
(a\lor u_1),\quad(\neg u_1\lor u_2),\quad\ldots,\quad(\neg u_{h-1}\lor u_h),\quad(\neg u_h\lor a)
$$

force $a=1$. On the other cycle flip both occurrences of its endpoint $z$ to force $z=0$. Sign the path edges as implications directed from $a$ to $z$. The resulting 2-CNF is unsatisfiable. Reinsert a positive hub literal on every row of the first subgraph and a negative hub literal on every row of the second. Whichever value $x$ takes, one unsatisfiable 2-CNF is present in its link.

In either multiplicity case a set of at most $B=C_A\ln m/\ln\ln m$ rows has a prescribed signing that forces the test to reject. Remove only the chosen rows and repeat until fewer than $q/2$ rows remain. This produces at least $q/(2B)$ row-disjoint certificates. For independent occurrence polarities each specific signing occurs with probability at least $8^{-B}$. Their occurrence events are independent even if names coincide across certificates. Hence the probability of missing all prescribed signings is at most

$$\exp[-q\,8^{-B}/(2B)]=\exp[-m^{1-o(1)}].$$

The test detects a contradiction whenever one of these certificates fires. Finding the particular packing plays no role in its running time.

## The exact solver and the proper-permutation tail

On an inconclusive test enumerate all $2^v$ assignments and check the original rows, using $O(m)$ time per assignment. For fixed $A$ in the stated dense range the probability bound absorbs $2^v$. The globally correct algorithm can validate and decode the canonical file first and use an ordinary complete SAT algorithm elsewhere. On these files cycle propagation either detects inconsistency or recovers occurrence signs up to complementing any variable throughout. Complementing a hub swaps its two tests, and complementing any other variable renames the two corresponding literal vertices of the implication graphs. Thus the event that the test is inconclusive is invariant on every fiber of the map from occurrence polarities to consistent edge signs. Uniform occurrence polarities project to uniform consistent signs, since every fiber has $2^v$ elements.

For a uniform product permutation let $V$ count cycles and $E$ require proper triples. Sample the permutation given $E$, then sample signs uniformly given consistency for that permutation. Put $r_m=\sqrt{m/\ln m}$, $s_m=\sqrt{m\ln m}$, and $H_m=\sum_{i=1}^m 1/i$. On $V\le8r_m$ use the fixed-wiring estimate with $A=8$. On $V=k>8r_m$ use the cycle-count bound $\Pr(V=k)\le(eH_m/k)^k$. Uniformly on this tail, $k\ln(k/(2eH_m))\ge(4-o(1))s_m$. Since $\Pr(E)=\exp[-(\sqrt2+o(1))s_m]$,

$$
\mathbb E[2^V{\bf1}_{V>8r_m}\mid E]
\le m\exp[-(4-\sqrt2-o(1))s_m]=o(1).
$$

This pays for full exhaustive search even on the exceptional wirings. The same clock holds if permutation and signs are initially independent and then conditioned jointly on properness and consistency. The extra conditioning reweights the law of $V$ given $E$ by $2^{-V}$. Such a decreasing tilt can only reduce the mean of the increasing function $2^V{\bf1}_{V>8r_m}$. Indeed for independent copies of $V$ the differences of an increasing and a decreasing function have opposite signs, giving nonpositive covariance. For each fixed permutation the signs are still uniform on its consistent arrays. Together with canonical parsing and the link test this gives the claimed expected packed scan under either sampling convention. [Conditioned cycle-count estimate](cycles-after-enforcing-proper-variable-triples.md)

## The typical smallest unsatisfiable subformula

For the uniform permutation conditioned on $E$, fix any $0<c<1/4$. With probability $1-o(1)$, **every** choice of at most $c\ln m/\ln\ln m$ rows is satisfiable under **every** signing of those rows. Combined with the upper bound, the smallest number of rows admitting an unsatisfiable signing is $\Theta(\ln m/\ln\ln m)$ with high probability. Under independent occurrence signs on this proper wiring, the smallest actually unsatisfiable subformula has that same order with high probability.

Use $k=\sqrt{m/\ln m}$ and the finite Dirichlet color model with $D=m^4$ and all parameters $1/D$. Its probability for each slot partition differs from the uniform permutation's by a factor $1+O(m^2/D)$, uniformly, including after conditioning on $E$. For frequencies $p$ put $a=\sum_i p_i^2$ and $S=1-3a+2\sum_i p_i^3$. Given $p$, properness has probability $S^q$. Since $S\le1-a$ and $\Pr(E)=\exp[-(\sqrt2+o(1))\sqrt{m\ln m}]$, we have $a\le12/k$ with conditional probability $1-o(1)$. [Finite-color representation and the moment bounds](universal-factor-graphs-on-proper-random-matchings.md)

We need the stronger $\max_i p_i\le B_0/k$ with conditional probability $1-o(1)$, for an absolute $B_0$. Select a color from $p$ by size bias and denote its mass by $X$. Before conditioning on $E$, its normalized remaining frequencies are independent of $X$ and have the symmetric Dirichlet law on $D-1$ colors with each parameter still $1/D$. Indeed, conditioning on which color was selected multiplies the Dirichlet density by its mass, raising its own parameter by one. The usual change to its mass and the normalized remaining frequencies then factors the density. Let primes denote statistics of the normalized remaining frequencies. We have

$$S=(1-X)^3S'+3X(1-X)^2(1-a').$$

On $a\le12/k$, $X\le\sqrt{12/k}=o(1)$ and $a'\le a/(1-X)^2\le24/k$. Then $(1-a')/S'\le(1-a')/(1-3a')\le1+3a'$ for large $m$, giving $S/S'\le1-2X^2+9Xa'$. For $X>B_0/k$ with $B_0=1000$ this is at most $1-X^2$. The probability a size-biased color hits a mass above $B_0/k$, on any vector with such a mass, is at least $B_0/k$. Hence

$$
\Pr(\max_i p_i>B_0/k,\ a\le12/k\mid E)
\le \frac{k}{B_0}\exp[-qB_0^2/k^2]\,
       \frac{\mathbb E[(S')^q]}{\mathbb E[S^q]}=o(1).
$$

For the last ratio, a partition with $v$ blocks in the residual model has probability divided by its probability in the original model equal to

$$
(1-v/D)\prod_{j=1}^{m}\big(1-1/(jD)\big)^{-1}=1+O(m/D).
$$

This follows from the finite Dirichlet partition probabilities, since the total parameter changes from $1$ to $1-1/D$. Summing over proper partitions controls the ratio uniformly despite the rarity of $E$.

Now fix $p$ with $a\le12/k$ and $\max_i p_i\le B_0/k$. Take any $s$ designated rows. For these rows to have at most $s-1$ different names, at least $2s+1$ slots must repeat a previously seen name among their $3s$ slots. Before conditioning on properness, for any designated set of repeat slots, each successive required repetition has conditional probability at most $3s B_0/k$ given its prefix. This holds even when the prefix already contains other repetitions. The other slots are unconstrained. After conditioning on $p,E$, the joint law of these rows is their independent slot law conditioned only on these $s$ rows being proper, which costs a factor at most $S^{-s}\le2^s$. A union bound over row choices and over sets of repeat positions now gives, for an absolute $C$ and $1\le s\le c\ln m/\ln\ln m$,

$$
{q\choose s}2^{3s}(3s B_0/k)^{2s+1}2^s
\le (Cs/k)(Cs\ln m)^s.
$$

Summed over this whole range, the bound is $m^{-1/2+2c+o(1)}=o(1)$. Thus every family of at most the stated size, and every one of its subfamilies, has at least as many names as rows. By Hall's theorem the rows have distinct representatives. Setting each representative to satisfy its own row realizes any signing simultaneously. The upper packing bound applies on $V\le8k$, an event of conditional probability $1-o(1)$, and proves the two asserted orders.

The finite audit checks the two signed cycles and their path, both hub branches, accumulated masks for every subset of the eight possible patterns, and the gauge symmetry on a paired example. The packing, occupancy and tail bounds above are manuscript proofs. [Finite audit](../audits/dense_link_refutations.py)
