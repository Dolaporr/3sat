# A typical proper matching wiring can encode arbitrary smaller 3-CNFs by signs

Let a uniform permutation of $m=3q$ occurrence slots induce its partition into cycles. Condition on the event $E$ that each designated triple of slots lies in three distinct cycles. Regard each cycle as a variable and each triple as a clause scope. Put $k=\sqrt{m/\ln m}$. There exists an absolute $\delta>0$ such that, with conditional probability $1-o(1)$, this single scope list can realize **every** 3-CNF with $t=\lfloor k^\delta\rfloor$ clauses by changing only the signs of its occurrences. The construction preserves satisfiability and the projected set of assignments to the source variables.

Universal factor graphs for 3-SAT are known. Here the claim concerns the probability of simultaneous universality in this particular conditioned distribution. The embedding has polynomial overhead. Below we also give a uniform randomized reduction, which turns a polynomial expected clock against worst-case signs on this wiring distribution into a zero-error expected polynomial-time algorithm for SAT. Priority for this distributional statement is unverified. [Feige and Jozeph](https://arxiv.org/abs/1204.6484)

## A weighted independent-row representation

Take $D=m^4$ and choose $p$ from the symmetric Dirichlet distribution on $D$ colors with each parameter $1/D$. Draw all $m$ slot colors independently given $p$. For a specified unlabeled partition with class sizes $l_1,\ldots,l_v$, its probability divided by the uniform permutation's cycle-partition probability $\prod_i(l_i-1)!/m!$ is

$$
\prod_{j=0}^{v-1}(1-j/D)
\prod_{i=1}^v\prod_{h=1}^{l_i-1}(1+1/(Dh)).
$$

Indeed, its distinct classes can be colored in $(D)_v^{\rm falling}$ ways, and the Dirichlet moment for each fixed placement is $\prod_i(1/D)_{l_i}^{\rm rising}/m!$. The ratio is $1+O(m^2/D)$ uniformly, by taking logarithms. Relative errors of this order persist after conditioning on $E$, regardless of its small probability. It suffices to prove high probability of a partition property in the finite-color model.

Write $a=\sum_i p_i^2$ and $S=1-3a+2\sum_i p_i^3$. A row is proper with probability $S\le1-a$, and $\Pr(E\mid p)=S^q$. Given both $p$ and $E$, rows are independent with probability $6p_i p_j p_h/S$ on each unordered triple of distinct colors. Since $\Pr(E)=\exp[-(\sqrt2+o(1))\sqrt{m\ln m}]$, the event $a>12/k$ has conditional probability at most $\exp[-(4-\sqrt2-o(1))\sqrt{m\ln m}]$. Furthermore the number of observed colors is at most $8k$ with conditional probability $1-o(1)$. Both quoted cycle estimates transfer by the uniform relative error. [Conditioned cycle counts](cycles-after-enforcing-proper-variable-triples.md)

Given the slot colors, Dirichlet conjugacy gives the total unseen mass posterior expectation $(D-v)/(D(m+1))\le1/(m+1)$. Thus, with conditional probability $1-o(1)$, at least $0.99$ mass belongs to at most $8k$ observed colors. Colors with $p_i>120/k$ carry mass at most $a k/120\le0.1$. Among the observed colors those with $p_i<1/(100k)$ carry mass at most $0.08$. Therefore, with conditional probability $1-o(1)$ over $p$, at least $0.8$ mass belongs to the set

$$M=\{i:1/(100k)\le p_i\le120/k\},\qquad a\le12/k.$$

These are conditions on $p$ alone. Fix any such $p$ from now on. In particular $S\ge1-36/k$. All probability bounds below are uniform over those $p$.

## Choosing terminals and finding implications

Use the first $10t$ rows to select $t$ terminal triples all of whose names lie in $M$. For large $m$ each row has probability at least $0.4$ of doing so, by the mass lower bound and the $O(1/k)$ probability of a within-row collision before conditioning. Independence gives enough rows with probability $1-o(1)$. The probability of a shared moderate name anywhere across different rows of this initial block is $O(t^2/k)$ by the union bound and the moderate maximum weight. Thus the selected triples use $3t$ distinct terminals, forming a set $T$, and each unused initial row contains a nonterminal. Select by looking only at this initial block. Put $R=M\setminus T$, so $c k\le|R|\le100k$ for some absolute $c>0$ when $\delta<1$.

Divide the remaining rows into three independent blocks of comparable sizes. In the first block, for each $a_0\in T$, form the graph on $R$ whose edges $ij$ come from rows $\{a_0,i,j\}$. This graph has a component $G_{a_0}$ on at least $|R|/2$ vertices with probability $1-\exp[-\Omega(k\ln m)]$. For every cut $U,R\setminus U$ with both sides of size at least $|R|/4$, one row crosses it in this link with probability

$$6p_{a_0}\,p(U)\,p(R\setminus U)/S\ge c_1/k.$$

There are at most $2^{100k}$ cuts and $\Theta(k^2\ln m)$ trials. Without a component of size at least $|R|/2$, one could accumulate components to form a cut with both sides at least $|R|/4$. Take a union bound over all $a_0$.

Order the terminal names. The second block supplies endpoints for implications from a smaller terminal to a larger one. Use the third block for the reverse order. For each ordered pair of distinct terminals $(a_0,b)$, bisect $G_{a_0}$ into two sets of sizes differing by at most one. For either half $H$, one row has unordered scope $\{a_0,b,i\}$ with $i\in H$ with probability $6p_{a_0}p_b p(H)/S\ge c_2/k^2$. Thus the chance that a half receives no endpoint row in the assigned block is at most $m^{-\gamma}$ for some absolute $\gamma>0$. Conditional on the first graph block, a union bound covers both halves and all ordered pairs at cost $O(t^2m^{-\gamma})$. The two distinct neighbors of $b$ so obtained are joined by a simple path in $G_{a_0}$. Together they give a cycle through $b$ in the link of $a_0$, with every other vertex in $R$.

After selecting $T$, the probability that any row after the initial block is contained in $T$ is $O(q(t/k)^3)=O(t^3\ln m/k)$. This bound and the graph estimates use a union bound over failures and require no mutual independence. Choose $0<\delta<\min(1/3,\gamma)$ small enough. With probability $1-o(1)$ all required links exist and the only all-terminal rows are the selected triples. Existence of these rows and link cycles with the stated block restrictions depends only on the partition, so the result transfers back to the conditioned permutation.

## Setting the signs

Give each of the $3t$ literal occurrences of the desired source formula a different terminal, in the selected row order. Sign each terminal triple with the source polarities. For each source variable, order its occurrence terminals cyclically. If it occurs twice or more, impose a directed cycle of implications connecting them in that order. This forces equality of the occurrences. A singleton requires no constraint.

For the implication $a_0\to b$, use the link cycle found for the ordered pair. In its order $b,u_1,\ldots,u_h,b$, put a negative $a_0$ literal on every row and sign the other two literals to give

$$
(b\lor u_1),\quad(\neg u_1\lor u_2),\quad\ldots,\quad(\neg u_{h-1}\lor u_h),\quad(\neg u_h\lor b).
$$

When $a_0=1$ the cycle forces $b=1$. When the implication holds the rows are all satisfied by setting every $u_i=1$, including when $a_0=0$. This common auxiliary assignment allows different paths to share vertices. Each terminal has at most one outgoing implication. An internal path row has exactly its source terminal and hence can be used by only that source. An endpoint row contains exactly its source and target terminals. Opposite implications on the same pair use different endpoint blocks, so no physical row receives two signing instructions. Every unused row has a nonterminal and can be signed positively there. Consequently every satisfying source assignment extends by setting all nonterminals to one, and every model of the compiled formula yields a satisfying source assignment by terminal equality. The cycle of each variable in the matching encoding can realize these signs via its edge differences.

## A quadratic cost for preserving all witnesses

There is a direct size obstruction to using this compiler at unit overhead. Use a source of \(t\) disjoint proper clauses, with distinct names numbered up to \(3t\). It has exactly \(7^t\) satisfying assignments to its occurring variables. Any projection from the models of a signed scope list with \(V\) variables onto all these assignments requires \(2^V\ge7^t\). On a typical proper wiring \(V=O(\sqrt{m/\log m})\). Thus \(m=\Omega(t^2\log t)\) occurrence slots are needed even for this easy source, regardless of the choice of signs or projection. With \(n=\Theta(t\log t)\) bits in the ordinary decimal source and \(N=\Theta(m\log m)\) bits in the canonical matching layout, this says \(N=\Omega(n^2)\). It applies to model-surjective embeddings on the stated wirings. A reduction preserving just the decision bit has no such counting obligation. [Number of surviving variables](cycles-after-enforcing-proper-variable-triples.md)

Isolation alone cannot shrink this count for a readout fixed before the signs are chosen. On \(3s\) source bits, use \(s\) disjoint triples and give each seven clauses forbidding all patterns except a prescribed one. Vary the signs to obtain each of the \(2^{3s}\) possible **unique** models on exactly the same source scopes. If one target wiring and one fixed witness readout must cover all these signed sources, its \(2^V\) possible assignments still require \(V\ge3s\). Allowing a different \(b\)-bit advice string for each choice of signs gives \(V+b\ge3s\) by the same count. A decoder with the full signs available has additional side information, so this argument alone cannot bound its computation time.

## A signing hard for every resolution refutation

The compiler also identifies the exact extra restriction under which it yields an unconditional lower bound. Set every nonterminal to true and substitute the same source variable for all terminals representing one source name. Each selected source row becomes its original clause. Every other row becomes true, including the final edge of each implication cycle because its two terminals have been identified. Thus the source is a literal projection of the compiled unsigned wiring with the chosen signs.

A resolution refutation cannot grow in line count under this projection (allow weakening, which can also be removed). Process the lines in order, skipping tautologies and keeping a derived subclause of each remaining image. A fixed pivot lets one retain the surviving parent's subclause. At a variable pivot use a parent's subclause if it has already lost its pivot, or resolve the two projected subclauses. If a parent becomes tautological but the resolvent is not, its tautology must involve the pivot image and the other parent already projects to a subclause of that resolvent. The final subclause of the empty clause must be empty.

Choose as the source an odd-charge Tseitin contradiction on a bounded-degree three-regular expander, with \(O(t)\) proper 3-clauses on \(\Theta(t)\) edges, fitting the available \(t\) rows after rescaling the number of vertices and padding if needed. Padding can use clauses on fresh names set to true in the projection. Every resolution refutation of that source has size \(2^{\Omega(t)}\). Thus with high probability the *very same* proper wiring has a signing on which every resolution refutation has \(2^{\Omega(t)}\) lines, as well as random signings with short refutations. This lower bound prices proof lines. The source contradictions themselves admit efficient parity tests; general decision programs have no requirement to produce a resolution proof. [Ben-Sasson and Wigderson, *Short Proofs Are Narrow*, §4.1](https://www.math.ias.edu/~avi/PUBLICATIONS/ABSTRACT/bw02.pdf)

## Worst-sign running time

Suppose an exact deterministic solver on these scope lists has polynomial expected time over proper wirings even when each wiring receives its worst signing, so $\mathbb E[\max_s T(\pi,s)\mid E]\le m^{O(1)}$. Then $\mathrm{NP}\subseteq\mathrm{P/poly}$. For every sufficiently large source size select a polynomially larger $m$ divisible by three with $t$ at least the source clause bound. A Markov bound and high-probability universality give one wiring with both the embedding and a polynomial clock on every signing. Nonuniform advice records this wiring, its terminal groups and polynomially many link paths, one per ordered pair. Pad shorter sources with satisfiable clauses on fresh variables. Choosing the implication cycles and writing the signs takes polynomial time. Simulating the solver then decides 3-SAT with polynomial advice. The same implication applies to the matching files for any fixed efficient choice of share representation for which the displayed worst-sign time hypothesis holds.

## Sampling and finding the embedding in expected polynomial time

The stronger conclusion under the same time hypothesis is $\mathrm{SAT}\in\mathrm{ZPP}$. We need to sample wirings with bounded likelihood ratio relative to the target law, find the embedding from the wiring, and check it before trusting the simulation.

**Sampling.** Use the finite $D=m^4$ color law conditioned on $E$. If $h_i$ records the color counts in an already revealed prefix of complete proper rows, write

$$Z(h,r)=\mathbb E[S^r\mid h]$$

using the Dirichlet posterior with coordinates $h_i+1/D$. This is the completion probability for $r$ further rows. The conditional chance of a given ordered next triple of distinct colors $(i,j,l)$ is its unconditioned predictive probability $(h_i+1/D)(h_j+1/D)(h_l+1/D)/(H)_3$ times $Z(h+e_i+e_j+e_l,r-1)/Z(h,r)$, where $H=1+\sum_i h_i$ and $(H)_j$ is the rising factorial. Choose exactly from these rational probabilities and repeat.

Here are explicit arithmetic and bit bounds for computing $Z$. Expand $(1-3P_2+2P_3)^r$ with $P_d=\sum_i p_i^d$. For $u+v\le r$ compute the moment of $P_2^uP_3^v$ by an integer dynamic program. Start with $B_0(0,0)=1$ and its other entries zero. Define $R_i(d)=\prod_{j=0}^{d-1}(Dh_i+1+jD)$. Augment the first $i-1$ colors with color $i$ by

$$
B_i(u,v)=\sum_{x=0}^u\sum_{y=0}^v
{u\choose x}{v\choose y}R_i(2x+3y)B_{i-1}(u-x,v-y).
$$

The multinomial expansion and Dirichlet moments give
$$\mathbb E[P_2^uP_3^v\mid h]=B_D(u,v)/(D^{2u+3v}(H)_{2u+3v}).$$
All $B_i$ are nonnegative and bounded by the full numerator for the same indices. The displayed denominator bounds that numerator since $P_2,P_3\le1$. It has $O(m\log m)$ bits and divides $D^{3r}(H)_{3r}$. Coefficients in the signed final expansion add $O(m)$ bits. There are polynomially many entries, operations per entry, candidate triples and sequential stages. Even computing rational cumulative probabilities with the product of all their individual denominators stays polynomial in bits, since there are polynomially many candidates. An exact sample from the resulting finite rational law uses expected polynomially many unbiased bits by rejection from a binary interval of the appropriate width. After all triples have been sampled, independently choose a uniform cyclic ordering within each color. The distribution on labeled permutations given $E$ differs from the target by a pointwise factor $1+O(m^2/D)$ as in the partition computation.

**Finding the terminals.** Reserve a constant fraction of the rows as a frequency sample $F$, before the $10t$ candidate rows and the three graph blocks. All four other blocks still have their stated orders of size. For fixed good $p$ given $E$, the probability that a row contains name $i$ equals
$$3p_i\big[(1-p_i)^2-(a-p_i^2)\big]/S.$$
It lies between $2p_i$ and $4p_i$ uniformly for large $m$, since $a\le12/k$ implies $\max_i p_i=o(1)$. Write $\ell=1/100$, $u=120$. Retain names having empirical row frequency in $[\ell/k,8u/k]$ in $F$. Chernoff bounds show that, with probability $1-D\exp[-\Omega(|F|/k)]=1-o(1)$, this empirical set contains every original moderate name and each retained name has weight in $[\ell/(8k),8u/k]$. For a name below the enlarged interval the upper tail to the lower cutoff has mean at most half that cutoff. For a name above the interval the lower tail to the upper cutoff has mean at least twice that cutoff. The two bounds for originally moderate names have the same constant margins. Integer cutoffs can instead use any fixed rational enlargement between these margins. The scale $k$ can be replaced in this frequency test by a rational estimate with arbitrarily small fixed relative error, slightly enlarging the constants.

Condition on this successful frequency block and on $p$. From the next $10t$ rows choose the first $t$ triples supported on retained names. These rows are independent of $F$ given $p,E$. The earlier probability bounds for disjoint terminals, no extra all-terminal rows among the subsequent graph blocks, a large reservoir component, and endpoint hits now apply with the enlarged weight bounds. Reduce $\delta$ by an absolute constant factor if needed. There is an additional check for the rows in $F$. For a fixed proper row of $F$, all three of its names must belong to the retained set before they can become terminals. If they do, the chance they all appear anywhere in the candidate block is $O((t/k)^3)$. To see this, designate one of the $30t$ slots for each of the three names. For each such choice the joint probability is $O(k^{-3})$ even if two of the slots are in the same proper row, because each proper-row conditioning costs at most a factor $1/S$. Summing over $F$ gives $O(mt^3/k^3)=o(1)$. Thus all unused rows in $F$ also have a nonterminal with high probability.

The algorithm uses the empirical names to build one hub graph per terminal, finds its largest component by breadth-first search, and searches the two endpoint blocks for hits in its two halves. It verifies distinct terminal names, exactly the selected all-terminal rows, and for each ordered terminal pair an actual simple link cycle whose internal vertices belong to the reservoir. It checks the row indices and their required block membership, including the order-specific blocks for the endpoints. A failed check restarts the sample. These operations have polynomial cost and the checks give a valid embedding on every successful sample. For all sufficiently large $m$ success has probability at least $1/2$. Finitely many smaller inputs can be decided exhaustively. Equivalently one may choose a polynomially larger $m$ beyond a fixed constant for every input length.

**Transferring the clock.** Sampling, extracting and checking have expected polynomial total time. For a successful wiring, set the source signs and run the hypothesized exact solver. For every input, the sign choice has time bounded by the worst-sign clock at that wiring. Its expectation under the finite-color sample is at most $(1+O(m^2/D))$ times its mean under the target permutation law. Conditioning on verified success costs a factor at most two. A polynomially larger $m$ suffices for the source clause count because $\delta$ is a fixed positive constant and a rational smaller exponent can be chosen. The algorithm always gives the right answer and has expected polynomial running time. This proves $\mathrm{SAT}\in\mathrm{ZPP}$, hence $\mathrm{NP}=\mathrm{ZPP}$ under the clock hypothesis.

This consequence locates the difference between adversarial signs and the uniform consistent signs handled by the packed scan. It leaves the unconditional worst-case RAM lower bound open. Lean checks the logical projection for an arbitrary family of implication routes with shared internal names. The probabilistic universality and sampling arguments are manuscript proofs. The finite audits exhaust the terminal and auxiliary values on a shared-path example and compare the sampler completion moments with direct summation at small sizes. [Random-sign clock](short-link-refutations-on-dense-proper-wirings.md) · [Lean projection](../lean/SharedMatchingLinkCycles.lean) · [Projection audit](../audits/universal_matching_link_cycles.py) · [Sampler audit](../audits/proper_matching_dirichlet_sampler.py)
