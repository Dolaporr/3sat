# A uniform construction of the triple partitions for the SAT revisit bound

For $n=9\cdot4^j$, $j\ge0$, one deterministic algorithm generates a fixed number $a$ of partitions of $n$ vertices into triples such that **every** partition of the vertices into equally large sets $A,B,C$ has at least $48n$ triples meeting all three sets, counted across the $a$ partitions. Its work is $O(n)$ logarithmic-word operations with an enormous absolute constant. This replaces the finite search for a good wiring in the three-phase SAT construction when a uniform reduction must print the hard family. The earlier probabilistic existence argument uses much smaller constants. [Use of the $48n$ triples in the revisit bound](three-phase-revisits-on-ordinary-sat-files.md)

## A symmetric walk with a fixed contraction

Write $t=3\cdot2^j$ and label the $n=t^2$ vertices by $(x,y)\in(\mathbb Z/t\mathbb Z)^2$. Use the eight neighbor labels sending $(x,y)$ to

$$
    (x\pm 2y,y),\quad (x\pm(2y+1),y),\quad
    (x,y\pm 2x),\quad (x,y\pm(2x+1)).
$$

Keep all labels, including parallel edges and loops. Every generator is a permutation whose inverse has the opposite sign. For this exact multigraph the normalized symmetric adjacency matrix $P$ on the subspace perpendicular to constants has operator norm at most $5\sqrt2/8$. The result applies to each positive integer modulus. The cited Isabelle theory specifies the eight maps in `mgg_graph_step`, assumes only positive modulus in its graph locale, and proves the absolute Rayleigh bound in `mgg_numerical_radius_aux`. [Jimbo and Maruoka on affine expanders](https://doi.org/10.1007/BF02579322) · [Karayel's formal statement and proof for these maps](https://raw.githubusercontent.com/isabelle-prover/mirror-afp-devel/master/thys/Expander_Graphs/Expander_Graphs_MGG.thy)

Add eight identity labels to make the normalized operator $(I+P)/2$. Then take walks of exactly 64 steps on these 16 labels as the new neighbor labels. The powered graph has fixed labeled degree $d=16^{64}$ and normalized operator $Q=((I+P)/2)^{64}$. Its nonconstant eigenvalues have absolute value at most $(19/20)^{64}<1/12$, since $5\sqrt2/8<9/10$ and $12\cdot19^{64}<20^{64}$. Each new label is a permutation with an inverse among the new labels.

## Balanced three-way cuts

For a set $A$ of $n/3$ vertices write $d_A(v)=d(Q1_A)(v)$, counting neighbor labels with multiplicity. The vector $1_A-1/3$ has squared Euclidean norm $2n/9$. Writing $\lambda=\lVert Q\rVert_{\mathbf1^\perp}\le1/12$ therefore gives

$$
   \sum_v(d_A(v)-d/3)^2\le 2\lambda^2 d^2 n/9.
$$

At most $8\lambda^2n$ vertices have $d_A(v)<d/6$. The same estimate holds for $C$. At least $n/3-16\lambda^2n\ge 2n/9$ centers $v\in B$ have $d_A(v),d_C(v)\ge d/6$. At every such center choose one labeled neighbor in $A$ and one in $C$. The resulting ordered triples of distinct vertices give at least $d^2n/162\ge48n$ labeled instances.

## Completing matchings into lanes

Enumerate, regardless of the cut, all centers and all ordered pairs of their powered neighbor labels. For each pair produce the triple consisting of the first neighbor, the center and the second neighbor if they are distinct vertices. Retain multiplicities. A vertex occurs at most $d^2$ times in each of the three roles, using that all the neighbor labels are permutations. Hence at most $3d^2$ listed triples meet any fixed vertex. Process the list in a fixed order and give each triple the first color unused at all three vertices. With $a=9d^2+1$ colors this always succeeds, also for parallel triples.

Each resulting color is a matching. The number of uncovered vertices in a color is divisible by three. Group them in numerical order into additional triples to complete a partition. All the previously counted crossing triples survive with their multiplicities. Parallel instances sharing vertices were given different colors, so the corresponding bits belong to independent lanes in the generalized-inner-product input.

There are at most $nd^2$ labeled candidates. Computing a powered neighbor uses 64 modular affine steps. Per-vertex color tables and the search for an available color cost a fixed amount per candidate. Completing all lanes costs $O(an)$. Vertex identifiers have $O(\log n)$ bits. Printing all the triples as binary integers requires $O(an\log(n+2))$ bits. In the DIMACS construction the flag catalogue has $2^a$ entries per vertex and the gate and switch templates have fixed arity. Since $a$ is independent of $j$, the lists of names and clauses can also be printed in polynomial time, with $O(n\log(n+2))$ bits when the other parts use $O(n)$ records of fixed maximum arity and $O(\log n)$ digits per name. In particular one may take $r=4^j=n/9$ for constructions with $r$ independent block pairs. The bounded ratio between consecutive sizes permits padding to the next size in a uniform reduction.

An executable check exercises the matching completion and all 90 balanced cuts of a separate complete six-vertex example. The asymptotic contraction and the number $48n$ follow from the proof above. [Finite matching check](../audits/majority_sat_rectangle_and_switches.py)
