# Bounded width for every moving-anchor double-parent split history

Choose any two proper ternary clause occurrences sharing two signed literals, $(p,q,a),(p,q,b)$. Choose either shared literal as $p$ and replace the two rows by
$$
(p,q,z),\quad(p,-z,a),\quad(p,-z,b),
$$
where $z$ is fresh and $-z$ denotes its opposite literal. Count repeated clauses with multiplicity. Each move preserves SAT by resolving on $z$. Successive moves may choose unrelated anchors, cross older gadgets, permute rows, and rename or complement variables consistently. The earlier [double-parent construction](which-one-clause-increases-can-couple-sat-constraints.md) gave a bounded-width example. Here bounded width holds for **all** histories from a fixed seed, even though the exact local inverse can yield different terminal formulas.

## A path decomposition independent of the choice of anchor

For an unordered pair $P$ of **signed** literals, write $r_F(P)$ for its clause-occurrence multiplicity. Put
$$
E(F)=\sum_P\max(r_F(P)-1,0).
$$
An active row contains a pair of multiplicity at least two. Let $U(F)$ consist of the unsigned variable names of the active rows.

**Theorem.** For a seed $F_0$ on $v_0$ variables, every double-parent descendant has primal pathwidth at most $\max(v_0-1,4E(F_0))$. Allowing ordinary one-parent splits interleaved arbitrarily gives primal treewidth at most $\max(v_0-1,4E(F_0),3)$.

For the double move, every old signed pair has weakly decreasing multiplicity. The pair $(p,q)$ loses one occurrence, $(q,a),(q,b)$ lose one each, and the old multiplicities of $(p,a),(p,b)$ are preserved. The fresh pair $(p,-z)$ occurs twice. All other fresh pairs occur once if $a\ne b$ as signed literals, including when $a=-b$. The one new unit of excess is paid by $(p,q)$, whose original multiplicity was at least two. For identical parents, $a=b$, the additional double pair $(a,-z)$ is paid by $(q,a)$, whose multiplicity drops by two from at least two. Thus $E$ never increases. These counts are unaffected by surrounding clauses because none contains the fresh name.

A repeated pair of multiplicity $r$ supports at most $r+2\le4(r-1)$ different variable names among its rows. Hence $|U(F)|\le4E(F)$. Both parents of a double step are active. Every previously inactive row that survives stays inactive because its old pair multiplicities never increase. Therefore
$$
U(F_{i+1})\subseteq U(F_i)\cup\{z_i\}.
$$
Names can be kept globally fresh when following the history, because final signed isomorphisms preserve the primal graph.

For double steps take an initial bag of seed variables and then bags $U(F_i)\cup\{z_i\}$ in chronological order. Every final clause has its three variables in the bag where it was born, or in the initial bag if it survived from the seed. Every name present in a later frontier was present all the way back to its birth or to the initial bag. Once it disappears it cannot return. After intersecting bags with the final variable set this is a path decomposition with the stated width. A seed of pathwidth $s$ also gives the alternative bound $s+4E(F_0)$: start with its path decomposition, insert all $U(F_0)$ into those seed bags, then append the chronological bags.

For the one-parent replacement $(a,b,c)\mapsto(a,b,z),(-z,b,c)$, old signed pair multiplicities again never increase, and no new pair is repeated. A single split of an active row fits the same chronological bag and can be included in that sequence. A single split of an inactive row produces only inactive children. Its entire descendant tree can have no interaction with any double step. Attach a bag containing its three old names and its fresh name to the bag where the inactive row was born. Iterate on its inactive children. Different such trees meet only through their attachment variables and all other names in them are fresh. This proves the mixed treewidth bound.

A fixed treewidth algorithm finds a decomposition on every descendant without the history, a marked anchor or the seed. Given a fixed bound $K$, run the linear-time recognition algorithm with parameter $K$, apply SAT dynamic programming on returned decompositions, and use a complete fallback on inputs outside the bound. After deterministic parsing and name compaction the resulting solver takes $O(N)$ on every such file for each fixed seed or fixed bounds on its parameters. The constant can depend on $K$. In particular **no choice of these two moves from one fixed seed forces a superlinear SAT clock**. [Bodlaender's linear-time theorem](https://doi.org/10.1137/S0097539793251219) · [Native parsing and SAT accounting](width-of-clause-splitting-histories.md)

## The exact inverse fails even on minimally unsatisfiable formulas

All seven names below are distinct. Consider
$$
(p,x,y),\ (p,-x,a),\ (p,-x,b),\ (p,-y,c),\ (p,y,e).
$$
Eliminate $x$ by the exact inverse. This leaves $(p,y,a),(p,y,b),(p,y,e),(p,-y,c)$. All four rows are irreducible by the inverse since $y$ has four occurrences. Instead eliminate $y$ and then $x$. The three remaining rows are $(p,c,a),(p,c,b),(p,c,e)$, also irreducible. These different row counts exclude a signed isomorphism.

To make the fork minimally unsatisfiable, add $(-a,-b,-e)$, force $-p$ and $-c$, and implement each force $L$ with four proper clauses $(L,\pm u,\pm v)$ on its own fresh dummy pair. In the three-row kernel $p=c=0$ forces $a=b=e=1$, contradicting the negative triple. Every row is essential. For a missing positive row set just its leaf false. For the missing negative triple use all true leaves. With one forcing row missing, set its forced literal false, choose the unique dummy signs falsifying the missing row, and falsify one leaf. This property lifts back across both expansions by the private-assignment rule. It holds also on the four-row kernel: deleting one of its three positive leaf rows allows just that leaf false at $y=0$; deleting its negative $y$ row permits $y=1$ with a false leaf. The other deletions follow by projecting to the three-row kernel on the external variables. The added context creates no exact inverse in either terminal formula, as is seen from each variable's multiplicity and sign. Including the context the terminal clause counts are 12 and 13. This contrasts with the [unique terminal form for the exact one-parent inverse](private-clause-models-in-linear-encoded-size.md#undoing-every-split-without-its-history). General singular Davis–Putnam reduction permits more than these two prescribed side clauses. [Kullmann and Zhao](https://arxiv.org/abs/1202.2600)

For proper **distinct** clauses all overlaps between two different exact reverse pivots share just one row and have the same signed anchor. Indeed a pivot cannot be the other's anchor: it would occur in all three rows with the same sign. In a shared row both pivots occur, leaving only the third literal as their common anchor. Two shared rows would put one pivot on both side rows of the other, since the central opposite endpoint cannot recur in a side row under proper resolution. Both shared rows would therefore be side rows of both pivots. They would have exactly the same signs on both pivots and the same anchor, contradicting distinctness.

* When both pivots use the shared row as center, write it $(p,x,y)$ and their sides $(p,-x,a),(p,-x,b),(p,-y,c),(p,-y,d)$. The one-step results agree after identifying the surviving $y$ with $-x$ and fixing the remaining variables, including every outer row.
* When both pivots use it as a side, write the common row $(p,-x,-y)$, centers $(p,x,a),(p,y,b)$ and remaining sides $(p,-x,c),(p,-y,d)$. For $|a|\ne|b|$ the two eliminations commute and leave $(p,a,b),(p,a,c),(p,b,d)$; here $|a|$ denotes the unsigned variable of a literal. For $|a|=|b|$ both proposed second eliminations violate properness.
* If one center meets the other's side, eliminating the center pivot first changes the second pivot's occurrence count from three to four. The displayed minimal-unsatisfiability example realizes this case with inequivalent terminal kernels. Disjoint pairs of pivots commute with multiplicities retained.

## A second invariant for growing seeds

Maximum deficiency $\delta^*(F)=\max_{S\subseteq F}(|S|-|\operatorname{var}(S)|)$ is exactly preserved by a double expansion. An old selected submultiset containing one of the two parents chooses the center plus its matching side, or takes all three rows if it contained both parents. The row and variable counts both increase by one. Conversely, from a new selected submultiset keep outside rows and consider its intersection with the three inserted rows. For one inserted row drop it and its unique fresh name. For center plus one side choose its parent. For two sides choose both parents: this removes $z$ while adding at most $q$ to the variable set. For all three choose both parents, dropping one row and one variable. In every case the old subset attains at least the new deficiency. This gives a second history-free solver bound for seeds of unbounded width but bounded maximum deficiency, via Szeider's $O(2^k n^3)$ SAT algorithm at maximum deficiency $k$. [Szeider's theorem](https://doi.org/10.1016/j.jcss.2004.04.009)

The [audit](../audits/double_parent_pair_frontier.py) normalizes the first gadget up to signed names and enumerates all placements of a second overlapping exact gadget using its at most two extra names, including signs and identifications of outer variables. It found 56 center–center, 152 mixed, and 96 side–side labeled configurations, of which 24 block the immediate second step by improperness. It independently checks the distinct minimally unsatisfiable terminal formulas by exhaustive assignments, and verifies all signed-pair counts, final clause coverage and interval conditions on 2,500 moving-anchor expansions including repeated parents. The [Lean file](../lean/DoubleParentPairFrontier.lean) checks the excess payments, the frontier-to-interval implication and equivalence of the two different kernels on all external truth assignments. The conversion of the split histories to the described decompositions is the manuscript proof above.
