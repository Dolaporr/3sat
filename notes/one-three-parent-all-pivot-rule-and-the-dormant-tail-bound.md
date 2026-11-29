# Iterating one three-parent all-pivot rule

Fix a proper ternary local rule with at most three old parents, one more child, one fresh variable in every child, all old terminal names retained, and local projected irredundancy on both sides. Apply **only this one rule** with arbitrary matches, signed renamings, and a fixed finite seed. The [smallest matching-loss classification](the-smallest-projectively-essential-matching-loss.md) gives three possibilities.

* If the rule cannot increase matching deficiency in a context, every signed descendant has the seed's bounded maximum deficiency and the known fixed-parameter polynomial-time algorithm applies.
* If its unsigned source scopes are $\{p,q,x\},\{p,q,y\},\{p,x,y\}$, the four terminals form a primal clique. All fresh edges have endpoints in that clique and the new vertex. Retain the old decomposition as a supergraph and join a bag with the four terminals and the fresh name to a bag containing the clique. Thus every descendant has primal treewidth at most the larger of the seed treewidth and four.
* In the other losing class the source scopes are two copies of $\{p,q,x\}$ and one $\{p,x,y\}$. The output scopes are three copies of $\{p,q,z\}$ and one $\{x,y,z\}$ with fresh $z$. Every descendant has bounded **pathwidth**, uniformly over every choice of moving letters and signs.

The last two cases admit a single globally correct SAT solver that takes linear encoded time on their families, for any literal signs. Use the fixed-width decision/construction algorithm on the primal incidence after parsing, do ordinary bag dynamic programming, and fall back to complete search outside the bound. [Bodlaender's fixed-treewidth algorithm](https://doi.org/10.1137/S0097539793251219)

## Charging the returns of an inactive variable

In the doubled-source class let $K=\sum_T\lfloor m_0(T)/2\rfloor$, where $m_0(T)$ is the seed's row multiplicity on the unsigned triple $T$. Place one token on each pair of row occurrences of the same scope, leaving one unpaired occurrence on odd scopes. At each step move one token from $\{p,q,x\}$ to $\{p,q,z\}$. The latter had no previous occurrences because $z$ is fresh. Deleting the distinct feed $\{p,x,y\}$ may kill another token if that multiplicity was even; it never creates a token. The newly emitted feed is unique at birth. This realizes exactly the floor counts at every stage and never branches a token lineage.

A successor token inherits only two names of its parent and the fresh name. Each name can belong to at most $K$ lineages throughout its lifetime, in one contiguous interval per lineage. In particular an old name outside every current token can never return to a token. Write $F$ for the union of current token triples, so $|F|\le3K$.

Consider a cut just before some future portion of the history. Suppose that an already introduced name $y\notin F$ appears in a selected row after this cut. At its **first** such selection it cannot be one of the three names of the doubled source since those are then in a token. It must be the fourth name of a feed $\{a,b,y\}$. This row already existed at the cut: the first later move to create a row on the old $y$ would necessarily have selected an occurrence of $y$. Both $a,b$ are old and are in a token at that later move, hence were in $F$ at the cut. The rule drops one of $a,b$ from the selected token. For a fixed pair $\{a,b\}\subseteq F$ there can be at most $2K$ such events, since each member can leave at most $K$ lineages. Each event involves only one inactive tail $y$. It follows that the number of already introduced variables having any future selected occurrence is at most
\[
 B=3K+2K\binom{3K}{2}.
\]

Start a path decomposition with all seed names. At each step keep all previously introduced names having a selected occurrence at this or any later step, and add the newly born name. The bag has size at most $B+1$. Every row is covered when first created, including rows surviving all subsequent moves. Each variable's appearances are contiguous, from birth to its last selection, or just its birth if it is never selected. This proves the bound $\max(v_0-1,B)$ on pathwidth. The charging argument concerns actual future events and is used to prove existence of the decomposition; the solver uses fixed-width recognition directly without forecasting the history.

The single-rule conclusion above does not cover three-parent templates with terminal-only children or mixtures of different losing templates. More generally, a bounded-deficiency polynomial solver in the first case does not by itself establish a linear-time decision algorithm. [Three-parent programming using several templates](three-selected-rows-and-the-3sat-sign-orbit.md)

[Finite transcription of the token lineages and chronological decompositions](../audits/dormant_tails_three_parent.py)
