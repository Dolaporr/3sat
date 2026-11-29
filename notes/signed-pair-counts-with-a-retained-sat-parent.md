# A width bound when a retained parent can generate new repeated pairs

Suppose each clause of a proper ternary formula has an assignment falsifying just that clause. This excludes duplicate clauses and holds for every minimally unsatisfiable formula. The following three moves preserve this property. Their histories may interleave, choose either eligible anchor, and hide all fresh names.

* An ordinary single split replaces $(a,p,b)$ by $(a,p,z),(-z,p,b)$.
* The anchored double split replaces $(p,q,a),(p,q,b)$ by $(p,q,z),(-z,p,a),(-z,p,b)$. The tails may have opposite signs on one name.
* The retained-parent split on four distinct names keeps $A=(p,q,a)$ and replaces $B=(p,q,b)$ by $(p,q,z),(-z,b,-a)$.

The signed-pair excess $E$ can increase in the third move. Instead, for every unordered **multiset** $K$ of two signed literals define $M_F(K)$ by the following two counts.

1. Count the clause occurrences containing $K$ as a pair of positions.
2. For each signed pair $P$ and each unordered pair of its incident clauses $(P,d),(P,e)$, count one occurrence for each key $\{d,-e\}$ and $\{-d,e\}$. When $e=-d$, the two keys are $\{d,d\}$ and $\{-d,-d\}$.

Write $J(F)=\sum_K\max(M_F(K)-1,0)$. In particular $E(F)\le J(F)$.

**Theorem.** On formulas with these private assignments, $J$ never increases under any of the three moves. Consequently every mixed history from a fixed seed has bounded primal treewidth, and a globally correct SAT solver takes $O(N)$ on every such descendant without its history.

## How the retained parent pays for the new pair

Under a retained step all multiplicities at old keys weakly decrease. The only new direct old pair is $S=(b,-a)$. Its new occurrence consumes the former count from the two parent tails $a,b$. Two new rows cannot supply an indirect count on old names because they share no signed pair containing $z$. One old and one new row sharing an old pair have $z$ among their tails.

Each fresh key occurs at most once. Take a private failure of $B$. Then $p=q=b=0$, $a=1$, and all other old rows hold. Write $P=(p,q)$. Every surviving old $P$-tail $d$ is true, as is every old $S$-tail $e$. List all fresh keys by the sign of $z$.

| Fresh sign | Direct companions | From an old $P$-tail $d$ | From an old $S$-tail $e$ |
|---|---|---|---|
| $z$ | $p,q$ | $-d$ | $e$ |
| $-z$ | $b,-a$ | $d$ | $-e$ |

Within each tail group the signed tails are distinct. The two tail groups have opposite truth values in each row of the table. For the positive sign the direct companions are false, cannot equal $e$, and do not share a name with $d$ by properness of the $P$-rows. For the negative sign the direct companions are false, cannot equal $d$, and do not share a name with $e$ by properness of the $S$-rows. Thus no new key has excess. The inserted clauses have private failures by extending the old private models of $A,B$, and other private models extend by existential projection. [Projection and explicit ordinary-excess increase](all-joint-four-terminal-splits-and-a-lookahead-bound.md#a-retained-parent-move-that-increases-the-excess)

For a single split, old keys again never increase. In a private failure of the old row $a=p=b=0$. Surviving tails $d$ of $(a,p)$ and $e$ of $(p,b)$ are true. The same table applies with direct companions $a,p$ for $z$ and $p,b$ for $-z$, and with the two old tail groups just specified. Properness and the private assignment again ensure that each fresh key occurs at most once.

## The rectangles in an anchored step

The repeated signed pair $(p,-z)$ of the two fresh sides reproduces the indirect counts for the old pair of tails $a,b$. Those same counts disappear from the removed parents at $(p,q)$. This holds even for $a=-b$ by the multiset convention. Every old direct pair weakly decreases, and all other new indirect counts have $z$ among their names. Hence all old $M_F(K)$ weakly decrease.

Consider the remaining old tails $d$ of $(p,q)$, $e$ of $(p,a)$, and $f$ of $(p,b)$ after removing the parents. All $d$ are true on both old private failures. All $e$ are true on the private failure of $A$, and all $f$ are true on that of $B$.

| Fresh sign | Direct companions | From $d$ | From $e$ | From $f$ |
|---|---|---|---|---|
| $z$ | $p,q$ | $-d$ | $e$ | $f$ |
| $-z$ | $p,p,a,b$ | $d$ | $-e$ | $-f$ |

The $d$ column cannot collide with either side column, by truth values in the corresponding private failure. The direct positive companions cannot meet $-d$ by properness or $e,f$ by their truth in the respective failure. The direct negative companions cannot equal $d$, since each is false on at least one private failure. Properness excludes collisions of $-e$ with $p,a$ and of $-f$ with $p,b$. If $-e=b$, the private failure of $A$ has $b=1$, contradicting $e=1$; the same reasoning with $B$ excludes $-f=a$. This also covers opposite tails. Only the doubled direct companion $p$ and coincidences $e=f$ remain.

The direct fresh excess at $(p,-z)$ is paid by $(p,q)$, whose direct multiplicity drops by one from at least two. Each $e=f$ gives two further fresh excess units. Before the split, old tails $q,e$ occurred together at both $(p,a)$ and $(p,b)$. Each of the keys $\{q,-e\}$ and $\{-q,e\}$ loses at least two counts, so pays at least one unit of excess. If $e=-q$ the two keys are $\{q,q\}$ and $\{-q,-q\}$. The case $e=q$ would duplicate a removed parent. The charged keys are distinct across $e$ and distinct from $(p,q)$ since $e$ cannot name $p$. They also cannot be the reinstated keys on $a,b$, since $q$ differs from both names. This pays for every fresh collision and proves monotonicity of $J$.

The [one-step lookahead decomposition](all-joint-four-terminal-splits-and-a-lookahead-bound.md#watching-the-rows-that-can-become-active) uses the old keys that a double step can reactivate. The retained move can increase only the direct old key on its two original tail names, and its two new rows share no signed pair containing the fresh name. Thus the proof of that decomposition still applies with the uniform bound $E(F_i)\le J(F_0)$. Single splits on unmarked rows attach through four-name bags as before. In particular the width is at most $\max(v_0-1,4J_0+(2J_0+3)J_0(J_0+1),3)$, where $J_0=J(F_0)$. This gives the stated solver by fixed-width recognition and dynamic programming. [Bodlaender](https://doi.org/10.1137/S0097539793251219)

## A crossed move can create arbitrarily many uncharged coincidences

The crossed joint split instead uses $(p,q,z),(-z,p,a),(-z,q,b)$. For $j\ge1$ take the positive parents $A,B$ and the $2j$ old positive rows $(p,a,e_i),(q,b,e_i)$ with distinct new $e_i$. Relative to just before the step, $J$ increases by $2j-1$. The direct pair $(p,q)$ goes from two to one. All old $e_i$ give two coincident fresh indirect keys $\{z,e_i\}$ and $\{-z,-e_i\}$ shared by the two negative sides. Within each of the two side groups, the other old rows continue to supply exactly the previous keys from pairs $e_i,e_l$. Previously the tail $q$ for $A$ and the tail $p$ for $B$ supplied single occurrences at complementary-sign keys with each $e_i$. These keys have no direct or indirect duplicates in this positive example. The disappearing indirect keys for the two parent tails at $(p,q)$ also had multiplicity one. Every other excess is preserved.

This increase persists in a minimally unsatisfiable host. For each positive row $C$ use a selector $s_C$, impose an OR of all selectors, and for each $x\in C$ add $(-s_C,-x)$ padded by a private dummy in the two signs. Encode the selector OR by the usual proper ternary chain. Selecting any row contradicts the positive core. To make a positive row the only failure, set precisely its three old names false and choose its selector. Every other proper positive row has a name outside it. To isolate a guard for $(s_C,x)$, select $C$, make $x$ true and just the other two old names of $C$ false, and choose the dummy to fail the requested copy. The positive rows then all hold. For an OR-chain failure set all selectors false, all positive names true and choose the chain switches to fail just the requested row. Thus every row has its private failure. Every additional row contains at most one old name, and no new auxiliary occurs in the crossed gadget. Extra-context rows cannot share a signed pair with any positive core row or any gadget row. No additional direct or indirect key on a pair of old names arises from the guards: between guards on different old names, the fresh dummies are distinct and their only possible common literal is one selector. These facts preserve the computed change in $J$.

The crossed step can be followed by $2j$ retained-parent steps in which the ordinary excess also grows. After the crossing, both pairs $(p,a)$ and $(q,b)$ have the shared tail $-z$ and all their old tails $e_i$. For each $i$, retain $-z$ at each pair and replace $e_i$ by distinct fresh $u_i,v_i$. The emitted clauses are $(-u_i,e_i,z),(-v_i,e_i,z)$. In the positive core the original excess was $2j+1$, from $(p,q)$ and the two groups of size $j+1$. The final excess is $3j$, from the same two large groups and the $j$ independent new pairs $(e_i,z)$. The excess difference in the completed minimally unsatisfiable files is the same since none of the additional clauses contains two core names.

Nevertheless a single globally correct RAM SAT solver runs in linear encoded time throughout this growing family, including all the intermediate formulas. Order source rows as $A,B$, followed by the two rows for each $e_i$, and use that order for the selector OR-chain. Construct consecutive blocks for these pairs of rows. Keep $p,q,a,b,z$ globally. Each later block needs only its three local names $e_i,u_i,v_i$, the two selectors of the original block, and the at most three consecutive auxiliary names of the OR-chain in clauses containing these two selectors. Repeat that bag for its padding dummies, adding just one at a time. The chain names have interval lifetimes, and all other nonglobal names are confined to a single block. These bags have size at most 14 and cover every row at every stage, including before both retained steps for a block are performed. Remove names not present yet. Primal pathwidth is at most 13, also under arbitrary literal sign changes preserving scopes. Fixed-width recognition and ordinary SAT dynamic programming therefore solve all these files in $O(N)$ without the ordering or decomposition. Arbitrarily large increases in $J$, and unbounded cumulative gain in $E$ on the same sequence, thus coexist with an actual linear-time solver. The construction uses growing seeds. Unbounded treewidth from one fixed seed under unrestricted mixing of the two rules remains open here.

The [audit](../audits/retained_parent_inventory.py) computes both portions of the inventory. It checks 576 mixed private-formula steps including 203 retained and 204 anchored steps, checks the crossed and cumulative increases and the path decompositions for $1\le j\le8$, and independently verifies minimal unsatisfiability of all six completed initial, crossed and final formulas at $j=1,2$.
