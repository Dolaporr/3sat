# Exactly two allowed parity errors for independent Boolean AND gates

Let $Q(s,2)$ denote the least number of three-literal clauses in a fixed template for $s$ independent AND gates, with $s\ge1$. Each literal may be any affine Boolean function of the visible and auxiliary bits. The projection of the full set of satisfying assignments must be exactly the graph of bitwise AND. For each legal visible triple, some satisfying lift must have at most two even-parity clauses. Then
$$
 Q(s,2)\ge 2^s.
$$
Equality holds for every positive even $s$ and for $s=1$. At odd $s\ge3$, splitting the coordinates into two nearly equal blocks gives the upper bound $5\cdot 2^{s-2}$. The argument here leaves the exact optimum at those odd widths unresolved.

Write $A=\{000,100,010,111\}$ for the four legal triples at one coordinate and $G=A^s$. The six nonzero differences of unordered pairs of points of $A$ are distinct, and $A$ affinely spans all three bits. The general coset bound says that every translate of the visible parity kernel meets $G$ in at most $2^h$ points, given the $h$-error promise at each point of $G$. We use it for $h=2$. [General bound and one-error construction](what-one-word-and-costs-in-a-low-defect-sat-template.md) · [Local tetrahedron lemma in Lean](../lean/AndTetrahedronSlices.lean)

## Which defect supports are attainable?

For each full assignment let $e_j=1$ if clause $j$ has even parity, irrespective of whether it is satisfied. The syndrome map to these $q$ bits is affine, and its image is an affine space $b+U$. Put $D=\mathbb F_2^q/U$, $g=b+U\in D$, and $g_j$ equal to the class of the $j$th standard basis vector. A support $S$ is attained precisely when $\sum_{j\in S}g_j=g$. Every attained syndrome has an affine fiber whose visible image is a translate of a common linear subspace $L$. Write $d=\dim L$.

If the all-odd syndrome is attainable, its entire fiber satisfies every clause. One translate of $L$ therefore lies in $G$. Each coordinate projection of $L$ has rank at most one, as $A$ contains no affine plane. For each active coordinate $i$ write this projection as $v_i\lambda_i$, where $v_i$ joins the two local AND vertices in an edge and $\lambda_i$ is a nonzero linear functional on $L$. Choose a legal anchor that avoids this edge at each active coordinate. The only displacement in $L$ that stays legal from that anchor is zero. Its promised lift leaves at most two even rows. Holding one true literal fixed on each of those rows inside its parity fiber gives a subspace of legal visible displacements of codimension at most two in $L$. Thus $d\le2$.

There is a stronger count of *occupied* cosets in this case. For a uniform graph point $p$, call $i$ bad when $p_i$ is outside the edge for $v_i$. Each displacement in $L$ preserves legality at $p$ exactly when it is annihilated by every bad $\lambda_i$. The coset of $p$ contains $2^{d-r(p)}$ legal points, where $r(p)$ is the rank of those bad functionals. All $\lambda_i$ together separate $L$, so choose $d$ independent ones. Their bad indicators are independent fair bits. The number of occupied cosets is
$$
 4^s\,\mathbb E[2^{r(p)-d}]\ \ge\ 4^s(3/4)^d\ \ge\ (9/16)4^s.
$$
Every occupied coset must be supplied by some support of size at most two. At $q=2^s-1$ there are only $1+q+\binom q2=(4^s-2^s+2)/2<(9/16)4^s$ such supports. Smaller $q$ only decreases their count. This proves the asserted lower bound when $g=0$.

## The last possible clause when the all-odd syndrome is absent

Suppose $g\ne0$. Add a dummy index of label zero, so a singleton support becomes a pair involving that index. Eligible distinct index pairs have labels $a$ and $a+g$. They form a bipartite graph because translation by $g$ partitions the labels into disjoint pairs. Thus there are at most $\lfloor(q+1)^2/4\rfloor$ eligible supports. Each can cover at most four graph points. Since $|G|=4^s$, we get $q\ge2^s-1$.

For equality at $q=2^s-1$, the support graph would be complete balanced bipartite. In particular the dummy index must have a neighbor. Every eligible support must supply four legal points with good lifts. All the supplied sets have to be disjoint to attain the total capacity. Each occupied $L$-coset consequently contains exactly four graph points and occurs for exactly one of these supports. In particular one such coset comes from a singleton support.

On that singleton fiber all but one of the clauses are automatically satisfied. Its one even clause has an affine truth-triple image in $\{000,110,101,011\}$, and only the pattern $000$ is forbidden. Some lift satisfies this clause, so at least half of the full affine fiber satisfies it. Indeed a uniform affine input gives uniform mass on its image. Projection of the same uniform fiber is uniform on a coset of size $2^d$. Since only four visible points there are legal, $2^{d-1}\le4$, giving $d\le3$.

To locate the possible kernel, put $f(0)=1$, $f(v)=1/2$ on the six edge directions, and $f(v)=0$ on the remaining nonzero direction. For a uniform point $p\in G$ we have
$$
 4=\mathbb E\big[|G\cap(p+L)|\big]=\sum_{t\in L}\prod_i f(t_i).
$$
For $d\le2$ this sum is at most $1+3/2$. Now take $d=3$. If a coordinate has projection rank $e=1$ or $2$, group the sum by that projection. The weights $f$ on the $2^e$ possible projections sum to at most $(1+2^e)/2$. In each group at most one of the $2^{3-e}$ vectors can have all remaining coordinates zero, and every other vector has remaining weight at most $1/2$. The sum is thus at most $(1+2^e)(1+2^{3-e})/4=15/4$. It follows that some coordinate has rank three and every nonzero projection has rank three.

Projection to one such coordinate is a bijection from $L$ to $\mathbb F_2^3$. There the sum of the local $f$ values is already four. Equality forces all vectors projecting to the six edge directions to be zero in every other coordinate. Those six directions span the full three-dimensional space. Consequently $L$ is the full three-bit space of this single coordinate and is zero elsewhere.

The four legal points of the singleton coset are therefore a copy of the nonaffine tetrahedron $A$ at that coordinate. Now exactly one half of the eight visible triples in the coset are legal. The earlier one-half lower bound on the fraction of satisfying lifts must be an equality. The exceptional row's affine truth-triple image must have size two and contain $000$. Keeping its other image value cuts out an affine subspace of the full fiber. Its visible projection is affine, whereas equality of the covered set to the four legal points would make that projection the nonaffine tetrahedron. This contradiction excludes the last candidate $q=2^s-1$.

## Attainment and checks

For positive even $s$, split the gates into two blocks of $s/2$ coordinates. Each block has a one-defect affine-literal template with $2\cdot4^{s/2-1}$ clauses. Taking their conjunction gives $2^s$ clauses and at most two defects. For odd $s\ge3$, use blocks of sizes $(s-1)/2$ and $(s+1)/2$ in the same construction. At $s=1$ the single one-defect construction has two clauses and is still valid with budget two. These are exact clause counts for the affine-literal model. Implementing a nonliteral affine form by named proper 3-CNF clauses incurs additional cost.

The finite audit enumerates the 16 linear kernels in one three-bit coordinate and all 2,825 kernels in two coordinates. It counts actual coset occupancies and checks the rank-three equality classification and the strengthened bound when a whole coset is legal. [Coset audit](../audits/two_defect_and_cosets.py) · [One-defect chains in Lean](../lean/OneDefectAndBanks.lean)
