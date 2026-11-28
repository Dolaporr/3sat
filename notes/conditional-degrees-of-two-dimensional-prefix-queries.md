# Conditional polynomial degrees of grid prefixes and Walsh queries

A sequence of modular queries on a grid of side $m$ has total conditional certificate degree $\Omega(m^2\log^2 m)$ at the all-zero input. Each individual lower bound allows the complete residues of every earlier prefix for free, as well as the current low residues. A fixed RAM computes every answer in $O(m^2)$ word steps. The family encodes an annotated verification problem in ordinary 3-CNF with $O(m^2\log m)$ bits. Thus even conditional degrees that sum to more than this encoded length can occur on a sequence with a linear-time verifier. On $M=2^r$ sites a Walsh transform gives a stronger gap. The summed conditional degrees are $\Omega(M^{\log_2 3})$, and all answers take $O(M\log M)$ word work. Both results use the same nontrivial-character inequality. [Modular polynomial queries](polynomial-queries-after-the-two-low-residues.md)

## The conditional problem at one cut

Let $m=2^d$ and index sites by $1,\dots,m$ in both coordinates. Each site has four independent Boolean input pins. In bank $p\in\{5,7\}$, its signed contribution is $x_{p,+}-x_{p,-}$. Let $S_p(a,b)$ be the integer sum of these contributions in $[1,a]\times[1,b]$. For every $1\le a,b<m$ ask whether

$$
      S_5(a,b)=0\pmod {25},\qquad S_7(a,b)=0\pmod {49}
$$

both hold. The order is specified below. All answers at the zero input are affirmative.

At a fixed endpoint, give the procedure both sums at **every earlier endpoint** modulo 25 and 49 respectively, and both current sums modulo 5 and 7 respectively. On the zero transcript these supplied values are all zero. The procedure must decide the current question correctly on every input consistent with these values. Its further observations are Boolean answers to polynomials in the **original pins** over one field. Observations may depend on preceding observations *within this question*. Charge their multilinear degrees on the all-zero accepting path. The field may be selected separately at each endpoint. A raw pin read has degree one. The same lower bound holds for every polynomial $P$ equal to one at the origin and zero on the conditional inputs giving a negative verdict. For an adaptive path take the product of the observed polynomials or their complements according to the observed Booleans. Booleanity on conditional inputs suffices. The result even permits arbitrary field coefficients depending on the endpoint and the supplied values.

This is a sum of prices for answering the individual questions starting with their specified public histories. A privately retained table, earlier internal query replies, or other unpriced pin-dependent advice would change the interface. The RAM below uses such a table.

## Disjoint signed edits

Recursively bisect the site interval $(0,m]$. Give its midpoint endpoint $m/2$ depth zero, and give the midpoints of its two halves depth one, continuing through depth $d-1$. Thus every endpoint $a\in\{1,\dots,m-1\}$ has a unique interval $I_a=(l,l+2h]$ with midpoint $a=l+h$. Its interior endpoints $l<c<l+2h$ all have at least the depth of $a$, with equality only at $a$. Order endpoint pairs by increasing sum of their two depths, breaking ties lexicographically. For a current pair $(a,b)$, no earlier pair lies in the *open* midpoint intervals of both coordinates. Indeed both depths would then be at least the current depths, and equal sums would force the very same pair.

Write $I_b=(s,s+2k]$. Choose the bank $p\in\{5,7\}$ different from the characteristic of the observation field. For each $l<u\le l+h$, $s<v\le s+k$, make one edit by turning on the four pins of signs $+,-,-,+$ respectively at

$$
           (u,v),\quad(u+h,v),\quad(u,v+k),\quad(u+h,v+k).
$$

All $hk$ edits have disjoint corners. At endpoint $(c,e)$ the change is

$$
 [u\le c<u+h]\,[v\le e<v+k].
$$

It is zero at every earlier endpoint and one at the current one. This preserves even the earlier *integer* sums, simultaneously. Partition the edits into $t=\lfloor hk/p\rfloor$ disjoint groups of size $p$, discarding leftovers. Give each group one Boolean switch $z_j$ and fix all other pins to zero. These switches preserve the supplied current low sums too. On this cube the current verdict is affirmative exactly when $\sum_j z_j=0\pmod p$. Each original pin becomes a switch or a constant, so multilinear degree does not increase.

Restrict $P$ to this cube, getting $g(0)=1$. Its support has switch count divisible by $p$. In an extension of the observation field choose a primitive root $c$ of order $p$. The character $\chi(z)=\prod_j c^{z_j}$ satisfies $\chi g=g$. For completeness the products of the functions $c^{-z_j}$ over subsets are a basis, and the terms indexed by subsets of size at most $D$ span exactly the functions of degree at most $D$. This follows from $c^{-z_j}=1+(c^{-1}-1)z_j$. Multiplication by $\chi$ sends each such term to the product of the $c^{z_j}$ over the complementary subset in the corresponding second basis. A nonzero coefficient of $g$ on subset $U$ therefore gives $\deg g\ge |U|$ and $\deg(\chi g)\ge t-|U|$. Consequently

$$
         \deg P\ \ge\ \left\lceil\tfrac12\lfloor hk/p\rfloor\right\rceil .
$$

This applies to each zero-input transcript, including ones obtained by different procedures over different fields at different endpoints. [Lean proof of the character inequality](../upstream-checks/lumina-rank-two/CharacterPacketDegree.lean)

## Summation and an actual static verifier

At each of the $d$ one-dimensional depths, the half-lengths $h$ of all intervals sum to $m/2$. Across all $(m-1)^2$ endpoint pairs, $\sum hk=(dm/2)^2$. Taking $p\le7$ independently at each cut gives the explicit total lower bound

$$
              \frac{d^2m^2}{56}-\frac{(m-1)^2}{2}.
$$

The RAM forms the two tables of prefix residues by one sweep along each axis, reducing modulo the fixed moduli after every addition. Every grid point costs constant work. An endpoint query then uses two array reads and two zero tests. The code and the table layout are fixed independently of all pin values. The zero-input history is used only for the lower bound. The algorithm is correct on arbitrary signed pin settings. To emit every answer in prescribed order, tabulate midpoint depths by recursively visiting the intervals and bucket the endpoint pairs by depth sum in lexicographic insertion order. The total is $O(m^2)$ word work and space.

Here is a single static SAT verification family. Include an independent Boolean annotation $b_{a,b}$ for each queried endpoint. A fixed fan-in-two Boolean circuit computes the residues by the same two sweeps, tests the residue equalities, compares each answer to its annotation and ANDs all comparison bits. The constant moduli give a constant gate count per site per sweep. Represent the circuit with equivalence clauses and assert the output. Pin every input and annotation by its own unit. For each pin, enforce that two named variables are complementary. This allows either value to be selected by one positive literal with equal-width names ending in 2 or 3. False anchors pad unary and binary clauses to width three, and a constant anchor gadget fixes their values. Use distinct gate and pin names and simplify repeated operands before padding. This produces $O(m^2)$ clauses of $O(\log m)$ bits with a fixed layout. The resulting file is satisfiable exactly when **all** annotations are correct, including on edited inputs with any number of inaccurate annotations.

On the public layout, the same RAM computes all answers and checks all annotations, independently of any previous file or its edit history. At most linear work in the encoded length $N$ suffices even to check that the entire supplied syntax is the specified template before using the shortcut. For example, use fixed-width decimal slots padded with whitespace and obtain the canonical decimal strings of all identifiers by a counting pass in $O(m^2\log m)$ time. The full comparison and pin decoding fit the same bound. Incorrectly annotated files in the family are rejected. For general SAT a failed template check can dispatch to an ordinary complete solver. The lower bound above applies to separate conditional certificates for prefix queries. The static verifier computes that final conjunction in one run.

## A tensor extension

On $[m]^r$ use the $r$-coordinate prefix query and order endpoints by the sum of their midpoint depths. Give each site the same four independent pins. For half-lengths $h_1,\dots,h_r$, choose one point in the lower half of every coordinate interval. At the $2^r$ corners obtained by optionally adding the corresponding half-length, flip a pin with sign $(-1)^{\#\mathrm{upper\ coordinates}}$. Its prefix increment is the product of the $r$ one-dimensional interval indicators. Different choices have disjoint corners and each earlier endpoint misses at least one interval. There are $\prod h_i$ moves. Grouping by $p$ and applying the same character yields the total lower bound

$$
           \frac{1}{14}(dm/2)^r-\frac12(m-1)^r .
$$

The verifier computes all residues in $O(rm^r)$ word operations by one cumulative sweep per axis. Each sweep is a line-by-line recurrence requiring only a site and its predecessor at a fixed stride. The corresponding Boolean circuit has $O(rm^r)$ gates and its 3-CNF has $O(rm^r\log(rm^r))$ bits.

In particular take $m=32$, $r\to\infty$, and $M=32^r$ sites. The summed conditional degrees are at least $80^r/14-31^r/2$. Their growth is $\Omega(M^{\log_{32}80})$, with exponent about 1.2644. The actual prefix work is $O(M\log M)$, and the annotated files use $O(M\log^2 M)$ bits. Dyadic depth and order can still be computed uniformly in $O(rM)$ steps at this fixed side. This gives a polynomial gap using prefix queries alone.

## A larger gap for the Walsh transform

Give each of $M=2^r$ sites $v\in\{0,1\}^r$ the same pair of signed pins per bank. For each row $s\subseteq[r]$ compute the two signed sums

$$
       W_p(s)=\sum_v (-1)^{\sum_{j\in s}v_j}
                      (x_{v,p,+}-x_{v,p,-}).
$$

Ask whether both sums vanish modulo 25 and 49 respectively. Process rows in order of nondecreasing cardinality with any fixed tie order. At the zero transcript supply the same information as before, including the full two residues for all earlier rows and the low two for the current one.

Fix $s$ and choose $p$ different from the field characteristic. Partition the cube into its $2^{r-|s|}$ disjoint faces with the coordinates outside $s$ fixed. On each face one switch turns on the signed pin agreeing with the sign of the current Walsh row at each site, in the chosen bank. This increases $W_p(s)$ by $2^{|s|}$. For an earlier row $t$, some coordinate in $s$ is absent from $t$. Pairing the sites of the face that differ at this coordinate gives opposite contributions to $W_p(t)$. When $s$ is empty it is the first row and there are no earlier constraints. Group $p$ faces per switch. The current low residue remains zero, and each switch now increases the high carry by $2^{|s|}$ modulo $p$. This increment is invertible since $p$ is odd. The character argument gives at least one half the integer part of $2^{r-|s|}/p$ as the conditional certificate degree at this cut. The choice of the observation field can vary with $s$.

Summing over the rows yields at least

$$
       \frac12\left(\frac{3^r}{7}-2^r\right)
       =\Omega(M^{\log_2 3})
$$

in conditional degree. For the binomial sum use $\sum_s 2^{r-|s|}=(2+1)^r$. The native algorithm performs $r$ passes through pairs of positions in each bank. In pass $j$ replace the values $a,b$ at two sites differing in bit $j$ by $a+b,a-b$ in the fixed residue ring. The resulting entries are exactly the Walsh sums modulo $p^2$. This uses $O(Mr)$ word operations and $O(M)$ storage. The row order itself can be produced by counting the set bits of labels from their halves and bucketing by that count. The annotated verifier compares its computed verdict at every row to its supplied annotation. Equivalence gates and pin clauses as above yield $O(Mr)$ clauses and $O(Mr\log(Mr))$ encoded bits, with a uniform template independent of hidden edits.

There is a still faster test for the specialization in which **every annotation is affirmative**. The square of the Walsh matrix is $M$ times the identity, by character orthogonality. Since $M$ is invertible modulo 25 and 49, the two entire transformed arrays vanish exactly when the two arrays of site contributions vanish. Each site contribution is $-1,0$ or $1$, so testing equality of the two local pins in each bank suffices in $O(M)$ word operations on decoded pins. This applies to every pin setting under that annotation. It illustrates why the all-zero lower bounds for individual cuts cannot be added as independent work in one SAT decision.

The audit replays corner edits and grouped switches against the actual previous sums for primes 5 and 7, compares exact prefix and Walsh answers with the two sweep algorithms, and verifies small certificate-degree lower bounds in characteristic two by row span. The proofs give the asymptotic bounds. [Independent audit](../audits/conditional_prefix_rectangle_degrees.py)
