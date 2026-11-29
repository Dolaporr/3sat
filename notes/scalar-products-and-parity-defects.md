# Trading simultaneous scalar AND equations for low-defect clauses

Let $T=\{000,100,010,111\}$ be the graph of one Boolean AND, with the output last. Consider a system over joint visible and auxiliary bits. It imposes arbitrary affine equations, $r$ simultaneous equations $w_j=u_jv_j$ on triples of affine forms, and $q$ clauses of three affine literals each. A defect is a clause with even literal parity. Every point of $T^s$ must have a satisfying lift with at most $h$ defects. Every such lift must project into $T^s$. The upper constructions also exclude false positives of any defect. Affine forms may be dense, affine equations are free, and none of the equations needs to be oriented as a circuit.

The simultaneous scalar products are rank-one constraints over the two-element field. Conventional multiplicative complexity counts AND gates in straight-line Boolean circuits with affine gates free. The existential model here also permits cyclic simultaneous equations, arbitrary affine constraints and auxiliary assignments. Priority for the mixed clause-versus-defect tradeoff remains unestablished. [Rank-one constraint systems, Definition 2.1](https://eprint.iacr.org/2023/552.pdf) · [Multiplicative complexity of vector-valued Boolean functions](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=919080)

Write $Q(s,r,h)$ for the minimum clause count and $d=s-r\ge1$. Then

\[
 Q(s,r,1)=2\cdot 4^{d-1},\qquad
 Q(s,r,h)=\Theta\!\left(h4^{d/h}\right)\quad(1\le h\le d).
\]

Each scalar AND equation removes exactly one coordinate from the optimal one-defect clause cost. Two defects give $Q(s,r,2)\ge2^d$, with equality for even $d$ and for $d=1$.

## A common space of translations

Inside the direction space of the affine equations, let $K$ be the joint kernel of the linear parts of all $3r$ gate forms and all $q$ row parities. Let $L$ be its projection onto the visible coordinates. Fixing both operands at every gate of a satisfying witness fixes each output too. There are at most $4^r$ possibilities for the resulting full gate tuple. Fixing that tuple and a row syndrome leaves either an empty affine fiber or a fiber with visible image one coset of $L$. The same $L$ works for all tuples and syndromes.

At each $p\in T^s$, choose a promised lift. Holding one true literal fixed in each defective row gives a subspace of $K$ whose visible image $W_p$ has codimension at most $h$ in $L$. Every translation by $W_p$ stays legal at $p$, since it preserves the gate tuple, all parities and the selected true literals. The tetrahedron filtration therefore bounds the number of legal points in any $L$-coset by $2^h$. Counting full gate tuples and syndrome supports gives

\[
 4^{s-r} \le 2^h\sum_{j=0}^{\min(h,q)}{q\choose j}.
\]

The only input to the filtration is the same $L$ and the existence of $W_p$ for every legal $p$. The local calculation is checked in Lean. The separate Lean theorem `count_with_and_gates` formalizes the count that records every gate tuple with the weaker factor $2^{3h}$, retaining the original affine-only theorem as a corollary. [Filtration proof](what-one-word-and-costs-in-a-low-defect-sat-template.md) · [Local finite lemma](../lean/AndTetrahedronSlices.lean) · [Mixed counting theorem](../upstream-checks/WordAndDefectCounting.lean)

For $1\le h\le d$, $q<h$ would give $4^d\le2^{h+q}<4^h$, which is impossible. Hence $q\ge h$, and the binomial bound $\sum_{j\le h}\binom qj\le (eq/h)^h$ gives $q\ge h4^{d/h}/(2e)$. For the upper bound impose $r$ gate equations directly on $r$ visible coordinates. Partition the other $d$ coordinates into $h$ nonempty blocks of widths at most $\lceil d/h\rceil$. The one-defect template for a block of width $b$ costs $2\cdot4^{b-1}$ clauses. Summing gives at most $2h4^{d/h}$ clauses. [One-defect construction](what-one-word-and-costs-in-a-low-defect-sat-template.md) · [Chain identities in Lean](../lean/OneDefectAndBanks.lean)

## Exact one-defect cost

The preceding count leaves only $q=2\cdot4^{d-1}-1$ below the claimed optimum. At this value

\[
  4^s = 4^r (q+1)\,2 .
\]

To cover all $4^s$ legal points, each of the $4^r(q+1)$ labels must contribute exactly two distinct points and all contributions must be disjoint. In particular some legal gate tuple realizes the all-odd syndrome. Its entire fiber satisfies, so some full $L$-coset lies in $T^s$. Every coordinate projection of $L$ has dimension at most one because $T$ contains no affine plane.

In each active coordinate the nonzero direction joins exactly one unordered pair of tetrahedron vertices. Choose a visible legal anchor outside that pair at every active coordinate. No nonzero translation in $L$ stays legal there. The promised witness at this anchor gives a subspace $W_p$ of codimension at most one, so $\dim L\le1$. Since a label contributes two points, $L$ is exactly a line. Saturation would pair every point of $T^s$ with its translate by the same nonzero generator. This contradicts the chosen anchor. Thus $q\ge2\cdot4^{d-1}$, attained by imposing the $r$ direct gate equations and taking one block on the other $d$ coordinates. This also covers $d=1$.

## Two defects

Suppose first that some legal gate tuple realizes syndrome zero. A full $L$-coset is legal. Each active coordinate projection is a line. The same choice of anchor gives $\dim L\le2$ because $h=2$. A rank-$k$ space of these edge directions requires at least $(3/4)^k4^s$ distinct cosets to cover $T^s$. Indeed, choose $k$ coordinate projections with independent scalar components. For a uniform legal input, each of their local vertices falls outside its edge with probability $1/2$, independently. If $j$ of them do, at most $2^{k-j}$ translations stay legal. Averaging the inverse coset occupancy gives the bound. Thus at least $(9/16)4^s$ cosets are needed. At $q=2^d-1$, all gate tuples together have at most $4^r(1+q+\binom q2)\le4^s/2$ available labels, too few.

Otherwise each realizable legal gate tuple has an affine syndrome image avoiding zero. The support graph on row indices and a dummy singleton index is bipartite on each such fiber, giving at most $\lfloor(q+1)^2/4\rfloor$ supports per gate tuple. Each supplied coset contains at most four legal points. Therefore $q\ge2^d-1$. Equality requires every one of the $4^r$ gate tuples to attain its maximum support count, every supplied label to cover four distinct points, and all contributions to be disjoint. Every occupied $L$-coset then contains exactly four legal points. The complete balanced bipartite graph for each gate tuple includes an edge at the dummy index, giving at least one singleton support that covers four points.

The rank-three equality argument applies verbatim to this common $L$. The singleton row accepts at least half of its affine fiber, hence $\dim L\le3$. Average coset occupancy four forces $L$ to consist of all three bits at one coordinate and zero elsewhere. Exactly half of the singleton fiber can then be accepted. Its even literal triple must range over an affine line containing zero, so its accepting part projects to an affine set. The four visible legal points at that coordinate form the nonaffine tetrahedron. This excludes $q=2^d-1$. Two equal blocks attain $2^d$ at even $d$, and the one-defect construction attains two clauses at $d=1$. For odd $d\ge3$ the two nearly equal blocks give $5\cdot2^{d-2}$ as an upper bound. [Support graph and rank-three equality proof](two-parity-defects-for-independent-and-gates.md)

## Effect on the RAM question

At $h=0$ the counting inequality forces $r\ge s$ for a system recognizing all of $T^s$. At $r=s$, $s$ direct AND equations suffice without any clauses. Lean separately verifies the zero-defect gate lower bound by fixing one operand per gate and counting points on each legal flat. A native packed AND already supplies $w$ scalar products in one word instruction. The counts above charge dense witness constraints and scalar gates. An unrestricted deterministic SAT solver is charged for its executed word instructions. [Zero-defect Lean proof](../upstream-checks/AndFlatBranchCover.lean) · [Matching clock on ordinary SAT files encoding these relations](what-one-word-and-costs-in-a-low-defect-sat-template.md)
