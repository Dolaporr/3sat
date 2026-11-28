# Three adaptive XOR queries permit exactly two additional unread selectors

For $q=p^e$ with $p\ge5$ prime and $e\ge1$, the sharp unread allowance on the modular SAT files is $8q-2$ with three arbitrary binary parity queries and both low coordinate sums supplied for free. At $q=5$ the allowances with zero, one, two and three parities are respectively $16,26,36,38$. Each is the largest number of selectors that a correct algorithm can omit on any satisfiable input over all admissible weight lists with sufficiently many positions. At a fixed length $m$, cap the appropriate allowance at $m$. The deterministic algorithm may choose all its queries adaptively. [File construction](two-modular-sums-and-unread-sat-pins.md) · [One parity](one-adaptive-parity-on-modular-sat-files.md) · [Two parities and the signed-axis construction](two-adaptive-parities-on-modular-sat-files.md)

Give each position a label in $\mathbb F_2^3$ and a nonzero weight in $(\mathbb Z/q)^2$. Call a nonempty set of positions usable if its labels sum to zero and its weights sum to a nonzero vector. We prove that $2k+5$ positions suffice to obtain $k$ pairwise disjoint usable sets for every $k\ge1$. The classical multiwise Davenport constants count disjoint zero-sum sets in a single group. Here each set must simultaneously avoid a zero sum in a second group. The finite certificates use the seven nonzero members of $\mathbb F_2^3$. Priority for this two-group packing statement has not been established. [Freeze and Schmid on multiwise Davenport constants](https://arxiv.org/abs/0905.4248)

## Removing singletons and pairs

A position of label zero is usable by itself. If two positions have the same label and their weights are not opposites, they form a usable pair. Repeatedly remove such sets. Once none remains, each nonzero label occurs at most twice. Otherwise three nonzero weights would be pairwise opposite in a group of odd order. Two copies of a label necessarily have opposite weights. If $c<k$ sets were removed, at least $2(k-c)+5$ positions remain and there are at most 14. Discard at most one to make the number odd. This preserves the lower bound since $2(k-c)+5$ is odd. Thus it suffices to find one, two, three and four more usable sets when the remaining odd size is 7, 9, 11 and 13 respectively.

At size seven the parity matrix has rank at most three. Let its binary kernel have dimension $d\ge4$, and form a generator with $d$ rows. If every kernel word had zero weight sum then the sum of weights on positions of each nonzero generator-column type would be zero. To see this, take the weight sum over a kernel word indexed by $v\in\mathbb F_2^d$, multiply by $(-1)^{v\cdot u}$ and sum over $v$ for any nonzero type $u$. This gives $-2^{d-1}$ times the desired weight sum, and the multiplier is invertible modulo odd $q$. Each occurring nonzero column type would require at least two positions. Rank $d$ requires at least $d$ such types, contradicting $7<2d$.

## The finite certificates and their interpretation

Identify the seven nonzero labels with the binary digits of the integers 1 through 7, with vector addition given by bitwise XOR. Each profile below lists multiplicities in that order. An invertible linear relabeling preserves their XOR and does not change the weights. The table gives every profile of the three required sizes up to these relabelings. A string such as 347 in the right column means one set containing one position of each of labels 3, 4 and 7. Every displayed set has label sum zero. Each label is used no more often than it occurs.

| Size | Profile | Sets of labels |
| ---: | --- | --- |
| 9 | 0012222 | 347, 4567 |
| 9 | 0021222 | 347, 356 |
| 9 | 0111222 | 246, 356 |
| 9 | 0121212 | 257, 347 |
| 9 | 0121221 | 246, 356 |
| 9 | 1111122 | 167, 246 |
| 11 | 0122222 | 246, 347, 356 |
| 11 | 1112222 | 145, 2367, 4567 |
| 11 | 1121222 | 123, 356, 4567 |
| 13 | 1222222 | 246, 257, 347, 356 |

A doubled label used once gives its set a free choice between opposite nonzero weights. A doubled label used in two sets gives one set either of the two weights and forces the other set to take its negative. Single occurrences have fixed weight. Make a graph on the sets: a shared choice gives an edge, while a choice available to just one set marks its vertex. In every row of the table, each connected component has a marked vertex or an even cycle. Two parallel edges count as an even cycle. The audit checks this property and checks the coverage of all profiles by enumerating the ordered independent triples that can serve as images of the binary coordinate basis. [Explicit certificates and full finite replay](../audits/three_parity_fano_packets.py)

**Choice of signs works for arbitrary weights.** In a marked component keep a spanning tree rooted at a marked vertex and its private choice. Fix the choices on the other edges and all unused private signs arbitrarily. Process from leaves to the root. At every nonroot vertex, its edge to its parent allows two choices differing by twice a nonzero weight, so at most one can give zero. At the root its private sign gives the same guarantee.

In a component with an even cycle, retain that cycle with trees attached. Fix extra choices and process the trees towards the cycle. At a cycle vertex, at most one value of the second edge is forbidden for each value of the first, and conversely. If some vertex forbids at most one of the four sign pairs, select a perfect matching in each other vertex's binary compatibility relation. Such a matching exists since each sign on either side has a compatible neighbor. These matchings give two possible assignments as one follows the complementary path through the cycle. Their two distinct sign pairs cannot both be forbidden at the remaining vertex.

In the last case every vertex forbids two pairs. At any vertex the two forbidden pairs have opposite signs in both coordinates. Adding the two zero sums shows that twice the contribution from its already fixed choices is zero. Thus that contribution is zero, and the incident edge weights coincide up to sign. This propagates through the cycle. Give each vertex two equal incident contributions, alternating their common sign between neighboring vertices. Every edge then contributes opposite weights at its endpoints, consistently around the even cycle. The vertex totals are twice nonzero weights. This argument also covers the two-edge cycle. It proves that the entire row of the table can be realized by disjoint usable sets over every odd modulus.

## The SAT threshold and matching example

Take $k=4q-3$. Starting with $8q-1=2k+5$ unread positions, the packing yields $k$ usable sets. Apply Ayre's unlabelled lifted zero-sum theorem to the integer sums on these sets. A union has low weight zero, high weight nonzero modulo $q^2$, and combined label zero. On the actual accepting execution the three labels of each selector are its membership bits for the queries seen on that path, padding unused queries with zeros. Assign the signed weights of the toggles at that input. The union edit preserves all three replies, the supplied low sums and every raw value already observed, while changing satisfiability. [Unlabelled arithmetic theorem](https://github.com/LuminaBench/solved-conjectures/blob/7b767c50338aa96ea4de366c9ad25de4127a2669/solves/rank-two-prime-power/paper.tex)

Use the $8q-4$ signed-axis example with the first two bits as in the two-parity result, and give each of its labels third bit zero. Append two positions with weights $e_1,-e_1$ and label $(0,0,1)$ on each. Matching the all-zero third reply selects both or neither of the new pair, contributing zero in either case. The first two parities and low sums then certify the original core. This leaves exactly $8q-2$ selectors unread on the all-zero input. Deleting positions or probing appended positions handles every $m$. At fixed $q$ the conclusion forces input reads of order $N/\log N$ in the ordinary spaced DIMACS encoding.
