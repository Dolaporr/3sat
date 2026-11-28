# An affine extension with a strict point-clock rise and a strict drop

For a file $x$ in the $N$-bit selector catalog let $c_N(x)$ be the minimum number of executed instructions on $x$ over programs correct on the entire catalog. The program attaining the minimum can depend on $x$. Use the separate-operation deterministic RAM with $w=\lceil\log_2 N\rceil$, fixed branch labels, writable memory, register-indirect addressing and the twenty native numerical opcodes. A terminal label costs zero. There is a single sequence $x_{21},x_{22},\ldots$ of affirmative files, related by injective affine maps on complete adjacent catalogs, with
$$
 c_{21}(x_{21})\le8,\quad c_{22}(x_{22})=9,\quad
 c_{23}(x_{23})=10,\quad c_{26}(x_{26})=11,\quad
 c_{64}(x_{64})\ge19,\quad c_{65}(x_{65})\le18 .
$$
At every sufficiently large length on the same sequence, including after word-width changes, $c_N(x_N)\ge(5/3)N/w-O(1)$. The time in these conclusions counts actual instructions. These selector files have a uniform packed-word scanner taking $O(N/w)$ instructions. [Native model and scanner](nine-steps-for-the-twenty-first-negative-unit-selector.md)

## A single one-bit rule

Number bit positions from zero. An even catalog file has $k$ positive selectors $P_i$ followed by $k$ negative selectors $M_i$. There is one positive disjunction over all $k$ variables. An odd file has an additional variable in the disjunction and one further negative selector $z$. A file is satisfiable exactly when no position is both positive and negative and at least one variable is unforced by a negative selector. Giving every variable without a negative unit the value true proves sufficiency.

* At $N=2k$, $k\ge2$, append $z=M_0$ if $k$ is odd, and $z=M_1$ if $k$ is even. An old model extends. If the old disjunction is impossible in the absence of a conflict, every negative selector equals one, so the new disjunct is forced false as well.
* At $N=2k+1$, insert $1-z$ at the end of the positive bank. The new coordinate pair is $(1-z,z)$. This introduces no conflict, and its disjunct is available exactly when the old extra disjunct was available.

Each rule just copies, permutes and possibly complements coordinates over $\mathbb F_2$. Deleting the inserted position recovers the old file. Start at $x_{21}=223014$ as a little-endian packed integer. Its physical words are $(6,25,25,6,0)$. Comparing its first four words to constants suffices on this file at a cost of eight instructions. Both values of the omitted tip accept. On failure of any comparison the program can call the usual solver.

The next file has words $(6,25,19,13,0)$ and exact point clock nine. Its descendant at 26 bits has words $(6,25,13,22,17,0)$. Six mandatory original loads and an exhaustion of what four further instructions could do give a lower bound of eleven. For the matching upper bound, read the tip, read the address it names, and compare the result to 6. Test words 1 through 4 against $25,13,22,17$ using eight more instructions. On passage the tip cannot be one, since that would demand both 6 and 25 at cell 1. All six words are identified. [22-bit census and upper bound](a-single-nine-step-file-at-twenty-two-selector-bits.md) · [26-bit lower bounds and their computational scope](eleven-steps-on-a-single-twenty-six-bit-selector-file.md)

The same five-source comparison exhaustion gives the exact clocks at each intermediate length. At 23, 24 and 25 bits each file takes exactly ten instructions. At 26, 27, 28 and 29 bits each takes exactly eleven. The upper program for the last two lengths checks the word addressed by the raw value at cell four and compares it to 12; the four other literal tests rule out all other addresses. A second 22-to-23-bit increase can also be certified by charging the remaining instructions for observing numerical results. [Intermediate clocks and upper programs](eleven-steps-on-a-single-twenty-six-bit-selector-file.md) · [Independent operand-count method](four-spare-instructions-cannot-observe-their-results.md)

## What happens at a word-width change

The 64-bit and 65-bit descendants represent the same integer $12297827383881586470$. Both are affirmative. Repacking changes eleven physical words to ten. At 65 bits, check the first nine seven-bit words by literal loads and comparisons. Every value of the remaining two-bit word accepts. This is an eighteen-instruction accepting path in a correct program.

At 64 bits the eleven six-bit words are
$$
(38,28,21,21,21,37,13,42,42,42,10).
$$
Every word is pivotal. Mark its first original load. Take the actual trace with all concrete branch and address observations. For $m$ marked loads, $p$ paid factors, and $F$ acyclic literal-free components containing sources, its incidence counts give $T\ge m+p$ and $m\le p+F$. A component on one source contains no factor. One on two sources has just one binary numerical operation or branch. Each leaf source in this graph is a concrete memory word. Its base value, if observed as the address of a marked load, must be the address of some *other* source. The load of the source itself must have happened before the wire could be used. The same chronological condition excludes all ancestors of a computed wire as potential targets of that wire at a marked first load. Charged accesses elsewhere have a literal address constraint and belong to anchored components. [Trace and replay proof](charging-native-addresses-in-a-fixed-ram-trace.md)

On this row every raw value exceeds ten, except 10 at address 10, which cannot address its own marked load. A pivotal edit therefore excludes all singleton components. For each ordered pair of distinct words and each native opcode, there is a negative two-word edit which preserves the observed Boolean result in the branch case, or the computed value if it can supply a marked-load address in the arithmetic case. All those checks use a common menu of fifteen ordered replacement pairs. The Lean file checks legality at the truncated tip and computes the verdict and native operation for each candidate. A surviving edit in a free component would replay acceptance on a negative file. Every free component thus needs at least three sources, $F\le3$, and $T\ge 2\cdot11-3=19$. This proves a strict **decrease** of the actual point clock at 64 to 65; estimating the lower bound again with seven-bit operations alone would not prove a decrease. [Lean calculation and exact two-bit cofactor](../lean/AffineSelectorOrbit.lean)

The supplementary two-source packing audit gives the following lower bounds on every file in the indicated length interval along this orbit.

| Length $N$ | Point-clock lower bound |
| --- | --- |
| 23–25 | 9 (strengthened to 10) |
| 26–31 | 10 (strengthened to 11 at 26–29) |
| 32 | 11 |
| 33–36 | 10 |
| 63, 64, 65 | 18, 19, 15 respectively |

It marks all pivotal words and holds the rest fixed. For each singleton and pair it tries all legal changes. It keeps a component as possible when some operation or branch precludes all negative changes after imposing its possible free pins. To bound $F$, pack pairwise disjoint retained singletons, retained pairs and arbitrary triples. Every larger free component contains a triple, so the maximum packing is an upper bound. Higher-order components need no classification for this table. [Reproduction](../audits/affine_selector_orbit_clocks.py)

## A bound that survives every later extension

At 22 bits the two mask integers are $1830$ and $217$. The low negative bits are therefore $(1,0)$. These bits persist. For each new coordinate $j\ge11$ the rule gives $M_j=j\bmod2$ and $P_j=1-M_j$ once its positive selector has been inserted. Mark every complete physical word wholly inside one of these two alternating tails, omitting a possible unpaired tip. There are $m=N/w-O(1)$ such words, even for unaligned banks. They take at most two physical values. In each type choose the lowest zero bit, and change it to one. Its companion across the other sign plane is already one. Any nonempty set of these word edits therefore makes the file negative. The two types still have their distinct top two bits after editing at all sufficiently large widths. Simultaneous edits preserve equality, signed order and unsigned order of any pair of raw words.

A free tree on at most two words consequently needs a free address pin. Without one, editing its singleton or both sources preserves its comparisons. Any such address can be only one of the two original values or one of $20\cdot2^2$ binary outputs on them. Distinct marked loads have distinct concrete addresses. Thus the number $S$ of these small components is at most 82. Every other free component uses at least three marked sources. Writing $L$ for their number gives $S+3L\le m$, $F=S+L$. In particular
$$
 3T+164\ \ge\ 5m .
$$
The additive constant is independent of the length, the rounding of $N/w$ and the program. This proof allows fresh code and arbitrary writable memory at each length. The all-length lower bound and the strict finite drop are compatible. The lower bound grows on the scale of the number of words, and repacking can lower the point clock at one successor.

The Lean development checks the two semantic extension lemmas, orbit values, the 21- and 65-bit upper cofactors, the 26- and 27-bit upper guards and shared cofactor, the fifteen-pair 64-bit calculation and the component-count inequalities. The machine-to-graph reduction, the asymptotic application to alternating words, and the 22- and 26-bit program classifications have the separate proofs and executable checks cited above. The ordinary DIMACS maximum point clock also drops at infinitely many neighboring byte lengths. [Ordinary-file proof and suite bound](ordinary-sat-witness-suites-across-a-word-width-change.md)

No assertion of publication priority is made. For ordinary explicit SAT the desired claim still needs, for each fixed correct program and each constant, a file exceeding that constant times its encoded bit length. This orbit admits a uniform scanner below that deadline.
