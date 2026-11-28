# Three symbols suffice for a nonregular algebraic insertion orbit

Start with a finite string. At any step choose any gap between consecutive symbols $a,b$ and insert $f(a,b)$ there, leaving both neighbors intact. Over a two-symbol alphabet the descendant language of every finite seed is regular, even if the rule permits several choices of symbol at a gap. Over three symbols a fixed **affine** rule already gives a nonregular language. A quadratic rule using both parents gives a second example with an exact description by Motzkin walks. Both ternary languages here have deterministic linear-time recognizers. These are the boundaries of one proposed SAT witness construction. [Binary classification for all 256 relations](every-binary-neighbor-insertion-orbit-is-regular.md)

## A one-parent affine rule

On $\mathbb F_q$ of prime order use $f(a,b)=a+1$ and keep the rightmost zero of the seed $00$ as a sentinel. Equivalently the construction below works in the cyclic group of any order $q\ge2$. The other letters of a descendant are a preorder traversal of an ordered rooted tree, starting at its leftmost root $0$. Each letter has its node's depth modulo $q$. Indeed an insertion adds the new first child of its left neighbor. Conversely, insert the children of a node in reverse sibling order and then recursively build their descendants. Every ordered tree is realizable.

Starting at depth zero, a list of interior node depths is a legal preorder list precisely when each is positive and each is at most one more than the preceding depth. A stack of ancestors constructs the tree. For consecutive observed residues $a,b$ let $\delta(a,b)$ be the greatest integer at most one congruent to $b-a$ modulo $q$. Add these increments beginning at the root, ignoring the final sentinel. The resulting walk attains the greatest possible depth after each prefix. Any legal assignment of depths is bounded above by it, since all candidate increments belong to the same residue class and are at most one. If every interior greedy depth is positive, the greedy depths themselves specify a tree. This is a deterministic one-counter test.

At $q=3$ the candidate words $01(201)^i(021)^j0$ pass exactly when $i\ge j$. Immediately after the first interior 1 the height is one, each block 201 raises it by three and each block 021 lowers it by three. Distinct prefixes indexed by $i$ therefore have distinguishable suffixes. This proves nonregularity from one seed under one degree-one successor. Cyclic letter insertion on a four-letter alphabet already appears in the insertion-system literature. The contribution claimed here is the calculation for this precise model and its juxtaposition with the binary classification. Publication priority for the threshold is unestablished. [Ivanov, Example 3.3.5, crediting Verlan](https://lacl.fr/~sivanov/lib/exe/fetch.php?media=phd.pdf)

## A rule depending on both parents

Keep the seed $00$ and take
$$
              f(a,b)=a+1-(a-b)^2 \quad\text{over }\mathbb F_3 .
$$
Write $F,U,D$ for a flat edge, a change of $+1$ modulo three, and a change of $-1$ modulo three. On equal endpoints the operation inserts their successor. On unequal endpoints it copies the left endpoint. Its local edge substitutions are therefore
$$
                  F\to UD,\qquad U\to FU,\qquad D\to FD.
$$
A terminal may always be left as it is. A Motzkin word over $F,U,D$ has integer height zero at the end and nonnegative height throughout, where $F,U,D$ contribute $0,1,-1$.

Let $A$ be the words derivable from a flat and $P=A^*$. The word from an up edge consists of any sequence of flat descendants followed by the terminal up edge. The analogous statement holds for a down edge. Consequently
$$
                 A=\{F\}\;\cup\;PUPD.
$$
All words in $P$ are Motzkin by induction. Conversely every Motzkin word is a concatenation of single flats and excursions $U M D$ with $M$ Motzkin. Such an excursion belongs to $A$ as soon as $M\in P$. Induction on length gives the opposite inclusion. The descendants of the seed thus have one flat edge, or a Motzkin edge word ending in a down edge. Splitting at the matching up edge of the last down step gives the displayed decomposition. [Lean equivalence between derivation trees and the Motzkin grammar](../lean/TernaryInsertionWalks.lean)

There is a direct regular-language test for nonregularity. Intersect the descendant strings with $(012)^*00(210)^*$. The word with exponents $i,j$ has edge increments $U^{3i} F D^{3j}$, so it is reachable precisely when $i=j$. One explicit six-insertion history is
$$
 00\to010\to0110\to01210\to012210\to0120210\to01200210 .
$$
Repeating it in the central gap produces every equal-index word.

The two descriptions give uniform algorithms, including when a fresh gap is chosen at every step. For the quadratic rule track height, minimum prefix height, endpoints and the final edge. For the affine rule track the greedy height and positivity. With a fixed alphabet and packed input one can tabulate block counts and minimum prefix sums in $o(N/\log N)$ steps for blocks of a sufficiently small constant times $\log N$ symbols. Construct each entry from its shorter prefix, for each possible preceding symbol. Precomputing a native radix or two-bit block table of size $N^{1/3}$ suffices. Then a single word scan recognizes the language in $O(N/\log N)$ steps for $N$ encoded bits. These bounds concern these rules; nonregularity alone cannot make the processing cost exceed one scan. [Direct check against insertion histories](../audits/ternary_algebraic_insertions.py)
