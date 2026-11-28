# An ordinary SAT witness that every short list of successors loses

A procedure that transfers an exact clock from a common hard file to its next byte has to handle changes of the RAM word width. There are infinitely many adjacent byte lengths for ordinary proper DIMACS 3-SAT at which **every choice of a successor file loses an unbounded number of executed steps** in the pointwise optimum. The loss persists even when one program must handle a prescribed list of up to $2^{2B/w^2}$ different successors, of either verdict. Here $B=2^w$ and the predecessor length is $B-8$ encoded bits. The program specializing to the list remains correct on every ordinary SAT file.

Use the repository's separate-load, separate-branch RAM with initially zero scratch, arbitrary finite fixed-label program text, and width $16\lceil\log_2(N+2)/16\rceil$ at encoded length $N$. A single read obtains one word; a comparison with an immediate has two fixed successors. The lower bound uses the opcode set of the sparse-edit theorem. For a set of files $S$ define
$$
 K(S)=\min_{P\text{ correct on ordinary SAT}}\max_{G\in S}t_P(G).
$$

**Theorem.** For every sufficiently large multiple $w$ of sixteen there is a satisfiable proper file $F$ of length $B-8$ such that, for each byte-aligned length $B+a$ with $0\le a\le8B/w$ and every nonempty set $S$ of up to $2^{2B/w^2}$ proper files of that length,
$$
              K(\{F\})-K(S)\ \ge\ 3B/w^2 .
$$
In particular all verdict-preserving maps to the next byte fail to carry the full point clock of this $F$. Even taking exponentially many target choices in this range cannot preserve it. The same loss applies if the predecessor suite contains $F$. For a tree of byte extensions with at most $b\ge2$ children at every node, all descendants at depth $d$ number at most $b^d$. The loss therefore holds on every such level while $d\log_2 b\le 2B/w^2$ and the length stays in the theorem’s interval.

## An exact-membership program with two instructions per word plus a logarithmic overhead

For $s$ distinct files of a fixed public length occupying $m$ physical words, with their true labels, there is one correct program taking at most
$$
                    2m+2\log_2s+O(1)
$$
instructions on each. The constant does not grow with the code or the suite. Make the program a trie on successive words. At a prefix with $z$ possible files, load the next word. Order its distinct possible values numerically and give each a weight equal to its number of completions. Choose a weighted median so the strictly smaller and strictly larger sets each have total weight at most half. Compare the loaded word with this median for equality. On a match proceed to the next physical word, verifying the literal just matched. On mismatch one unsigned comparison chooses the smaller or larger subtree of possible keys. Repeat there on the already loaded register. An empty subtree falls back to an ordinary correct SAT solver. The values and pivots reside in the finite program.

If the matched value has weight $u$ and the search incurred $h$ failed pivots, then $2^hu\le z$. Its cost is one load, one successful equality and two branches per failed pivot. Along a complete matched path each $u$ becomes the next word's $z$; multiplication gives $2^{\sum h}\le s$. This proves the displayed bound. A mismatch at any word prevents returning a stored label unless another complete file has matched. Check the public length in advance; one extra comparison of a width-detecting literal against zero prevents wraparound when the same text is run at a smaller word width. The direct loads and guards preserve the original input for an ordinary fallback solver. This improves the leading coefficient in the previous $5m+\log_2s$ finite-suite trie bound in the sparse-suite regime. Code length is unrestricted. [Earlier trie construction and code-size distinction](code-bits-needed-to-fit-a-finite-sat-suite.md)

Lean verifies the halving invariant and the telescoping bound for any sequence of matched words. A separate audit constructs the actual comparisons, checks the step count on each member and sends each nonmember to fallback across 1,016 finite suites. [Lean path proof](../lean/SuiteMedianClock.lean) · [Exact execution audit](../audits/suite_weighted_median_steps.py)

## The gap at the byte boundary

At $B-8$ the native width is $w$. The sparse-edit theorem gives a positive $F$ on which *every* globally correct program executes at least $2(\lceil(B-8)/w\rceil-256)$ instructions. It uses complete proper clauses pinning variable names and five legal word settings. Every edit away from the common center gives a negative file. The proof counts charged constraints on an arbitrary writable RAM execution. [Ordinary-file theorem, its opcode hypotheses, and its verification scope](exact-executed-clocks-for-sparse-word-edits.md)

At $B+a$ the width is $w+16$ throughout the interval in the theorem. The exact-membership program on $S$ uses at most $2\lceil(B+a)/(w+16)\rceil+2\log_2|S|+O(1)$ steps. Subtracting its upper bound from the predecessor lower bound yields at least
$$
 \frac{32B-2wa}{w(w+16)}-\frac{16}{w}-514-2\log_2|S|-O(1).
$$
For $w\ge16$, $wa\le8B$ and $w+16\le2w$, the first term is at least $8B/w^2$. Subtracting the suite overhead leaves $4B/w^2-O(1)$, eventually greater than $3B/w^2$. The theorem even permits all the byte lengths in the stated interval simultaneously, with a separate allowed suite at each length. A preliminary binary search on the public length chooses the corresponding code in $O(w)$ comparisons, absorbed by the same slack for large $w$.

At the immediate successor, the leading gap term is $(32-o(1))B/w^2$. The conclusion remains a positive gap of order $B/w^2$ whenever $\log_2|S|\le\eta B/w^2$ for any fixed $\eta<16$.

The same two pointwise bounds give a simple description of the entire single-file statistic. The maximum over proper files of length $N$ of their minimum time across correct programs is $2\lceil N/w(N)\rceil+O(1)$ at every sufficiently large byte-aligned $N$ in this model. The lower witness can always be chosen satisfiable. The upper bound checks a target file word by word, then falls back on mismatch. Consequently an induction that insists on a nondecreasing *maximum* point clock also fails at these byte boundaries, including when it can replace the old witness altogether.

In fact, write $H(N)$ for this maximum and $a_*=(B-8)(w+16)/w-B$. Throughout the next width plateau,
$$
 H(B+a)-H(B-8)=2(a-a_*)/(w+16)+O(1).
$$
Thus the extremal point clock recovers its old level after about $2B/w$ additional bytes. The uncertainty is only $O(w)$ bits in the location, from integer word counts and the constant-size prefix. Recovery of the maximum can use a new witness file.

The target for ordinary SAT fixes the program before choosing its counterexample. The theorem here allows a different correct program for each successor suite, including code containing all its files. A program with a small fixed code budget need not be able to implement this trie. This establishes a failure of the proposed point-clock induction while leaving open a program-dependent size induction and all three unrestricted asymptotic time exclusions. The classical RAM time–space lower bounds impose a simultaneous workspace bound. [Fortnow and van Melkebeek](https://doi.org/10.1145/1101821.1101822)
