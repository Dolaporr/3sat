# The code length of one known model detects an arbitrary SAT instance

Let a lossless encoder for satisfying assignments have a common integer output length $k(F)$ on every model of a shared formula $F$. Suppose its width is within one bit of optimal on every satisfiable proper 3-CNF. For $M=\#F$ this means

$$
       \lceil\log_2 M\rceil\le k(F)\le\lceil\log_2 M\rceil+1 .
$$

The lower bound follows from injectivity. On two ordinary files differing in one physical bit, even the length on the **same known all-zero assignment** can be forced into disjoint ranges. The decision problem concealed in this change is unrestricted 3-SAT. Both files are always satisfiable and each clause contains a visibly negative literal. The distinction between easy satisfiability and hard exact counting for Boolean constraint languages is classical. The construction below gives the common-width threshold and one physical edit explicitly. [Creignou and Hermann, *Complexity of Generalized Satisfiability Counting Problems*](https://doi.org/10.1006/inco.1996.0016)

## A proper three-literal construction

Take an arbitrary proper 3-CNF $H$ with $v$ occurring variables, and count assignments on those variables. Rank its distinct positive variable names in increasing numerical order. Use the consecutive target names $1,\ldots,7+2v$, all of which occur. Names $1,2,7$ are false anchors. Include the seven proper clauses on these three names that exclude in turn each of their seven nonzero settings. Each excluded setting has a one and therefore its blocking clause has a negative literal. Add $(\neg x_6\lor x_1\lor x_2)$ to pin name 6 false. Let $b=x_4$, $d=x_3$ and $z=x_5$. Enforce $d=b$ and $z\Rightarrow b$. Pad each binary clause with $x_1$ to obtain a proper ternary clause.

For each old variable of rank $i$ use $p_i=x_{2i+6}$ and $n_i=x_{2i+7}$. When $b=1$, these bits say that its positive and negative literals, respectively, are false. Include

$$
(\neg p_i\lor b),\quad (\neg n_i\lor b),\quad
(\neg b\lor p_i\lor n_i),\quad (\neg p_i\lor\neg n_i).
$$

Pad the binary clauses as above. Translate each source clause into a disjunction of three *negative* rail literals, using $\neg p_i$ for a positive occurrence and $\neg n_i$ for a negative occurrence. Finally write the selector line `-4 -7 1 0`. Call this the open formula. Changing its digit `7` to `3` closes it. Both digits are ASCII bytes and their XOR is four. Header, variable names, clause count, file length and planted model remain identical.

At $b=0$ all rails, $z$, $d$ and all anchors are zero. This gives exactly one model. At $b=1$ the selector with $-7$ is true, $d=1$, every rail pair has exactly one true bit and the $z$ bit is free. Taking $p_i=1-x_i$ and $n_i=x_i$ gives a bijection from the enabled models to a model of $H$ and a free bit. The closed selector contains $-3$ instead and forbids $b=1$. Thus

$$
     \#F_{\mathrm{closed}}=1,\qquad
     \#F_{\mathrm{open}}=1+2\#H.
$$

The common width on the planted assignment is always at most one on the closed file. On the open file it is at least two exactly when $H$ is satisfiable. The test only needs to distinguish lengths below two from lengths at least two. Its verdict is independent of all tie choices the encoder can make within its one-bit allowance. If $H$ is unsatisfiable, both widths lie in $\{0,1\}$ and they need not agree.

The ordinary construction costs $O(h)$ encoded bits and deterministic RAM steps for source length $h$. A decimal digit trie yields the distinct names in lexical order. Appending the names to a bucket for each digit length while traversing, then reading the buckets by increasing length, gives numerical order in $O(h)$ steps. Each new rank is at most the original positive numeral, so each translated occurrence costs at most its original digit count plus a constant. There are $v$ groups of rail guard clauses of constant size apart from their names, whose combined lengths are $O(h)$. The constant prefix, clause count and variable bound fit the same budget. The all-zero assignment to the dense target names takes $O(v)$ bits even when supplied explicitly. A uniform polynomial-time encoder and decoder within one bit exist exactly when SAT is in P. The forward reduction above only invokes the encoder once. The converse uses approximate counting and arithmetic coding. [Arithmetic code and the exact-width boundary](arithmetic-coding-for-the-models-of-a-shared-sat-formula.md)

## Many compulsory reads for encoding the same zero assignment

Repeat the open selector $m$ times at known separate positions. Changing any one selector to closed makes the enabled branch impossible. On the all-open formula with satisfiable core, every correct deterministic encoder must read every original word containing one of the control digits, provided they occupy distinct words. Otherwise the corresponding one-bit edit produces the same execution and the same output length on the same planted assignment. This conclusion allows unlimited workspace and arbitrary numerical instructions obeying the one-word-load interface. If the encoder first overwrites an original word without reading it, the same indistinguishability argument applies.

For canonical sources choose $m=\max(1,\lfloor h/\log_2(h+2)\rfloor)$ and separate successive controls by $D\lceil\log_2(h+2)\rceil$ ASCII spaces, with $D$ a fixed sufficiently large constant for the chosen word-width coefficient. The resulting length is $N=\Theta(h)$ and the $m=\Theta(N/\log N)$ switches occupy distinct words for all sufficiently large $h$. Hence the length requirement alone forces a packed scan on those inputs. A correct ordinary SAT decider can check that each clause contains a negative literal, accept every variant in linear encoded time, and invoke its general SAT routine when the check fails. It needs no information about the code length or the source model count to accept these inputs.

A fixed allowance of $r\ge1$ extra bits works with $r$ free bits gated by $b$. The open count becomes $1+2^r\#H$. The public zero assignment then crosses width $r$ exactly when the source is satisfiable. For variable allowances their cost and the sensitivity of the allowance to the enlarged variable count would have to be charged.

If a prefix-free code may give different assignments different lengths, one spare bit can preserve the codewords of **every** old assignment simultaneously. For any finite nonempty $A\subseteq B$, assign members of $A$ a leading zero and a fixed-width rank in $A$, on both supports. On $B$ assign members of $B\setminus A$ a leading one and a fixed-width rank in that difference, when it is nonempty. On each support $S$ the maximum codeword length is at most $1+\lceil\log_2|S|\rceil$. In particular the planted model can have codeword `0` on every formula above, regardless of the other models. This is a combinatorial code allocation; computing its other codewords may take substantial time.

The one-bit bound concerns a compressor required to distinguish all models losslessly at a common width. The SAT decisions on the open and closed files coincide. It supplies no corresponding lower bound on the unrestricted time to decide SAT. [Audit of the ordinary files, single-bit edits and model bijections](../audits/known_dummy_model_width.py)
