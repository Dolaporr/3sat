# Batching the search for a missing decoder output

A decoder on $s$ seed bits has a range $R$ of size at most $B=2^s$ in an
output universe $U$ with $|U|>B$. Consider a deterministic searcher that
learns about $R$ through questions of the form “does $S$ contain a missing
output?” The subset $S\subseteq U$ is arbitrary. The searcher must return
one particular missing output. SAT-based prefix extension is an instance
of this query.

With prescribed parallel query budgets $q_1,\ldots,q_r$ in successive
rounds, a searcher succeeds for every such range exactly when

$$
                         \prod_{i=1}^r(q_i+1)\ge B+1 .
$$

This is an application of deterministic parallel group testing. Karp, Upfal
and Wigderson's Theorem 1 gives the fixed-width round bound for finding an
element of an arbitrary nonempty hidden set. Their positive sets correspond
to queries known to contain a hole. The argument below tracks the maximum
number of **nonholes**, which makes the bound independent of output stretch.
Gerbner and Vizer also treat variable batch sizes in the related model that
permits an empty hidden set. We make no priority claim for the group-testing
bound. [Karp, Upfal and Wigderson, §2.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KUW88/KUW88.pdf) ·
[Gerbner and Vizer, Theorem 1](https://arxiv.org/abs/1611.10133)

For the upper bound, take $B+1$ fixed candidates. Partition them into
$q_1+1$ nearly equal groups, ask about all but one, and retain a group
known to contain a hole. Repeat within that group. Equivalently, index the
candidates by leaves of a tree with successive branching factors $q_i+1$.
The final retained group is a singleton.

For the lower bound write $t_i=\prod_{j>i}(q_j+1)$ and assume that the
full product is at most $B$. Start with an empty set $R$. In round $i$,
while an unanswered query has at most $t_i$ elements outside $R$, add
all of them to $R$ and answer no. Answer yes to all remaining questions.
The round inserts at most $q_i t_i$ elements. After the last round insert
the searcher's proposed output. For each yes in round $i$, later rounds
and the final insertion can use at most

$$
                       1+\sum_{j>i}q_jt_j=t_i
$$

further elements. At least one hole therefore survives in that query.
Every no also stays valid. The completed range is nonempty, contains
the proposed output, and has size at most
$1+\sum_i q_i t_i=\prod_i(q_i+1)\le B$. An $s$-bit decoder realizes
this exact range by repeating outputs as needed.

One batch needs $2^s$ queries. Binary search needs
$\lceil\log_2(B+1)\rceil=s+1$ adaptive queries. For uniform batch width
$q$, exactly $\lceil\log_{q+1}(B+1)\rceil$ rounds suffice for $q\ge1$.
With $r$ prescribed rounds the sum of the per-round budgets is at least
$r((B+1)^{1/r}-1)$ by AM–GM. In particular, at seed length
$s=\lfloor n^{\epsilon^2}\rfloor$ a fixed number of rounds, each with
polynomially many tests, cannot recover a missing word in this model,
even if the decoder output is enormously longer than its seed.
[Existing SAT prefix search](near-linear-sat-and-uniform-low-space-range-avoidance.md) ·
[Small minimax audit](../audits/batched_missing_output.py)

## Stronger questions can recover all the bits in parallel

Give the $B+1$ candidates distinct indices $0,\ldots,B$ and write $c_j$
for candidate $j$. Let $j_*$ be the first missing index. Its bit $b$ is
one exactly when some index $j\le B$ has bit $b$ set and satisfies both

$$
  (\forall u\ D(u)\ne c_j)
  \quad\text{and}\quad
  (\forall k<j\ \exists u\ D(u)=c_k).
$$

All $s+1$ decisions can be made in one batch. Choosing $c_j$ as the
zero-padded binary representation of $j$ keeps the candidate description
short. If the decoder computes output bits individually, equality uses
a universal output-position check and inequality uses an existential
mismatch. These are a constant number of quantifier blocks. Under linear
SAT a bounded deterministic verifier can be compiled as in the existing
quantifier-elimination argument. This gives an upper bound for each
decision; it supplies no time saving on the underlying decoder evaluation.
For unrestricted Boolean questions with one-bit replies the batch length
$s+1$ is optimal under the same black-box interface. A shorter transcript
permits at most $2^s$ different final answers, all of which fit in one
decoder range. [Quantifier elimination under the linear SAT hypothesis](near-linear-avoidance-with-linear-evaluator-space.md)

The lower bound assumes that the query replies carry all information about
the decoder. A RAM given its description or its execution can inspect
instructions, read intermediate values, or share work between different
decisions. A lower bound on these operations would be needed to turn this
batching obstruction into a SAT running-time exclusion.
