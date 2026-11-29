# How much trusted advice authenticates a sparse opaque instruction?

At word width $w$, suppose a public ordinary procedure gives a table $C$ that disagrees with a hidden instruction $O$ on at most $k$ of $D$ operand keys. The discrepancy set is $E$. An instruction query reads the full word at one key. The verifier receives a proposed patch and must decide whether it recovers the **entire** instruction. A trusted advice string, shared across all proposed patches, may depend arbitrarily on $E$ and its values. An independent untrusted prover may interact with the verifier. The prior recursive two-word opcode construction supplies a uniform $C_w$ with $k=1$ over the entire width domain. [Construction and earlier deterministic advice bound](binary-opcode-speedups.md)

Exactly one trusted bit per width suffices in that construction. It says whether $E$ is empty. When it is nonempty, the prover names the one key, and the verifier checks the disagreement directly. It can use the verified new value and the public procedure at every other key for arbitrarily many subsequent queries. This authenticates a complete implementation, including for arbitrarily chosen row inputs, with one oracle probe. Public generation and evaluation of $C_w$ still have their stated polynomial cost in $w$. Without trusted advice the construction defeats statistical agreement verification with sublinear-in-domain work. Thus one bit is the exact threshold for that example with an untrusted proof. An instruction evaluator operating without a prover has different information costs.

For general $k$, $\lceil\log_2(k+1)\rceil$ trusted count bits suffice for perfect authentication with at most $k$ true instruction queries. Check the proposed list has exactly the advised number of distinct keys, and that each value differs from $C$ and matches the instruction at that key. A direct-address bank can reject duplicated keys in $O(k)$ word steps with initially zero workspace. This works with full word-valued instructions. The lower bounds below already hold if only one designated bit per return word can change.

## Fewer advice symbols

Suppose at most $M\le k$ different advice strings are available. The verifier has completeness minus soundness gap $\gamma>0$ and worst-case $q$ probes. It may use arbitrary locally computed functions, private coins and adaptive interaction. For a true claim $S=E$, fix an honest strategy attaining its completeness guarantee. Let $p_E(a)$ be the probability this strategy leads to a probe of key $a$ in its entire interaction; $\sum_a p_E(a)\le q$. If $E\subsetneq E'$ has the same advice, recycling the honest strategy for the public claim $S=E$ on $E'$ shows
$$
                 \sum_{a\in E'\setminus E}p_E(a)\ge\gamma.
$$
The two interactions are identical until one changed key is queried. This inequality permits advice chosen separately for every possible table.

Choose $M$ random distinct keys, successively forming $E_0\subsetneq\cdots\subsetneq E_M$ from the empty set. At least one of the $\binom{M+1}{2}$ pairs of prefixes shares advice. Conditional on $E_i$, the $j-i$ future keys up through $E_j$ are uniform outside it. Sum the coupling inequality over colliding pairs and then upper-bound by summing over all pairs. This gives
$$
 \gamma\le q\sum_{i<j}\frac{j-i}{D-i}
       \le {q M(M+1)(M+2)\over 6(D-M+1)}.
$$
If $k=\operatorname{poly}(w)$ and $D=2^{\Theta(w)}$, any $M\le k$ requires $2^{\Omega(w)}$ probes. Together with the exact count scheme, this establishes the precise advice-width threshold for **all** such sparse tables. The threshold applies to the worst table in a class at a given width. The previous fixed recursive construction supplies the separate result for $k=1$.

When $k\ge2M$ and $D>2M$, take $2M$ random distinct keys instead, with full reservoir $U$. Call a prefix $E_i$ good when $\sum_{a\in U\setminus E_i}p_{E_i}(a)<\gamma$. No later prefix can share advice with a good prefix, so there are at most $M$ good prefixes on any chain. Conditional on each $E_i$, the remaining reservoir has expected mass at most $2Mq/(D-2M)$. By Markov and linearity of expectation, the expected number of good prefixes is at least $(2M+1)(1-2Mq/(\gamma(D-2M)))$. In particular
$$
                      q\ge\frac{\gamma(D-2M)}{4M}.
$$
In the opposite direction advise $|E|\bmod M$. Check every claimed key and reject any incorrect value, duplicate or count residue. If $S$ is a strict subset of $E$ after these checks, at least $M$ discrepancies remain outside the list. Independent uniform key sampling detects such an omission with constant probability in $O(D/M)$ probes. This gives $O(k+D/M)$ probes; for $k=O(D/M)$ and $2M\le k\ll D$ the order is sharp. For $M=k$ the general chain bound still forces exponentially many probes when $k=\operatorname{poly}(w)$.

For perfect verification using deterministic verifier coins the simpler lower bound $q\ge(D-M+1)/M$ holds throughout $M\le k$. Grow a chain by choosing each next key outside every key seen in the accepting transcripts of **all** previous prefixes, and outside the current set. One accepting transcript per prefix suffices. If $Mq+M-1<D$, all $M$ additions are possible. Two prefixes share advice while their accepting transcript on the smaller table misses every subsequent edit, violating soundness.

## Native cost

These bounds already price full-word probes. The hard binary table is embedded by placing one possible discrepancy per operand key, in one known bit of its returned word. Packing $w$ output bits into that word leaves the number of independent operand keys unchanged. A different opcode that reads $s$ independent keys in one instruction can be charged $s$ element probes. A locally uniform ordinary evaluator for $O_w$ can instead compute the relevant answers from the input bits. The result identifies what advice can remove the sparse black-box obstruction inside a diagonal verifier; the standard uniform SAT computation receives no trusted table advice. [Public explicit-circuit variant](explicit-circuit-row-verification.md) · [Bounded-space uniform evaluator criterion](two-word-interactive-barrier.md)

[Exhaustive small table partitions and sampling check](../audits/sparse_opcode_advice.py). The chain lower bounds are written proofs.
