# Saving a cached syndrome bit costs probes independently of the data length

Let $A$ be a binary matrix of rank $r$ with $n$ columns and row-code distance $\Delta$. A preprocessor sees $x$, stores $s$ arbitrary bits, and then a deterministic verifier receives $y$. Using the stored bits and adaptive reads of the original bits, it decides $[Ax=y]$ on every honestly preprocessed input. Write $\gamma_t$ for the fraction of uniform $x$ on which the affirmative query $y=Ax$ uses at most $t$ distinct raw bits. There is an absolute constant $C$ such that for $t\ge1$ and $0<\eta<1$,
$$
 \Delta-1\ge C\bigl(t^3+t\log_2(1/\eta)\bigr)
 \quad\Longrightarrow\quad
 \gamma_t\le (1+\eta)2^{s-r}.
$$
Thus an all-input $t$-probe scheme needs $s\ge r$ under this hypothesis, and storing $Ax$ attains that cache size. With $s=r-1$, some affirmative query requires $\Omega(\Delta^{1/3})$ probes, independently of the ambient dimension. The earlier bound costing $O(t^2\log(2en/t)+t\log(1/\eta))$ independence remains stronger in other parameter ranges. The standard pinned XOR circuit supplies the ordinary SAT verdict used here. A private RAM work array containing the full syndrome satisfies the cache requirement. [Earlier bound, model and SAT encoding](one-missing-syndrome-bit-after-arbitrary-preprocessing.md)

## Exclusive transcripts

Write $k=\Delta-1$. On every syndrome fiber the uniform distribution $\mu_y$ is unbiased and $k$-wise independent. Fix one cache value. For every challenge mark each honestly attained cheap accepting path. Its term specifies the values at the at most $t$ distinct addresses it read. Every point satisfying the term follows the same path with this supplied cache value and challenge, including a point with different honest advice. For one challenge, different terminal paths are disjoint by determinism at the first divergent read. For different challenges, an honestly counted point satisfying both terms would accept a false equality. In particular a term cannot be marked twice after duplicate occurrences of a path are removed. Every counted point satisfies exactly one marked term in the whole collection. Each term has an honest witness satisfying no other term, so the family is an antichain under inclusion of signed literal sets. Let $y(T)$ be the challenge that marked $T$.

It suffices to bound the sum, over terms $T$, of the $\mu_{y(T)}$-probability that $T$ is the unique satisfied term. Each uniform fiber has mass $2^{-r}$ in the entire cube. Deleting other terms from the test for uniqueness can only increase the probability being used as an upper bound.

## Removing large families of terms

For a pool of $m$ distinct terms, pad the signed literal sets to size $t$ with fresh, term-specific dummy symbols. By the Erdős–Rado sunflower lemma there is a family with a common pairwise intersection and size at least $(m/(2t!))^{1/t}$, using $q=\lfloor(m/(2t!))^{1/t}\rfloor+1$ in the usual $t!(q-1)^t$ bound. In a sunflower of size at least two, its common core has no dummy. Outside the core, opposite signs of the same coordinate could occur in different petals. Each petal conflicts this way with at most $t$ others because each signed symbol occurs in at most one petal. Greedy extraction gives at least $L\ge m^{1/t}/B$ petals with pairwise disjoint raw coordinates, where $B=2t(t+1)$. Dropping dummy symbols preserves the common core. A petal from a subflower of size at least two contains at least one raw literal by the antichain property. The following estimate is trivial when the resulting $L$ is small. [Erdős and Rado, Theorem III](https://users.renyi.hu/~p_erdos/1960-04.pdf)

Set $h=2t$ and assume $k\ge t+2ht$. Under any $\mu_y$, condition on satisfying the core. The remaining distribution has uniform $(k-|\mathrm{core}|)$-coordinate marginals. The disjoint petals therefore have $2h$-wise independent hit indicators, with probabilities $p_i\ge2^{-t}$. For one term to be unique, the other $L-1$ petals must all miss. If $L-1\ge h$, this event has probability at most
$$
 \frac{2^{th}}{\binom{L-1}{h}}\le
 \left(\frac{2^{t+1}h}{L}\right)^h.
$$
Indeed let $Z_i$ be a hit indicator and use the functions $\prod_{i\in I}(Z_i-p_i)/\sqrt{p_i(1-p_i)}$ for $|I|=h$. They are orthonormal under this limited independence. At the all-zero atom the sum of their squared values is at least $\binom{L-1}{h}2^{-th}$. Bessel's inequality for the normalized indicator of that atom proves the first inequality, also immediate if its mass is zero. The second uses $\binom{L-1}{h}\ge((L-1)/h)^h$. This is the orthogonal-polynomial atom argument associated with Rao's orthogonal-array bound, here applied to unequal Bernoulli probabilities. The same upper bound by $(2^{t+1}h/L)^h$ is trivial for $L-1<h$. Multiplying by the probability of the core can only improve the estimate. [Rao (1947)](https://doi.org/10.2307/2983576)

Consequently each extracted term costs at most $K/m^2$, where $K=(2^{t+1}hB)^h$. Put $M=\lceil2K/\eta\rceil$. While $m>M$, discard $\ell=\min(L,m-M)$ of the extracted terms, using the whole subflower to bound each discarded term. Charge the $\ell$ contributions to the separate integers $m-\ell+1,\ldots,m$. For each such $j$, $K/m^2\le K/j^2$. The disjoint intervals give total cost at most $K\sum_{j>M}j^{-2}\le K/M\le\eta/2$ regardless of the initial number of terms.

## The remaining probabilities

There are at most $M$ remaining terms. Their exclusive events are disjoint under the uniform measure. The exclusive event of $T$ has indicator equal to the union of all remaining terms minus the union of the remaining terms other than $T$. Each union is a width-$t$ DNF with at most $M$ terms. Razborov's energy bound and the switching-lemma Fourier tail give absolute $a,b>0$ such that each union has bias at most $aM^3 2^{-bk/t}$ under each $\mu_y$ for $k\ge6t$. Thus the sum of the exclusive probabilities on their respective fibers exceeds the uniform sum by at most $2aM^4 2^{-bk/t}$. Since $\log_2 M=O(t^2+\log_2(1/\eta))$, the hypothesis of the theorem makes this contribution at most $\eta/2$ and also guarantees $k\ge t+2ht$. Adding the discarded terms gives at most $1+\eta$ for this cache. Sum over at most $2^s$ caches and multiply by $2^{-r}$ to conclude. [Razborov, Lemma 6 and Theorem 7](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf) · [Lecomte and Tan, Fact 6](https://arxiv.org/pdf/2109.04525)

An elementary variant keeps the same $M$ and assumes $k\ge\max(t+2ht,tM)$ instead. All remaining terms jointly involve at most $tM$ bits, so their exclusive probabilities agree exactly with uniform on each fiber. This gives a dimension-independent sufficient distance of $2^{O(t^2)}/\eta$ using the sunflower and atom bounds alone.

Sunflower-based approximation of ordinary DNFs has prior literature. The argument here sums probabilities of exclusive transcripts taken from different honest syndrome fibers by charging the discarded petals to successive pool sizes. Priority for this consequence has not been established. [Gopalan, Meka and Reingold](https://arxiv.org/abs/1205.3534)
