# How many variables survive conditioning on proper triples?

Group $m=3q$ occurrence positions into $q$ designated triples. Let $V$ be the cycle count of a uniform permutation of the positions, and $E$ the event that all three members of every triple lie in different cycles. In the signed-matching construction the cycles are source variables. Thus $E$ enforces three distinct source variables per clause.

Using natural logarithms, put $s_m=\sqrt{m\ln m}$ and $r_m=\sqrt{m/\ln m}$. Then

$$
\ln\Pr(E)=-(\sqrt2+o(1))s_m,\qquad
V/r_m\ \longrightarrow\ \sqrt2\quad\text{in probability given }E.
$$

For every fixed $\eta>0$, the conditional probability of $|V/r_m-\sqrt2|>\eta$ is at most $\exp(-c_\eta s_m)$ for large $m$. The conditioning preserves far more shared variables than the unconditioned permutation's mean $H_m=\sum_{i=1}^m1/i$. [Signed-matching experiment and the unconditioned solver](random-signs-on-the-two-matching-sat-files.md)

## Upper bound at a prescribed cycle count

Fix a profile of $k\ge3$ cycle lengths. The labels occupy uniform distinct seats in these cycles. After revealing some complete triples there are $n$ seats left, with cycle capacities $b_1,\ldots,b_k$ of total $n$. The next triple lands in three distinct cycles with probability $6e_3(b)/[n(n-1)(n-2)]$, where $e_3$ is the sum of all products of three distinct capacities. Averaging a pair of capacities preserves their sum and increases their product, so $e_3$ is maximized at equal capacities. The probability is at most
$$
(1-1/k)(1-2/k)\,n^2/[(n-1)(n-2)].
$$
The product of the last factors over $n=m,m-3,\ldots,3$ is $\exp(O(\ln m))$. Multiplying the conditional bounds yields $\Pr(E\mid\text{profile})\le\exp(-m/k+O(\ln m))$. With fewer than three cycles the event is impossible.

Insertion of a new element as a singleton or after an existing element gives $\mathbb E[z^V]=\prod_{j=1}^m(1+(z-1)/j)$. For $k\ge H_m$, use $z=k/H_m$ and Markov's inequality. Uniformly in this range,
$$
\Pr(E,V=k)\le\exp\big(-m/k-k\ln(k/(eH_m))+O(\ln m)\big).
$$
For smaller $k$ the term $-m/k$ alone suffices.

## Lower bound by coloring the slots

Take $d\sim\sqrt2\,r_m$ integer colors. Call a coloring good when every triple has three distinct colors. For each good coloring with class sizes $l_i$, make one permutation cycle from each nonempty class. This gives $\prod_{l_i>0}(l_i-1)!$ permutations satisfying $E$. Each resulting permutation is counted at most $d!$ times, by distinct assignments of colors to its cycles. Empty color classes carry no cycles.

To estimate this weighted sum, draw $p=(p_1,\ldots,p_d)$ uniformly on the simplex and color occurrences independently with these probabilities. Repeated beta integration shows that one **specified ordered coloring** has probability $(d-1)!\prod_i l_i!/(m+d-1)!$. The ratio between its cycle-ordering multiplicity and $\prod_i l_i!$ is $1/\prod_i\max(1,l_i)\ge[d/(m+d)]^d$ by AM–GM. Consequently
$$
\Pr(E)\ge
\frac{(m+d-1)!}{m!\,d!\,(d-1)!}
\left(\frac d{m+d}\right)^d
\Pr(\text{simplex coloring is good}).
$$
The logarithm of the prefactor is at least $-d\ln d-\ln m-d^2/m$, using $(m+d-1)!/m!\ge m^{d-1}$ and $d!\le d^d$.

Let $u$ be the uniform weight vector and $\epsilon=1/\ln m$. Restrict to $p=(1-\epsilon)u+\epsilon t$ with $\sum_i t_i^2\le4/d$. Uniform simplex weights $t$ have $\mathbb E\sum_i t_i^2=2/(d+1)$, so this region has relative volume at least $\epsilon^{d-1}/2$. There $\sum p_i^2\le(1+3\epsilon^2)/d$. A triple is good with probability $1-3\sum p_i^2+2\sum p_i^3$. Conditional on $p$, the triples are independent. It follows that
$$
\ln\Pr(E)\ge-d\ln d-m/d-o(s_m)=-(\sqrt2+o(1))s_m.
$$
Here $d\ln(1/\epsilon)$, $m\epsilon^2/d$, $m/d^2$, and the prefactor's additive errors are all $o(s_m)$.

## Matching the rate and locating the cycles

For $k=a r_m$ with $a$ in a compact positive interval the joint upper bound has exponent $-[1/a+a/2+o(1)]s_m$, uniformly. The rate $1/a+a/2$ has its unique minimum $\sqrt2$ at $a=\sqrt2$. For $k\le r_m/4$, the profile bound by itself gives exponent at most $-4s_m+O(\ln m)$. For $k\ge8r_m$ the cycle-count term gives exponent at most $-(4-o(1))s_m$, since $k\ln(k/(eH_m))$ is increasing there. Summing over at most $m$ values changes the logarithm by at most $\ln m$. Comparison with the lower bound gives both assertions, including the exponential conditional tail.

For any fixed $c>1$ the same bounds give $\ln\mathbb E[c^V\mid E]=(\sqrt2\ln c+o(1))r_m$. On compact ranges $k/r_m$, the multiplier $c^k$ has logarithm $o(s_m)$, so it cannot overcome the gap in the rate outside a fixed neighborhood of $\sqrt2$. For $k\ge8r_m$ replace $eH_m$ by $ceH_m$ in the tail bound, with the same leading estimate. Inside that neighborhood the moment is bounded using the endpoints and conditional concentration. Thus the exhaustive assignment count grows subexponentially in the occurrence count even on average after conditioning. This is a property of the enumeration algorithm's workload. A faster SAT algorithm can avoid enumeration.

A finite audit inserts one labelled triple at a time, allowing each member to enter a distinct pre-existing cycle or start a singleton. It compares the complete cycle-count histogram against independent exhaustion of all permutations for $m=3,6,9$. The respective counts satisfying $E$ are $1,34,5896$. The displayed asymptotics have manuscript proofs. Priority for this particular conditioned ensemble is unverified. [Exact enumeration](../audits/proper_permutation_cycle_counts.py)
