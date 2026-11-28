# One adaptive parity has sharp allowance $6q-4$ on the modular SAT files

Let $q=p^e$ with $p\ge5$ prime and $e\ge1$. On the ordinary ternary files with $m$ selector bits, every satisfiable execution of a correct deterministic solver using at most one arbitrary parity query must read at least $\max(0,m-6q+4)$ distinct selectors, even with both low coordinate sums modulo $q$ supplied. A choice of weights attains equality on a satisfiable input at every $m$. At $q=5$, the sharp unread allowances with zero, one and two parity queries are 16, 26 and 36, respectively. These are bounds on the reads of a single accepting execution. Encoded files at fixed $q$ have $\Theta(m\log(m+2))$ bits. [Physical encoding and unlabelled theorem](two-modular-sums-and-unread-sat-pins.md) · [Two parities](two-adaptive-parities-on-modular-sat-files.md)

Equivalently, give every integer pair $a_i$, nonzero modulo $q$, a binary label. At length $6q-3$ there is a subset of even label sum with weight zero in both coordinates modulo $q$ and nonzero in some coordinate modulo $q^2$. The proof below actually forces a coordinate nonzero modulo $pq$. The labels are arbitrary. We have not established priority for this mixed-modulus threshold.

## The carry detector

Take nonnegative representatives $a_i=(u_i,v_i)$ modulo $q^2$. Write $w_i$ for the largest power of $p$ dividing both coordinates, capped at $Q=q/p$. Its actual common valuation is below $e$, by admissibility. Give Boolean variable $x_i$ weighted degree $w_i$ in its unique multilinear polynomial over a field of characteristic $p$. Form
$$
(1+X)^{q-1}(1+Y)^{q-1}\prod_i
 \left(1+x_i\big((1+X)^{u_i}(1+Y)^{v_i}-1\big)\right).
$$
Use as the two detectors its coefficients at exponent pairs $(2q-1,q-1)$ and $(q-1,2q-1)$. Each has weighted degree at most $3q-2$, since a selected factor has total order at least $w_i$ by Frobenius. At a Boolean input with total $(U,V)$, Lucas's theorem identifies the first detector as zero unless both totals vanish modulo $q$. On that fiber it equals $U/q\bmod p$. The second detector similarly extracts $V/q\bmod p$. Indeed the low base-$p$ digits of $2q-1$ are all $p-1$ and its $q$-digit is one. Those of $q-1$ have no $q$-digit.

For $4q-3$ or more entries at least one detector is a nonzero Boolean function. This step uses the stronger intermediate square statement `CarryDigit.all_powers` in Ayre's proof. It gives a subset whose total is zero modulo $q$ and fails to vanish modulo $pq$. For $e>1$ the public modulus-$q^2$ conclusion alone would not imply this. [Coefficient detectors and square induction](https://github.com/LuminaBench/solved-conjectures/blob/7b767c50338aa96ea4de366c9ad25de4127a2669/solves/rank-two-prime-power/paper.tex) · [Formal intermediate result](https://github.com/LuminaBench/solved-conjectures/blob/7b767c50338aa96ea4de366c9ad25de4127a2669/solves/rank-two-prime-power/Proof.lean)

## A lower bound for the degree of a function on one low-sum fiber

Suppose that $z\le2q-2$ unlabelled positions alone contain no subset with low sum zero and nonzero sum modulo $pq$. For some fixed pair of residues modulo $q$, let $g$ be any nonzero Boolean-cube function supported on the fiber with those two low sums. Over any field containing $\mathbb F_{p^2}$, its weighted multilinear degree $D$ satisfies $D\ge\lceil z/2\rceil$.

Take a monomial of degree $D$ $S$ with nonzero coefficient and suppose $z\ge2D+1$. We first show that there is a disjoint set $E$ whose total weight $L$ lies in $[D+1,q-1]$. Among the zero-label variables there are at least $D+1$ positions outside $S$, as each weight is at least one. If $D\le q-Q-1$, add exterior positions until the weight reaches $D+1$. Each increment is at most $Q$. For the remaining case $D\ge q-Q$, the following count provides all the smaller weights needed.

Among the $z$ positions there are at most $4(q/p^j)-4$ with weight divisible by $p^j$, for $1\le j<e$. Otherwise divide those integer vectors by $p^j$ and apply the intermediate square result at $q/p^j$. Multiplying its selected sum back gives zero modulo $q$ and nonzero modulo $pq$, contradicting the hypothesis. At scale $p$ there are consequently at least
$$
D+1-(4Q-4)\ \ge\ (p-5)Q+5\ \ge\ p-1
$$
exterior positions with smaller weights. At scale $p^j$ for $2\le j<e$, the analogous count is at least $(p-1-4/p)Q+5\ge Q\ge p^j-1$. In increasing order the exterior weights therefore have subset sums covering the full integer interval from zero to their total. Before any first weight $p^j$ is used, the previously covered interval already has length at least $p^j-1$, and intervals $[0,h]$ and $[p^j,p^j+h]$ meet or touch. The same argument starts with weight one. When $e=1$ every weight is one. Take $L=D+1$, which is at most $q-1$ by $z\le2q-2$.

Restrict all variables outside $I=S\cup E$ to zero. Choose $\alpha\in\mathbb F_{p^2}\setminus\mathbb F_p$. In the truncated ring $K[T]/(T^q)$, put
$$
M_i=(1+T)^{u_i}(1+\alpha T)^{v_i},\qquad
A(x)=\prod_{i\in I}\big(1+x_i(M_i-1)\big).
$$
The lowest term of $M_i-1$ is $\lambda_i T^{w_i}$, with
$\lambda_i=(u_i/w_i)+(v_i/w_i)\alpha^{w_i}\ne0$ in characteristic $p$. At least one coefficient is a unit modulo $p$ and Frobenius keeps $\alpha^{w_i}$ outside the prime field. The value of $A$ depends only on the two low sums since the $q$th powers of $1+T$ and $1+\alpha T$ are one in this ring. Thus $Ag=Cg$ as Boolean functions for a constant $C\in K[T]/(T^q)$.

For every $U\subseteq S$, put $B=I\setminus U$. The integer $j=w(B)-D=L-w(U)$ lies in $[1,q-1]$. The coefficient of $x_BT^j$ in the multilinear reduction of $Cg$ vanishes as $w(B)>D$. On the product side a monomial $J$ of $g$ can contribute only if $J\subseteq B$, $w(J)=D$, and exactly the factors in $B\setminus J$ supply their lowest terms. All other possibilities cost more than $j$ in $T$. Writing $c_J$ for its coefficient and dividing by $\prod_{i\in B}\lambda_i$ gives
$$
\sum_{J\subseteq I:\ w(J)=D,\ J\cap U=\emptyset}
 c_J\big/\!\prod_{i\in J}\lambda_i=0 .
$$
Multiply by $(-1)^{|U|}$ and sum over $U\subseteq S$. Only $J\supseteq S$ survives. Positive weights and $w(J)=w(S)$ force $J=S$, contradicting $c_S\ne0$.

## Applying the parity constraint

Suppose an array of length $t=6q-3$ has no successful even subset, even with the smaller high modulus $pq$. Let $z$ be its number of zero labels and $s=t-z$ its number of one labels.

If $z\ge2q-2$, each zero label is usable alone. Among the one labels form disjoint pairs with nonzero sum modulo $q$, until at most two positions remain. Indeed three mutually opposite nonzero weights cannot exist in a group of odd order. The resulting number of parity-neutral groups is at least $\lceil(t+z-2)/2\rceil\ge4q-3$. Applying the intermediate square result to their sums contradicts the hypothesis.

Otherwise $z<2q-2$. Take a nonzero carry detector $f$. It vanishes on all inputs with even label sum. In the Walsh basis on the $s$ label-one variables, the coefficients indexed by $B$ and its complement are negatives since multiplication by the full parity character takes $f$ to $-f$. Both coefficients are functions of the $z$ other variables. Changing between raw bits and Walsh characters preserves the weighted degree bound, since 2 is invertible. Every coefficient therefore has weighted degree at most
$$
3q-2-\max(w(B),w(B^c))\ \le\ 3q-2-\lceil s/2\rceil
$$
in the zero-label variables. Fix the one-label variables so the resulting section $g$ is nonzero. It has the same degree upper bound and is supported on one low-sum fiber. The preceding lemma gives $3q-2\ge\lceil s/2\rceil+\lceil z/2\rceil\ge\lceil t/2\rceil=3q-1$, a contradiction.

For sharpness, take $2q-1$ copies of each of $e_1,-e_1$ and $q-1$ copies of each of $e_2,-e_2$. Give **every** position label one. If both sums vanish modulo $q$, the second sum is exactly zero and an even number of positions on its axis was selected. An even total count makes the first signed sum even. It is divisible by $2q$ and its absolute value is below $2q$, so it too vanishes. Thus even the parity of all positions can conceal $6q-4$ selectors. Sublist restriction and inspection of extra positions give sharpness at every $m$.

To obtain the solver statement, fix an accepting execution and record its single chosen parity row, restricted to unread pins. Equipping each unread pin with this label and the signed weight $(1-2x_i)a_i$ makes the successful even subset an opposite-verdict edit. It preserves the full adaptive transcript and both low sums. In the standard spaced physical layout, each raw word contains at most one selector. The resulting read bound is of order $N/\log N$ at fixed $q$.

The complete proof is a manuscript argument. Lean checks the disjointness-coefficient inversion used to isolate the maximal monomial in the low-fiber lemma. A separate exact-arithmetic audit tested 348 low-fiber restrictions by matrix rank, checked both carry tables on 20 examples, and ran subset-sum reachability on the sharp lists and their one-term extensions at $q=5,7,25$. [Lean coefficient inversion](../upstream-checks/lumina-rank-two/WeightedFiberIsolation.lean) · [Independent finite tests](../audits/one_parity_weighted_fiber.py)
