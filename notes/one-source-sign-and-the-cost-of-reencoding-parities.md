# One source sign can force many parity discrepancies after compilation

Consider the random proper wiring on $m=3q$ slots, and put $k=\sqrt{m/\ln m}$. Fix the verified embedding of $t=\lfloor k^\delta\rfloor$ ordered source rows from the universal-sign compiler, with $\delta>0$ in its supported range. With probability tending to one, two proper source formulas on exactly the same scopes, each with a unique model and differing in a single literal sign, have compiled signings $F_+,F_-$ with
$$
 d(F_+)\le4t,\qquad d(F_-)=\Theta(tq/k).
$$
Here $d(F)$ minimizes the number of rows with even literal parity over **all satisfying assignments** of $F$. Choosing fresh values for the auxiliary variables at each source makes no difference to the lower bound. The same embedding, routes and unused-row signs are used on the two inputs. This sharpens the upper estimate on this compiler; unrestricted compilers can change additional signs or their readout. [Sign compiler](universal-factor-graphs-on-proper-random-matchings.md) · [Previous defect upper bound](the-parity-defect-exponent-on-proper-sat-wirings.md)

## Simultaneous parity expansion on the terminal pool

Use the finite Dirichlet representation from the compiler proof. Conditional on its weights $p$ and on proper triples, the ordered rows are independent. With conditional probability tending to one the weights in $[1/(100k),120/k]$ carry at least $0.8$ total mass. The empirical extraction accepts terminal names only in the larger interval $[1/(800k),960/k]$, with probability tending to one. Let $W$ be **all** colors in this larger interval. Its total mass $u$ is at least $0.8$, its size is at most $800k$, and each color in it has weight at most $960/k$. Condition first on any such weight vector, before selecting the terminals from the sample.

For each nonempty $B\subseteq W$, put $s=p(B)$. Count only rows entirely in $W$ and meeting $B$ an odd number of times. The probability per row is at least $c s$ for an absolute $c>0$, uniformly in $B$ for all sufficiently large $m$. Indeed, if $s\le u/2$, the mass of ordered triples with one member in $B$ and two distinct members of $W\setminus B$ equals
$$
 3s\left((u-s)^2-\sum_{i\in W\setminus B}p_i^2\right).
$$
The sum of squares is at most $960/k$ and $u-s\ge0.4$. If $s>u/2$, the mass of triples with three distinct members of $B$ is at least $s^3-3s\sum_{i\in B}p_i^2\ge s(s^2-2880/k)$. This covers cuts that contain almost every color. Conditioning each row on properness divides these masses by a number at most one.

A binomial lower tail for each $B$, followed by a union bound over at most $2^{800k}$ subsets, proves that simultaneously all nonempty sets have at least $cqs/2\ge c q |B|/(1600k)$ counted rows, except with probability at most $2^{800k}\exp[-c' q/k]$. This tends to zero since $q/k=k\ln(m)/3$. On this event let $A$ be the binary row-by-variable incidence matrix of the full formula. For *every* pair of assignments $a,b$, if they differ on $h$ selected terminal coordinates, then
$$
  |A(a+b)|\ge c_0 h q/k.
$$
The sum is over $\mathbb F_2$ and bars count nonzero entries. Apply the simultaneous assertion to $B=W\cap\operatorname{supp}(a+b)$. Changes outside $W$ cannot affect the counted rows. This gives a statement about the observed formula and its empirically selected terminals, even though $W$ was used only in the analysis. The compiler's pointwise multiplicative comparison of partition laws transfers its probability to the conditioned permutation model. Sampling the auxiliary cycle orders does not affect $A$.

## A chain with two unique positive answers

For $t\ge10$ take $s=t-8$ variables $x_1,\ldots,x_s$ and guards $g,h,j$. Use the seven proper clauses on $(g,h,j)$ forbidding the seven assignments other than $111$. Include the $s$ cyclic rows
$$
 (\neg x_i\lor x_{i+1}\lor\neg g),\qquad x_{s+1}=x_1.
$$
Add $(x_1\lor\neg g\lor\neg h)$ in one input and $(\neg x_1\lor\neg g\lor\neg h)$ in the other. Both inputs contain exactly $t$ rows. The guards are one and the implications around the cycle force equality. The positive-pin model sets all source variables to one. The negative-pin model sets every $x_i$ to zero. Exactly $2s+1$ terminal occurrences carry the changed source variable values.

Let $r(F)$ be the parity right-hand side on every row, so $Aa+r(F)$ indicates the even-literal-parity rows under assignment $a$. For two signings on the fixed matrix and arbitrary target assignments,
$$
 |A(a+b)|\le |Aa+r(F_0)|+|r(F_0)+r(F_1)|+|Ab+r(F_1)|.
$$
Choose minimizing satisfying assignments separately. They must project to the two displayed unique models. In this compiler the only changed literal sign is on its designated source row: equality routes depend on the source names, and unused rows receive the same signs. Therefore the middle term is one. The expansion gives
$$
 d(F_+)+d(F_-)+1\ge c_0(2s+1)q/k.
$$
On the positive-pin source choose every target variable true. Every unused row has three positive signs. Each implication cycle has negative hub literal, positive endpoints, and internal path clauses of the form $\neg u_i\lor u_{i+1}$. Exactly the first row of the cycle has two true literals; all others have one. There are at most $3t$ cycles and $t$ direct source rows, so $d(F_+)\le4t$. In particular this signing lies inside the previously proved packed-scan recovery promise for $t=o(k)$. On the negative-pin input the preceding inequality implies $d(F_-)\ge c_0(2s+1)q/k-4t-1$. For the reverse estimate, the compiler extends its source model by setting all nonterminals true and gives every all-nonterminal row three positive signs. Every even row then meets a terminal. The empirical-terminal degree estimate bounds all terminal degrees by $O(q/k)$ simultaneously with probability tending to one. This proves the asserted order for the negative-pin signing.

The inequality also applies to a compiler using the same terminal readout that is allowed to re-sign other rows. If it keeps both defects $o(tq/k)$, the odd-parity right-hand sides must disagree on $\Omega(tq/k)$ distinct rows. An updater explicitly maintaining that bit vector in a fixed packed layout must write $\Omega(tq/(kw))$ words of width $w$ on this edit. Exchanging the pointer to a preexisting vector or using a lazy representation changes the maintenance task. Both source inputs are satisfiable, and their decision bit stays constant. Thus this forced change in explicit data does not impose that work on a fresh decision run.

## Approximating the defect when a satisfying assignment is already printed

Even on signings whose all-ones assignment satisfies the formula, approximating $d(F)$ within a fixed polynomial factor in $m$ would put SAT in RP. Here the factor means $m^\gamma$ for some sufficiently small absolute $\gamma>0$. The implication applies to an algorithm which on each all-ones-satisfiable signing has the multiplicative guarantee and whose expected time over a proper wiring, maximized over these signings before taking that expectation, is polynomial. A randomized version can instead have success probability at least $2/3$ on every such input and the corresponding polynomial expected clock. Only the *optimization* problem has this implication.

Let $H$ be any proper 3-CNF with $n$ source clauses. Use the same compiler with $t$ polynomial in the encoded source size, taking $n\le\sqrt{t}$. Introduce a selector $z$, three guards forced true, and a cycle of $t-2n-7$ equality-linked variables that includes $z$ and the remaining private selector copies. Use one guarded implication per edge of this cycle, as above. This leaves $2n$ rows for the source. For each source clause $a\lor b\lor c$ use a fresh $y$ and the two proper clauses
$$
 (\neg z\lor a\lor y)\quad\text{and}\quad (\neg y\lor b\lor c).
$$
With $z=1$ they project to that source clause. With $z=0$ they are satisfied by setting $y=0$, irrespective of $H$. Thus we know a source model without solving $H$: set every selector copy and every source and splitting variable to zero, and set the guards to one. It extends with every nonterminal true. Complement the target sign of **every occurrence** of each variable set to zero by this known extension. Assignments are relabeled bijectively and every literal truth value, including parity, is preserved. The resulting ordinary signed instance publicly admits the all-ones assignment. All distance estimates below use the coordinates before this relabeling.

The reference vector $v=\mathbf1$ has at most $4t$ parity discrepancies even if it fails some source clauses. This uses the route and unused-row counts from the positive-pin case and allows every direct source row to contribute. If $H$ is satisfiable choose $z=1$ and extend any source model. The only target bits that may disagree with $v$ are terminals of the $2n$ rows encoding $H$, at most $6n$ of them. Their degrees total $O(nq/k)$, so $d(F)\le4t+O(nq/k)$. If $z=0$ in a target model, at least $2(t-2n-7)$ selector terminals differ from $v$ regardless of any auxiliary choices. Thus such a model always incurs $\Omega(tq/k)-4t$ even rows. For unsatisfiable $H$ this lower bound applies to **every** target model.

Use the verified polynomial-time sampler and extractor of the universal compiler on fresh randomness. The simultaneous expansion and terminal-degree estimates hold with probability tending to one also on accepted samples. On these wirings the ratio between the NO lower bound and the YES upper bound is $\Omega(\sqrt t)$ since $n\le\sqrt t$ and $t=o(q/k)$. For example a two-sided factor $t^{1/8}$ estimate separates the cases at $t^{3/4}q/k$ for all large sizes. These exponents leave room for fixed constants and integer cutoffs. For any fixed supported $\delta>0$ choose rational $0<\gamma<\delta/16$ so $m^\gamma\le t^{1/8}$ eventually. All output sizes and cutoffs can be polynomial in the input length as in the compiler. Truncating the total sampler/estimator clock at a sufficiently large polynomial, using its expected time and Markov's inequality, gives bounded error. Verified extraction succeeds with probability at least $1/2$ and can be retried; its induced wiring distribution multiplies the expected worst-sign clock by at most a constant. Amplification and the ordinary search self-reduction for SAT convert this BPP decision procedure to RP by checking the resulting witness on $H$. In particular an atypical graph cannot cause false acceptance by the final machine.

The all-ones witness refers to the signed scope list. A matching-bank presentation can first decode it and extend the known model through its auxiliary variables. Checking the public witness costs one scan of the decoded rows. The reduction separates this simple decision from optimizing parity among its satisfying assignments under the stated implication. Hardness for optimizing Max-3-Lin on universal factor graphs has a different objective and distribution; no priority claim is made for the present variant. [Universal-factor-graph inapproximability](https://doi.org/10.1137/1.9781611976465.27)

The finite audit tests the single-sign source, every satisfying completion on small dense three-uniform extensions, the complete-three-uniform odd-cut count, the implication-route charges, and nine switched optimization examples including an unsatisfiable core. Lean proves the rowwise identity and charge inequality for lists of arbitrary length. The random-wiring estimate and its use with the compiler are manuscript proofs. [Audit](../audits/one_sign_parity_reencoding.py) · [Lean](../lean/ParityReencodingCharge.lean)
