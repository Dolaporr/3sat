# A hidden satisfying assignment on the proper matching files

Consider the two matching banks with \(m=3q\) occurrence slots. Draw the product permutation uniformly conditional on the three slots in every clause belonging to distinct cycles. Choose a hidden truth assignment on its cycles, even as an arbitrary function of this wiring. Independently for each clause, choose its signs uniformly from the seven triples satisfied by that assignment. Finally encode the signs by the two banks. One deterministic SAT solver, correct also on unplanted files, uses **expected \(O(m)\) word steps** on these planted inputs. In fact, if \(T\) is its elapsed time on these inputs, for every fixed real \(a\ge 1\),
\[
\mathbb E[(T/m)^a]=O_a(1).
\]
Here the canonical fixed-width byte files have \(N=\Theta(m\log(m+2))\) bits and logarithmic word width. All inputs in this experiment are satisfiable. The algorithm discovers a witness and checks it. Planting changes the law of occurrence signs. Uniformly sampling satisfiable signings, or adversarially signing a core before masking it, gives a different experiment. [File format and gauge freedom](hiding-a-growing-sat-core-in-two-signed-matchings.md) · [Canonical packed parser](random-signs-on-the-two-matching-sat-files.md)

## Guessing in order of occurrence cost

Decode the matching product, tracing each cycle to recover its literal polarities up to a common flip. Reject an inconsistent cycle. For each variable \(i\) let \(d_i\) be its number of occurrences. Form a baseline assignment by taking the more frequent polarity, with a fixed tie rule. For a set \(S\) of variables, let \(d(S)=\sum_{i\in S}d_i\). In successive integer budgets \(h=0,\ldots,m\), try flipping every subset of cost at most \(h\), checking each resulting assignment. Return SAT on the first witness and UNSAT upon exhaustion. Other file formats use a complete fallback. Each budget uses depth-first traversal of prefixes in a fixed variable order, pruning over-budget prefixes. Every remaining prefix has a feasible extension by retaining the remaining baseline bits. At budget \(h\), the traversal and all verification take \(O(m)\) times the number of feasible leaves. The stack and data use \(O(m)\) words even when many guesses are needed. No guessing oracle or exponential address is required.

Let \(B\) be the set on which the baseline misses the hidden assignment, expressed in the recovered variable coordinates. For any fixed variable subset \(U\), conditional on the wiring and the hidden assignment,
\[
\Pr(U\subseteq B)\ \le\ \exp(-c\,d(U)),\qquad c=1/294.
\]
Indeed every missed variable has at most half its occurrences true under the hidden assignment, including any loss on a tie. Row \(j\) contributes between zero and \(r_j\) true occurrences of \(U\), where \(r_j\le3\) counts its slots in \(U\). Its expected contribution is \(4r_j/7\). These counts are independent across rows in the originally sampled polarities. Changing variable gauges in the bank decoder preserves the actual number true. The joint error implies a downward deviation of at least \(d(U)/14\). Hoeffding's inequality and \(\sum_j r_j^2\le 3d(U)\) give the claim, with \(U=\varnothing\) immediate. This avoids an independence assumption about the majority errors. [Hoeffding, 1963](https://doi.org/10.1080/01621459.1963.10500830)

Let \(K\) count the leaves of all searches through budget \(d(B)\), including repeats. For \(0<\lambda<c/a\), sum the geometric bound on each leaf and budget to obtain
\[
 K=\sum_{s=0}^{d(B)}\sum_S [d(S)\le d(B)-s]
 \le \frac{e^{\lambda d(B)}}{1-e^{-\lambda}}
       \prod_i(1+e^{-\lambda d_i}).
\]
Expand \(e^{a\lambda d(B)}=\prod_{i\in B}(1+(e^{a\lambda d_i}-1))\). The joint-error bound makes its expectation at most \(\prod_i(1+e^{-(c-a\lambda)d_i})\). Taking \(\lambda=c/(2a)\) yields, for **every** proper fixed wiring,
\[
 \mathbb E[K^a\mid\pi]\le (1-e^{-\lambda})^{-a}
      \prod_i(1+e^{-\lambda d_i})^{a+1}.
\]
The deterministic program uses integer budgets and works without knowing \(a,c,\lambda\). A fixed wiring with few short variables can already make the product bounded. The next calculation handles the short cycles that actually occur after conditioning.

## The cost of conditioning a cycle statistic

Write \(P_q\) for the probability that \(q\) designated triples are proper in the cycles of a uniform permutation of \(3q\) elements. There is a random \(Z\in[0,1]\), independent of \(q\), such that \(P_q=\mathbb E Z^q\). In the random-frequency representation of permutation cycles, sample the cycle label of each position independently given frequencies \(p\). Then \(Z=6\sum_{i<j<k}p_ip_jp_k\). Equivalently, first use \(D\) labels with symmetric Dirichlet parameters \(1/D\). The probability of a specified equality partition with \(k\) blocks of sizes \(l_i\) tends, as \(D\to\infty\), to \(\prod_i(l_i-1)!/(3q)!\) by the Dirichlet moment formula. This is exactly the permutation-cycle partition law. The following moment inequality thus also follows by applying it in every finite-\(D\) model and taking limits. [Pitman, *Combinatorial Stochastic Processes*, Chapter 3](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf)

Put \(\epsilon_q=-\log(P_q)/q\). Concavity of \(x^{1-t/q}\) gives \(P_{q-t}/P_q\le e^{\epsilon_q t}\) for \(0\le t\le q\), with the endpoints immediate. Also \(\epsilon_q\to0\) by the subexponential lower bound for \(P_q\). Even without its precise rate, \(P_q=\mathbb E Z^q\) and \(\Pr(Z>1-\delta)>0\) for all \(\delta>0\) suffice. Conditional probabilities below only require the subexponential bound. [Proper-triple probability and its rate](cycles-after-enforcing-proper-variable-triples.md)

For any nonnegative \(f\) and the cycles \(C\) of \(\pi\),
\[
 \mathbb E\!\left[\prod_C (1+f(|C|))\,\middle|\,\mathrm{proper}\right]
 \le \exp\!\left(\sum_{j=1}^{3q}\frac{e^{\epsilon_q j}f(j)}j\right).
\]
Expand over selected cycles, of total length \(L\). Once those particular disjoint cycles are fixed, the complement is a uniform permutation. At least \(q-\min(q,L)\) triples are untouched. Restriction to their labels preserves uniform permutation cycles after deletion of the other positions. Hence the conditional probability of properness, divided by \(P_q\), is at most \(e^{\epsilon_q L}\). For prescribed counts \(a_j\) of selected cycles the unconditioned expected number of their unordered selections is \(\prod_j (j^{a_j}a_j!)^{-1}\) if \(\sum j a_j\le 3q\). This follows by choosing disjoint cyclic lists and permuting the remaining elements. Dropping the length limit after weighting each selection proves the inequality.

Apply it with \(f(j)=(1+e^{-\lambda j})^{a+1}-1=O_a(e^{-\lambda j})\). For sufficiently large \(q\), \(\epsilon_q<\lambda/2\), so the series is bounded independently of \(q\). The finitely many smaller sizes can be absorbed into the constant. The budget search bound and \(T\le O(m)(1+K)\) prove the stated moment estimate.

## Uniform satisfiable signings, including conditioning the wiring jointly

The same clock-moment bound holds when one samples a proper wiring first and then chooses its signing uniformly from all satisfiable signings. It also holds in the experiment that samples both a uniform permutation and fair occurrence signs and conditions **jointly** on properness and SAT. Joint conditioning can substantially reweight the wiring.

For a fixed proper wiring write \(M(F)\) for the number of satisfying assignments. If the hidden assignment is uniform, a particular polarity list \(F\) has planted probability \(M(F)/(2^v7^q)\). Planting hence overrepresents formulas with many models. A second assignment obtained by flipping the nonempty set \(U\) differs on at least \(d(U)/3\) clauses. On each affected clause it is killed by one of the seven allowed signs. Conditional on the planted assignment, row independence gives
\[
 \mathbb E_{\rm pl}[M\mid\pi]\le\sum_U (6/7)^{d(U)/3}
 =\prod_i(1+(6/7)^{d_i/3}).
\]
At a fixed wiring, uniform satisfiable signings have density \((1/M)/\mathbb E_{\rm pl}[1/M\mid\pi]\) relative to planting. Its maximum is at most \(\mathbb E_{\rm pl}[M\mid\pi]\) by Jensen's inequality. Multiplying the preceding fixed-wiring clock estimate by this additional product still gives factors of the form \(1+O_a(e^{-\kappa_a j})\) for some \(\kappa_a>0\). The cycle estimate therefore proves the first assertion.

For joint conditioning, replace uniform permutation sampling at the outset by the Ewens law with parameter two, which assigns relative weight \(2^v\) to a permutation with \(v\) cycles. Condition this law on properness, and draw planted signs with a uniform witness. The factors \(2^v\) and \(2^{-v}\) cancel, leaving joint density proportional to \(M(F)\) on proper permutation/sign pairs. Tilting by \(1/M\) now gives **exactly** the joint uniform proper-and-SAT law. We verify that the normalizer stays bounded away from zero.

The cycle statistic bound proved above extends to parameter two with a factor 2 in front of the series in its exponent. For disjoint specified cycles with total length \(L\) and count \(b\), the expected number of unordered selections of type \((a_j)\) is the uniform-permutation expression times \(2^b(m-L+1)/(m+1)\). This follows from the normalizer \(\sum_{\pi\in S_m}2^{v(\pi)}=(m+1)!\). The residual permutation has the same Ewens parameter. Its cycle partition on untouched labels has the same law as the smaller Ewens permutation, by sequential insertion. Proper-triple probabilities still satisfy the moment inequality, now using symmetric Dirichlet parameters \(2/D\) in the finite-label proof. Under parameter two the probability of properness is at least \(P_q/(m+1)\) by the change of measure, so its logarithm is still \(o(q)\). These facts prove the claimed series bound. In particular the expected model count under this planted-and-tilted wiring law is bounded by an absolute constant. Thus \(\mathbb E[1/M]\ge1/\mathbb E[M]\) is bounded away from zero, the final change of measure has bounded density, and all fixed clock moments survive. This calculation is for raw occurrence polarities. Mapping them into cycle differences and then masking merely presents the resulting equivalent formula to the decoder.

## The probability of SAT and the number of witnesses

There is also a sharp correction to the first-moment bound. Under proper wiring with parameter \(\theta=1\) or 2 and uniform-seven planting, the number of models converges in law to \(2^Y\), where \(Y\) is Poisson with mean \(\theta\log 7\). In particular \(\mathbb E_{\theta,{\rm pl}}[1/M]\to 7^{-\theta/2}\). This extends the short-cycle argument for unconditioned wiring to the rare properness event. [Unconditioned calculation](random-signs-on-the-two-matching-sat-files.md)

Here are the conditioning details. Fix a cutoff \(J\). In computing any fixed joint factorial moment of the counts of cycles of lengths at most \(J\), mark the contributing ordered cycles. Their combined length \(L\) is fixed. All but \(O_L(1/m)\) of the choices of marked positions meet different clauses. For these choices the residual properness probability is at least \(P_q^{(\theta)}\): extend the residual Ewens permutation to one on \(m\) labels by consistent insertion into the marked slots with fresh labels. Full properness implies all residual constraints. The prescribed marked cycles themselves pose no conflict on distinct clauses and meet no residual cycle. The upper bound \(P_{q-\min(q,L)}^{(\theta)}\) holds for every choice. The two bounds have ratio tending to one. Thus the conditional factorial moments tend to those of independent Poisson variables with means \(\theta/j\) for \(j\le J\). The same counting upper bound, marking one or two short cycles with a required same-clause collision of positions, shows that the probability of such a collision is \(O_J(1/m)\).

A cycle of length \(j\) can be flipped alone precisely when its variable was never the unique true literal on a row. Its probability of being flippable under planting is \((6/7)^j\). Short cycles meeting distinct clauses have independent flippability, and any subset of flippable short cycles can be flipped jointly. Conversely, a flip set using only short cycles that contains an individually forbidden flip cannot be a solution on this event. Hence their number of free bits tends to a Poisson law of mean \(\theta\sum_{j\le J}(6/7)^j/j\).

It remains to rule out a second assignment that also changes a long cycle. In the bound for \(\mathbb E_{\rm pl} M\), retain only subsets with at least one selected length \(j>J\), and distinguish one such cycle in the selection expansion. Writing \(b_j=\theta e^{\epsilon_q^{(\theta)}j}(6/7)^{j/3}/j\), the resulting upper bound is \((\sum_{j>J}b_j)\exp(\sum_j b_j)\). Its limsup as \(q\to\infty\) tends to zero with \(J\). Markov's inequality finishes the argument; bounded convergence for the inverse count then gives the constant.

In particular, for uniform permutation wiring conditioned on properness \(E\), with **independent fair raw polarities**,
\[
 \Pr(\mathrm{SAT}\mid E)\sim \tfrac17(7/8)^q\,\mathbb E[2^V\mid E],
\]
by the parameter-two tilt. With **independent fair matching-edge signs**, which can be cycle-inconsistent, the analogous probability is \((7/8)^q(1/\sqrt7+o(1))\). Indeed consistency for a fixed wiring costs \(2^{-V}\), exactly canceling the change of measure \(2^V\). Joint conditioning on SAT in the latter experiment therefore uses the parameter-one planted law tilted by \(1/M\); the same clock bounds apply. These probability calculations count actual occurrence assignments modulo the fixed gauge convention, with no factors for the names in unused DIMACS headers.

## Consequence for a putative hard distribution

At the encoded linear deadline \(C N\), the probability that this one exact solver exceeds the deadline is \(O_{a,C}((\log(m+2))^{-a})\) for every fixed \(a\). Even conditioning this planted law further on events of probability bounded below by an inverse fixed power of \(\log m\) leaves an expected \(o(N)\) clock, by Hölder's inequality with a sufficiently large fixed moment. Hard inputs could occur on rarer events, under other sign laws, or on adversarial wirings. The algorithm uses the \(4/7\) literal bias in the seven-pattern planting rule. A rule uniform on the four odd-parity truth triples has no such bias and gives consistent linear equations instead. The uniform-seven conclusion gives no worst-case lower bound and does not transfer to that rule by the bias calculation.

Literal majority already appears in planted-SAT algorithms. The cited planted 3-SAT paper chooses random clauses in a different model. Semirandom planted-CSP research also treats more general sign distributions on arbitrary scopes. The results used here are the specific fixed-wiring search estimate and its integration against the conditioned permutation law. Small signings were checked by exhaustive counting under both changes of measure, and 400 arbitrary files were tested against brute force. Priority has not been established. [Finite audit](../audits/proper_planted_model_search.py) [Krivelevich and Vilenchik](https://www.math.tau.ac.il/~krivelev/randSAT.pdf) · [Guruswami, Hsieh, Kothari and Manohar](https://arxiv.org/abs/2309.16897)
