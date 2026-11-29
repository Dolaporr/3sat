# The minimum formula size at every return distance under pivotal sign changes

Start with a satisfiable set of distinct proper ternary clauses in which exactly two rows are nonpivotal. Independently allow each of the other \(p\) rows to change its individually fatal sign. The *distance* is the minimum number of these signs one must change together to get another satisfiable formula. Thus all masks of Hamming weight \(1,\ldots,d-1\) are unsatisfiable at distance \(d\). The smallest number of pivotal rows at distance \(d\) is
\[
 P(d)=
 \begin{cases}
 9d & 2\le d\le4,\\
 12d-12 & 5\le d\le8,\\
 d(d+2)&d\ge9 .
 \end{cases}
\]
The total number of rows at the minimum is \(P(d)+2\). For \(d\ge9\) there is a nested optimal family. Introducing one name and appending exactly \(2d+3\) rows increases its distance from \(d\) to \(d+1\). This is a size induction on actual SAT verdicts. A globally correct unrestricted RAM decides all the switched inputs in linear encoded time by the [renamable Horn argument](how-many-literal-signs-can-individually-destroy-sat.md#what-an-actual-ram-can-do-on-the-sign-cube).

## Why a directed cut gives exactly the return distance

Normalize the unique center model to all zeros. The two guards are negative triples on disjoint sets \(A,B\) of size three. All remaining rows are \((u,v,\neg h)\), with distinct variables, and are written as the directed rule \(\{u,v\}\to h\). These conclusions, including uniqueness, follow from single-flip pivotality as proved in the [structural argument](how-many-literal-signs-can-individually-destroy-sat.md#two-necessary-guards-and-the-first-extremizer).

For a zero set \(Z\) hitting both guards, call a rule outgoing if its body lies in \(Z\) and its head lies outside. Write \(\partial Z\) for this set of rules. Exactly these rows must flip among the triggered rules: if the head lies inside, its positive sign after a flip would make the row false. Every rule with body outside \(Z\) tolerates either switch value. Thus flipping precisely \(\partial Z\) permits \(Z\), and any mask permitting \(Z\) must include \(\partial Z\). The full set \(Z\) works only with the all-zero mask. Every proper guard-hitting set has a nonempty cut, since the center model is unique. Therefore the distance equals the minimum proper guard-hitting cut size. Taking \(Z\) to be one cross pair proves that the minimum exists. In the reverse direction, any such rule system with every cut of size at least two has the unique all-zero center and all the rule rows are pivotal.

## Lower bounds for all numbers of variables

Write \(n\) for the number of occurring names. Each of the nine cross pairs \(a,b\) on opposite guards has at least \(d\) different heads. Properness and distinctness give \(n\ge d+2\) and \(p\ge9d\). For each name \(h\), take \(Z\) to be all names except \(h\). It hits both guards and its cut counts every rule headed at \(h\). Hence \(p\ge nd\ge d(d+2)\).

Call a cross pair exact if it has just \(d\) heads. At least \(d-4\) of these heads are outside the two guards. After adjoining any such head \(t\) to the pair, only \(d-1\) of its original rules still leave. A further outgoing rule must use a body \(\{a,t\}\) or \(\{b,t\}\). A rule with such a body can repair at most three of the resulting triples: its outsider is fixed, as is one guard coordinate. If \(e\) cross pairs are overfilled, their excess costs at least \(e\) and the remaining \(9-e\) pairs require at least \((9-e)(d-4)/3\) additional rules on other bodies. For \(5\le d\le7\) this gives \(p\ge9d+3(d-4)\). At \(d=8\), \(n\ge11\) gives \(p\ge88\); at \(n=10\) every cross pair is exact and at least 12 more rules are needed. This completes all lower bounds. [Lean checks of the repair arithmetic](../lean/PivotalSignBudget.lean)

## Matching constructions

Write \(A=(a_0,a_1,a_2)\) and \(B=(b_0,b_1,b_2)\) in cyclic order. A present but incomplete subset of either three-cycle has exactly one successor edge leaving it. For \(d=2\) give each cross body its two cyclic successors, one on each axis. If \(I,J\) are the nonempty sets of present positions on the respective guards, the cut is \(\mathbf1_{|I|<3}|J|+\mathbf1_{|J|<3}|I|\), at least two whenever the six names are not all present. For \(d=3\) also give each body the other possible \(A\)-head. For \(d=4\) give it the other possible head on both axes. The respective cut counts are
\[
 |I|(3-|I|)|J|+|I|\mathbf1_{|J|<3},\qquad
 |I||J|(6-|I|-|J|).
\]
Their proper minima are three and four. Each singleton cross pair attains the stated distance.

For \(d\ge5\) take \(n=d+2\) names and write \(O\) for the \(o=d-4\) outsiders. Give every cross pair **all** \(d\) other names as heads. An outsider attached to axis \(A\) supplies the three further rules \(\{a_i,t\}\to a_{i+1}\), and attachment to \(B\) is defined in the same way.

* For \(5\le d\le8\) partition all outsiders as evenly as possible between \(A\) and \(B\). Every outsider is attached and each axis has at least \(\max(0,d-6)\) attachments. The total is \(9d+3o\).
* For \(d\ge9\) put the outsiders in fixed order. Attach all except the first two to axis \(A\). Attach all except the third and fourth to axis \(B\). For each outsider head \(h\), add \(\{a_0,t\}\to h\) for every other outsider \(t\) except the first four other outsiders in that order. Thus each outsider head gains \(d-9\) incoming rules in addition to its nine cross bodies. All listed clauses are different. The total is \(9d+6(d-6)+(d-4)(d-9)=d(d+2)\).

To verify the cuts write \(i=|A\cap Z|,\ j=|B\cap Z|,\ k=|O\cap Z|\). The cross rules contribute \(ij(d+2-i-j-k)\). If both axes are incomplete the attachment rules contribute at least \(k\). For \(i=j=1\) the sum is at least \(d\). In the other cases \(i,j\in\{1,2\}\), the sum is minimized at \(k=o\), where it is \(ij(6-i-j)+d-4\ge d\). If one axis is complete and the other is incomplete the minimum of the cross and attachment contributions is likewise attained with all outsiders present: removing one outsider gains \(ij\ge3\) cross rules and costs at most one attachment on the incomplete axis. At \(k=o\) the cross rules contribute six for \(i=3\) and \(j=1,2\), or upon interchanging axes. Adding the attachments gives at least \(d\).

If both axes are complete, let \(r\) outsiders be absent, where \(1\le r\le o\). The nine cross rules per missing head already suffice for \(d\le9\). For \(d\ge9\) each absent \(h\) has at least \(d-9-(r-1)\) extra present-tail rules, since its extra outsider tails are different and exclude \(h\). Counting also its nine cross rules gives at least \(r(d+1-r)\ge d\) outgoing rows. In all ranges a singleton cross pair has precisely \(d\) outgoing rules. This proves the upper bounds.

From \(d\ge9\) onward append the next outsider last in the order. All old cross rules, axis attachments and old incoming rules survive unchanged. The difference of the two optimal row counts is \(2d+3\). Semantically the new center again has only the all-zero model, and all head-flip masks of weight at most \(d\) now reject. The claim about distance does not require verdict preservation on every old mask.

## A core behind a switch of width \(d\)

One may put unrelated proper input scopes after the seed, with \(d\) pins on each data name \(x\). Use rows \((u,v,\neg x)\) on \(d\) distinct pairs of seed names different from the release pair \(\{a_0,b_0\}\). Such pairs exist for every construction above. Initially orient every data row with exactly one negative literal. Deleting fewer than \(d\) rule rows leaves all seed names forced to zero by the cut bound, and at least one pin survives per \(x\). Thus every nonempty subset of fewer than \(d\) head flips, including in the pins or data, rejects. In the reference configuration, flipping the \(d\) seed heads at the release pair admits \(Z=\{a_0,b_0\}\) on the seed and frees the data variables. The data reference has the all-zero model, so the return distance remains exactly \(d\).

With arbitrarily specified signs on the data rows \(H\), keeping all the switch bits off gives \(H(0)\), switching a nonempty proper subset of the designated \(d\) bits rejects, and switching them all gives precisely \(\mathrm{SAT}(H)\). The proof only uses the fixed seed rows and pins, apart from the final valuation of \(H\). The growth in the scaffold is \(P(d)+2+dv_H\) rows. For fixed \(d\) this is linear encoded overhead after dense renumbering. It gives ordinary signs on actual files with the stated switch behavior. Independent arbitrary signs on the data are additional inputs. A proof forcing *time* would need to show that some program-independent operation on the unlocked data exceeds the encoded-length clock. The radius theorem alone allows a linear-time decision on the entire head-switch cube.

The [audit](../audits/pivotal_sign_distance.py) enumerates every guard-hitting zero set through \(d=12\), verifies the nested rule sets through \(d=16\), and compares the width-two switch to direct truth tables on all 1,024 choices for a three-variable signed data core. The [Lean file](../lean/PivotalSignBudget.lean) checks the integer inequalities for the repair count and final outsider cut. The full combinatorial extremality and native solver claims are manuscript proofs.
