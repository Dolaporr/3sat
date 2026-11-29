# Three old rows suffice with literal retention of every selected name

The three-parent threshold holds with the strongest terminal convention: all old names appearing in the chosen rows occur in the new rows of **that same move**, and the only new name there is globally fresh. A fixed finite menu and fixed satisfiable seed generate the programmable 3-SAT sign orbit under this convention. Every move adds precisely one row and one name and is locally projection-essential on both sides. The [two-parent obstruction](the-smallest-projectively-essential-matching-loss.md#up-to-two-parents-even-with-retained-or-terminal-only-children) still applies below this threshold.

The underlying clause compiler uses one named pair on each of two banks, routes a selector twice, and then realizes the OR of the first two literals and a check with the third. Its literal signs, matching-autarky resistance, chronological single-edit compilation, linear-time reduction and encoded length estimates apply without change. The following construction supplies its previously missing strictly local transport operation. [Two-block 3-clause compiler and physical clock](three-selected-rows-and-the-3sat-sign-orbit.md)

## Building a contact to every data name

Write $P(a,c;t)$ for $(a,c,t),(a,c,-t)$; its truth is $a\lor c$. Use distinct public names $p,c,d$. The fixed seed has a four-row pin for $p=1$, both pairs $P(p,c;d),P(-p,c;d)$, and two contacts $(p,d,b_p),(c,d,b_c)$ on separate private third names.

Fix $a=p$ or $a=-p$. Split the first row of $P(a,c;d)$ with fresh $h$ to obtain a selected three-row set
\[
 (a,c,h),\ (a,c,-d),\ (a,d,-h).
\]
This equals $(a\lor c)\land(a\lor d\lor\neg h)$ pointwise. With fresh data name $Z$, replace the set by
\[
 P(a,c;d),\quad(a,-c,Z),\quad(-Z,d,-h).
\]
Projecting $Z$ gives $(a\lor c)\land(a\lor\neg c\lor d\lor\neg h)$, the same relation. To isolate a pair clause take $a=c=0$ and choose $Z=0$. To isolate either other child take $a=0,c=1,d=0,h=1$, where the two remaining pivot literals conflict. The preceding three rows have the two control failures $a=c=0,h=d\in\{0,1\}$ and the residual failure $a=0,c=1,d=0,h=1$. The original pair returns with the same literal selector $d$. Arbitrarily many names $Z$ can therefore be built, each with its own activation row $(a,-c,Z)$ and its own contact $(-Z,d,-h)$. Generate all names in both banks before distributing the pairs. The two series may share $c,d$.

Use the three-parent outside-occurrence operation on $P(k,e;t)$ to provide a contact $(e,t,v)$ while preserving the pair. First prepare $(k,e,h),(k,e,-t),(e,t,-h)$ by an ordinary split. Replace the three by $P(k,e;t),(e,t,v),(e,-v,-h)$, which just splits the effective last conjunct $(e,t,-h)$. This is the operation already verified in the clause compiler.

To distribute $P(a,c;t)$ to one raw bank name $Z$, first obtain the contact $(c,t,v)$ by this operation. Then use the **swapped-selector** implication step
\[
 P(a,c;t),\ (a,-c,Z)\quad\longmapsto\quad
 P(a,c;u),\ P(a,Z;t)
\]
with fresh $u$. At $a=0$ both $c$ and $Z$ must be true, and at $a=1$ all constraints hold. An individual old pair clause is witnessed at $a=c=0$; the old implication at $a=0,c=1,Z=0$. Either new pair can fail by making just its named condition false and assigning its selector appropriately. This leaves $t$ at the distributed pair **and** in the contact to $c$, while the controller has a fresh selector for the next distribution.

## Routing through one contact per step

Suppose $t,s$ have a known row $(L_t,L_s,W)$ where $L_t,L_s$ are their signed literals and none of its names is an endpoint of the pin $P(A,B;t)$. Select exactly the pin and this contact, and emit
\[
  P(A,B;s),\ (L_t,L_s,w),\ (L_t,-w,W)
\]
with fresh $w$. The projection equals $(A\lor B)\land(L_t\lor L_s\lor W)$ on **all** old names, including $t$. Both $t$ and $s$ remain in the new contact $(L_t,L_s,w)$, so this same linkage can be used repeatedly. Test either pair clause by making its endpoints false, choosing the requested selector and satisfying the contact via $W$. Test either split child by making the whole contact false and the pin true. The old contact and old pin rows have the analogous private failures.

Each distributed pin $P(-p,Y;t)$ has a $t$-to-$c$ contact; every target data name $X$ has a $d$-to-$X$ contact. Route its selector along $t,c,d,X$ using the seed's $c$-to-$d$ contact in between. If $t=d$ route directly. With positive-bank $P(p,X;t_X)$, consume the row $(-p,X,Y)$ by the swapped implication
\[
 P(p,X;t_X),\ (-p,X,Y)\quad\longmapsto\quad
 P(p,X;u),\ P(X,Y;t_X).
\]
Before the swap use the outside-occurrence operation with endpoint $p$ to record $(p,t_X,v)$. Thus the new cross-pair selector can follow $t_X,p,d,Z$ to any requested $Z$ distinct from $X,Y$, using the $p$-to-$d$ seed contact. Again skip straight to $Z$ when $t_X=d$. The positive bank remains ready for further uses. The other negative-bank row $(-p,Y,-X)$ remains in place to become the required binary condition. No routing step crosses an endpoint of its selected pair; all non-public auxiliary names are private when introduced.

Projecting the auxiliary carrier splits restores their initial contacts. At $p=c=d=1$ the seed and controller pairs, all auxiliary deposits on $c$ or $p$, and all initial raw contacts $(-Z,d,-h)$ hold for arbitrary data. All activation rows have already been consumed. Thus the programmed data constraints are exactly the six previously described rows per proper source clause. The whole procedure needs a constant number of updates per data name and per source clause. It retains the $O(N)$ reduction in physical encoded length and deterministic RAM time. The [physical-input audit and solver-clock transfer](checking-the-physical-clock-on-a-balanced-sat-step.md) also compose it with the wide-clause reduction for all ordinary DIMACS SAT files, including optional comments and noncanonical names, and state the word-width convention needed for native solver composition. This also works with at most one edit per step, confined to an inherited literal of a genuinely new child, by appending the one-parent programming phase. [Birth-only sign edits](one-birth-edit-per-step-in-the-programmable-sat-history.md)

The [audit](../audits/strict_three_parent_hub.py) exhausts the local truth and deletion tests for the new templates, checks all eight sign patterns of routing contacts, and checks 1,829 actual moves on 19 source formulas. In every selected patch exactly one new name occurred and every old name remained. Independent SAT search reproduced all 232 pinned input assignments, including an unsatisfiable eight-clause proper source. [Lean](../lean/ThreeParentSignProgramming.lean) checks the raw-name factory, selector swap, signed two-name contact and final Boolean clause projection.
