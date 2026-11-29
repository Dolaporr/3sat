# Three selected proper clauses suffice when a local dummy may leave its patch

There is a fixed satisfiable seed and a finite grammar selecting at most **three old rows per step** whose signed descendants encode arbitrary proper 3-SAT with linear incidence blowup. Every physical step adds one proper row and one globally fresh occurring name, preserves every old occurring name globally, and projects exactly to its selected old predicate for every assignment of the old names. Deleting a single new row enlarges that local projection; every old selected row has a private failure. Every previously existing name appearing in a child already occurs among the selected parents.

One operation allows an old dummy to disappear **from the selected local patch**. A recorded occurrence of that same name remains physically present elsewhere. Requiring literal retention of every old terminal inside the selected patch as well gives the same theorem with **four** old rows per step: explicitly retain that recorded occurrence during the operation. A separate [strict three-parent construction](three-parents-without-dropping-any-terminal.md) satisfies this extra condition too by routing the selector through a permanent contact. The exhaustive [two-parent matching obstruction](the-smallest-projectively-essential-matching-loss.md#up-to-two-parents-even-with-retained-or-terminal-only-children) also allows omitted old dummies and finds none.

## Three local operations

Write $P(c,e;t)$ for $(c,e,t),(c,e,-t)$, which imposes $c\lor e$. A pin propagates along an implication by the three-to-four operation
\[
 P(a,b;t),\ (-a,b,c)\quad\mapsto\quad P(a,b;t),\ P(b,c;u)
\]
with fresh $u$. Both sides mean $(a\lor b)\land(b\lor c)$ after projection. If $b=0$, both $a$ and $c$ are required. Setting $b=0$ and failing only one of these two requirements proves individual necessity, with the selector signs chosen for each designated row. The old implication itself is necessary at $b=0,a=1,c=0$.

Two balanced steps give an outside occurrence for a private pin selector. Split $(c,e,t)$ to $(c,e,h),(e,t,-h)$ with fresh $h$ and keep $(c,e,-t)$. The three now mean exactly $(c\lor e)\land(e\lor t\lor\neg h)$. Replace these three by
\[
 P(c,e;t),\ (e,t,v),\ (e,-v,-h)
\]
with fresh $v$. The last two split the old residual with anchor $e$. Their projection is the same residual. To isolate a pin clause use $c=e=0$, select $t$ as needed, and choose $h$ to satisfy $t\lor\neg h$. To isolate either split row choose $c=1,e=0,t=0,h=1$, where the two fresh literals conflict. The original three have their private failures as in the [storage identity](a-fixed-balanced-expansion-menu-can-program-circuit-sat.md). Now $(e,t,v)$ records the old selector, and $(e,-v,-h)$ supplies an independent carrier for the name $e$.

To retarget a pin to an arbitrary distinct data name $s$, select $P(c,e;t)$ and a carrier $(s,A,B)$ whose two other signed names are private to the carrier construction. Replace all three by
\[
 P(c,e;s),\ (s,A,u),\ (s,-u,B).
\]
The last two are an ordinary split. Both sides mean $(c\lor e)\land(s\lor A\lor B)$ after projection, independently of $t$. The carrier admits both values of $s$ when $c=e=0$, and the pin can be true when $s=A=B=0$, giving every deletion witness. Save one new carrier containing $s$ for later use. The name $t$ remains in its earlier $(e,t,v)$, which lies outside the selected three. To retain $t$ inside the patch too, include that row unchanged as a fourth parent and fifth child. It does not affect the witnesses: one can set $v$ true when testing other rows, and to fail the recorded row choose $c=1,e=t=v=0$ and satisfy the independent carrier.

## Producing the scopes

Use a seed pinning $p=1$ by the four proper rows $(p,\pm k,\pm l)$. Start two independent guarded implication paths, one with guard $p$ and one with guard $\neg p$. Ordinary one-parent splits along a single edge create any desired path length. Use the three-parent propagation along each edge, retaining the initial named pin and introducing the successors. The positive bank now holds $P(p,X;t_X)$ for every original input variable $X$; the negative bank holds $P(-p,Y;t_Y)$ for every fresh gate/check name $Y$. Apply the two-step outside-occurrence construction to each pair. Reserve the resulting carriers for all $X,Y$ and the recorded selector occurrences. Spare endpoints need only remain satisfiable; choose their signs to make their $p$ literal true in the final file.

To write a block for distinct data names $X,Y,Z$, where $X$ is an original positive-bank input and $Y$ an unused negative-bank head, do the following.

1. Retarget $P(-p,Y;t_Y)$ to $X$ using the carrier for $X$. Its two rows are $(-p,Y,X),(-p,Y,-X)$.
2. Apply propagation to $P(p,X;t_X)$ and $(-p,X,Y)$. This retains the positive-bank pair and introduces $P(X,Y;u)$. The unused $(-p,Y,-X)$ remains.
3. Give the private selector $u$ its outside occurrence using the two-step construction and retarget $P(X,Y;u)$ to $Z$ using the separate carrier for $Z$. The resulting two rows both have physical scope $X,Y,Z$; the third, left over in step 2, has scope $p,X,Y$.

Each negative head is consumed once. A positive head or target carrier can be read arbitrarily many times. Split carriers remain on the same data name and fresh private names. Taking the second initial carrier from the two-step construction above ensures that the kept selector-bearing row of a pin is never needed for this routing. This separates the witness assignment for a retained fourth row from the target carrier's two private names, even under repeated routing.

## Programming a source 3-clause

For a proper input clause $(L_1,L_2,L_3)$ take two fresh negative-bank heads $U,V$. The first block uses $X=\mathrm{name}(L_1),Y=U,Z=\mathrm{name}(L_2)$. Since $p=1$, sign the $p$ position in its leftover row as $-p$. Program the resulting binary clause and two ternary rows to
\[
 (\neg L_1,U),\qquad (L_1,\neg L_2,U),\qquad (L_1,L_2,\neg U).
\]
These impose exactly $U=L_1\lor L_2$. The second block uses $X=\mathrm{name}(L_3),Y=V,Z=U$. Program its ternaries to $(L_3,U,V),(L_3,U,-V)$ and its conditional binary row to $(L_3,V)$. The first two impose $L_3\lor U$; when this holds a value of $V$ always satisfies the third. This proves the exact input projection. Positive-bank pins are already tautologically satisfied at $p=1$. Parked and repeatedly split carriers extend arbitrary head assignments by private names, as is seen by first projecting their ordinary splits and then setting the original private bits to satisfy both guarded rows. No signed duplicates are needed.

For $m$ source clauses the $6m$ gate/check rows use at most $v+2m+1$ names. Thus $D\ge4m-v-1$. If desired, program each source clause twice with fresh internal heads. Every input occurring in a source clause then meets at least four gate rows. Each OR head meets five and each check head meets three; check heads have disjoint sets of incident rows. The shared $p$ meets at least four. Every nonempty set of names touching one of the blocks is incident with strictly more block rows than its size: sum the degrees and divide by three if there is a name of degree at least four, and otherwise use the disjoint check heads. Consequently no matching autarky of any signing can remove any programmed row. All extra structure introduced for balanced growth can coexist with a genuine hard core.

The number of moves and physical rows is linear in the number of clauses and used variables. The final choice of signs can itself be compiled into at most four one-parent splits per row, with at most one inherited literal changed at birth in a truly new clause. [Chronological single-edit compilation](one-birth-edit-per-step-in-the-programmable-sat-history.md)

## The encoding cost for arbitrary proper source files

The map can be produced in $O(N)$ deterministic word-RAM time for an ordinary proper ternary source file of physical length $N$, including files with repeated clauses or unusually long names. Intern the canonical decimal spellings with a fixed-alphabet trie, and sort each row's three compressed signed names. Sort all rows by three stable counting-sort passes on the bounded integer name indices and deduplicate. Omit unused names. These operations take $O(N)$, including parsing. The number $m$ of distinct rows satisfies $m\log(m+2)=O(N)$: their canonical spellings are distinct fixed-alphabet strings, and the sum of their lengths is bounded by the physical length of representative rows up to a constant per row. Also $v\le3m$.

The construction needs $O(m+1)$ updates, each acting on a bounded number of known row handles; direct arrays track the live pairs, carrier rows and unconsumed path edges. Resigning or splitting rows for chronological programming has the same bound. Sequentially emit the final rows using dense names. A table of the first $O(m+1)$ decimal strings can itself be built by incrementing and copying a decimal counter in $O((m+1)\log(m+2))$ time, without division instructions. Both output length and total reduction time are $O(N+1)$. On the usual sufficiently spacious logarithmic-word RAM (for example $12\lceil\log_2(N+2)\rceil$), the [constant-overhead clock simulation](checking-the-physical-clock-on-a-balanced-sat-step.md#full-ordinary-sat-reduces-in-linear-encoded-time) implies that an $O(N)$ solver on this signed growth promise would already give an $O(N)$ solver on arbitrary proper ternary files; the same composition holds for the quadratic and cubic clocks. This is a reduction, and deciding either side of the resulting lower-bound equivalence remains open. [DIMACS normalization](packed-normalization-of-dimacs-clauses.md)

The [audit](../audits/three_parent_programming.py) verifies every template's local projection and single-row failures, then checks 2,324 actual balanced moves and 464 pinned SAT projections across the three-parent and strict four-parent variants, including an eight-row unsatisfiable proper source. [Lean](../lean/ThreeParentSignProgramming.lean) checks the propagation, selector transport, birth-edit and exact two-block 3-clause projections.
