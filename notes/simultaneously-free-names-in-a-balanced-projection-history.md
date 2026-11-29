# Free names shared by all signings of a balanced projection history

Keep a designated set of $k$ seed names fixed. Let $m$ be the final number of row occurrences, $v$ the number of names including the seed names, and $D=m-\nu$ the number of rows missed by a maximum incidence matching. A transformation adding one row and one new name preserves $b=m-v$.

There is a sign-independent set $W$ of internal names with the following property. Delete the rows $N(W)$ meeting $W$. For **every signing**, every satisfying assignment of the remaining rows on the remaining names can be extended to satisfy the original signed formula in at least $2^e$ ways, where

$$
e=|W|-|N(W)|\ \ge\ D-b-k .
$$

In fact there are $e$ designated names in $W$ whose bits can be chosen independently after fixing the remaining formula's assignment. This works with arbitrary values pinned on the seed, without knowing the expansion history or its original signs.

Take a maximum matching restricted to internal names, of cardinality $q\le\nu$. Start at its unmatched internal names, traversing nonmatching incidences from names to rows and matching incidences from rows to names. Write $W$ for the reachable names. Every neighbor of a reachable name is reachable: even its matched row has already been visited. Every reachable row is matched, since otherwise there would be an augmenting path. Its partner is reachable. Conversely every matched member of $W$ arrived through its matching edge. Thus the matching pairs $N(W)$ bijectively with the matched members of $W$, leaving $e=v-k-q\ge v-k-\nu$ free members. For any signing set each matched member to satisfy its selected row literal. This covers all touched rows, whatever values the free members receive, and no member of $W$ occurs in the remaining rows. This is the usual construction of a matching autarky applied with the seed columns held out. [Kullmann, *Constraint Satisfaction Problems in Clausal Form I: Autarkies and Deficiency*](https://doi.org/10.3233/FI-2011-428)

For a fixed seed and balanced history, unbounded $D$ therefore forces unboundedly many free bits and a growing family of simultaneously dispensable rows. If every name occurs and the clause width is at most three, $|W|\le 3|N(W)|$, so $|N(W)|\ge e/2$. The incidence choice of these rows and bits works for every signing, although the matching assignment depends on the signs.

* If every final row is indispensable for the existential relation on seed values, $D\le b+k$. Local indispensability in each individual replacement does not provide this global hypothesis.
* If one accepting seed assignment has at most $A$ extensions in the final signing, $D\le b+k+\lfloor\log_2 A\rfloor$. This includes parsimonious transformations of satisfiable seeds. With no accepting seed assignment this argument about the number of extensions is vacuous.
* The remaining incidence may still support a hard decision language under sign changes. For example, take an arbitrary family of proper ternary formulas with $m_0-v_0=b_0\ge 0$, and assume $b_0$ is even. Appending $b_0/2$ disjoint proper ternary rows on fresh triples makes the total row-minus-name difference zero and preserves every decision instance, under every signing of the new rows. This example supplies a static padded scope, not a fixed-menu local construction.

This matching consequence rules out an unbounded-deficit history whose every row remains essential at the original seed interface. A history that grows a genuinely difficult surviving kernel after the matching autarky is removed is a separate possibility.
