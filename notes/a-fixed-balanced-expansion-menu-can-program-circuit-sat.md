# One fixed proper ternary expansion grammar can program circuit satisfiability

There is a fixed satisfiable seed and a fixed finite menu of local moves with the following properties.

* Each move removes a bounded number of proper ternary row occurrences, inserts exactly one more, and adds exactly one occurring variable. Every old local name still occurs on the new side. Globally existing names used in a move can all be required to occur in its old local rows.
* The existential projection across the new variable agrees with the old predicate for every assignment to *all* old names. Every old row has a private falsifying assignment. Deleting any new row strictly enlarges the one-step projection.
* For every fan-in-two Boolean circuit, an honestly grown scope list of linear size has a signing satisfiable exactly when the circuit accepts some input. The signed gate rows survive every incidence-matching autarky. The expanded scope can be constructed in polynomial time, with a constant number of moves per input and per gate.

This answers the fixed-seed growth question for **bounded local replacements that may retain rows and use a bounded number of independent local pieces**. Some new rows do not contain the fresh variable. The construction deliberately uses a nonminimal seed for the satisfiability task and permits sign changes after growth. The honest fixed-sign descendants all remain satisfiable.

## A place to put two obsolete names

Write $P(c,e;t)$ for the two clauses $(c,e,t),(c,e,-t)$. These impose $c\lor e$ for both values of $t$. Split the first row in the ordinary way, retaining the second. The three rows are now
\[
 (c,e,h),\quad(c,e,-t),\quad(e,t,-h),
\]
where $h$ is fresh. Their relation on **all four current names** is exactly
\[
 (c\lor e)\land(e\lor t\lor\neg h).
\]
If $c=e=0$, the first two clauses demand $h=1,t=0$, contradicting the third. Otherwise only the third can constrain the input. Recode these three rows as $P(c,e;u)$ and $(e,t,-h)$. With $u$ fresh this adds one name at zero net rows. It leaves both previous names $t,h$ in a single row. The same recoding with $u$ an already occurring reference name adds neither a row nor a name.

All rows in the three-row representations are essential. On the recoded side set $c=e=0$ and satisfy the residual row to test either sign of $u$; set $c=1,e=t=0,h=1$ to test the residual. On the first side, with $c=e=0$, use $h=t=0$ or $h=t=1$ to expose the two control rows. The same residual test applies. The ordinary initial split has the standard opposite-unit witnesses. Repeating the split and fresh recoding on the new pair gives a permanent supply of this zero-row/one-name operation; each generation parks its two retired names in a fresh row. Independent copies can be operated at different times.

## Generating named binary constraints

Use a seed containing $P(p,x_0;t_0)$ and $(p,-x_0,b)$. Subdivide the latter, keeping $p$ as the shared literal, until it is a path of implications guarded by $p$. At every path edge, in order, perform
\[
 P(p,x_i;t_i),\ (p,-x_i,x_{i+1})
 \quad\longmapsto\quad P(p,x_i;t_i),\ P(p,x_{i+1};t_{i+1})
\]
with fresh $t_{i+1}$. At $p=0$ both sides demand $x_i=x_{i+1}=1$; at $p=1$ neither constrains them. The old rows and the new rows are individually necessary by violating their binary pin, or by putting $x_i=1,x_{i+1}=0$ for the old implication. This produces one pair for each desired circuit name, with distinct private selectors.

For each name $x_i$ use the ordinary split and then the existing-reference recoding of the preceding section. There remain $P(p,x_i;s)$ with one shared reference $s$, and the private row $(x_i,t_i,-h_i)$. This row extends either value of $x_i$ and keeps both obsolete names. In any local update that introduces the existing $s$ as a selector, retain the seed row $(s,A,B)$ with private $A,B$. It permits either value of $s$. Pair the equal-count existing-reference recoding with an ordinary split in a separate permanent chain so the combined move grows by one row and one name.

## Writing the four rows of a gate

The seed also contains the four proper rows $(\neg p,\pm k,\pm l)$ imposing $p=0$. For distinct circuit names $x,y,z$, keep these four rows and change $P(p,x;s)$ to
\[
 (x,y,z),\ (x,y,-z),\ (x,-y,z),\ (x,-y,-z).
\]
In the honest signs the four impose $x=1$, which is precisely what the old pair imposed together with $p=0$. Retain $(s,A,B)$ and the private rows for $y,z$ in both sides of this local replacement. Thus every old name in the new rows already appeared locally; every old local name remains. The private tails of the retained input rows permit every setting of $y,z$. An assignment with $p=x=0$ exposes any requested new gate row by choosing its two input bits. It exposes either old pair row by choosing $s$. To expose a row of the $p$ pin put $p=x=1$ and select its two bits. To expose either retained input row put its head to zero and choose its private bits; $p=0,x=1$ satisfies the gate constraints. The reference row is tested with $s=A=B=0$. All unspecified carrier constraints can be satisfied independently. This proves irredundancy on both sides.

This change takes two extra rows and no new names. To implement it with the precise one-step clock, keep two disjoint supplies from the first section and a disjoint guarded equality on three names. The equality has two irredundant encodings: the three implications round a directed triangle, or four implications in both directions along a three-vertex path, all with the same additional guard literal. With guard false, each encoding requires three equal bits. Each cycle edge and each oriented path edge has a private failure. With guard true every row holds.

1. Prepare each supply by its ordinary one-row/one-name split, once apiece.
2. Combine the gate change $(+2,0)$, the first supply recoding $(0,+1)$ and the four-to-three equality change $(-1,0)$. The pair of counts is $(+1,+1)$.
3. Combine the second supply recoding $(0,+1)$ with the three-to-four equality change $(+1,0)$. This also gives $(+1,+1)$ and restores the equality representation.

The ordered pairs count rows and occurring names. Each compound move has just one fresh name. Its parts have disjoint variables, except for the explicitly checked references and carriers inside the gate component. Each part is satisfiable. A witness to necessity of a row in one part therefore extends across all other parts, including on the existential output side. There are finitely many move templates, independent of circuit size. All introduced names survive as actual occurring names. The fixed seed consists of the guarded implication start, the four-row $p$ pin and reference row, one disjoint driver row, two binary-pair supplies, and the four-row equality representation.

## Programming and reading the signed scope

Provide one named pair per input, per gate, and one for a final acceptance check. In a gate block on $(x,y,z)$ forbid exactly the four triples for which $x\ne f(y,z)$. This gives the four signed clauses computing an arbitrary two-input Boolean gate. For a unary operation choose a different unused circuit input as the second formal input and ignore its value; a reserved name works uniformly. A repeated-input operation can be treated as unary. For the acceptance block on a new name, the circuit output $o$, and a separate name, forbid the four triples with $o=0$. Inputs and unused pairs are unconstrained by choosing the sign $\neg p$ for their $p$ positions. Keep the four clauses enforcing $p=0$. Each parked carrier extends either value of its head using a private tail, and the separate supplies, driver, equality and reference can all be satisfied. Consequently the projection of the programmed formula onto its circuit inputs is the circuit's exact acceptance relation.

If there are $g$ programmed gate and acceptance blocks, their $4g$ rows use at most $3g$ names. The full maximum matching deficiency is at least $g$. More strongly, for any nonempty set $U$ of variables appearing in these blocks, every name in $U$ occurs in at least four of their rows and each such row has width three. The number of gate rows touched is at least $4|U|/3>|U|$. No matching autarky on the entire formula can touch a gate variable, since touching these rows would require matching them to distinct touched variables appearing in the same gate rows. The generic free-name region forced in a balanced history therefore coexists with an arbitrary circuit computation in the surviving core. [Free names forced by matching deficiency](simultaneously-free-names-in-a-balanced-projection-history.md)

One can also keep the grown scope fixed for all formulas with given numbers of variables and clauses. For each literal position make a fixed bank of unary gates, one per candidate input bit, and OR their outputs. Program the selected candidate to be the needed signed literal and every other candidate to be constant false. Combine these literal values by the fixed clause ORs and final AND. This elementary variant takes $O(mv)$ gates for $m$ clauses and $v$ input variables. The linear bound above instead preserves an individually specified circuit topology. Universal factor graphs for SAT have a separate prior literature; the additional restriction here is the balanced growth history. [Feige and Jozeph, *Universal Factor Graphs*](https://arxiv.org/abs/1204.6484)

All moves use a bounded number of rows and preserve proper width three. There are $O(g+i+1)$ variables and rows for $g$ blocks and $i$ inputs. Dense decimal names give $O((g+i+1)\log(g+i+2))$ physical characters. For a circuit given by binary gate indices this is linear in the standard fixed-width circuit-list encoding. No lower bound on the time of a RAM follows: programming an arbitrary SAT computation into this sign orbit gives the original decision problem back as a challenge. The familiar four-row Boolean-gate encoding already occurs in fixed SAT templates; the claim here is its reachability by this restricted sequence from one fixed seed. [Fixed SAT templates and routing](fixed-routing-controls-and-the-unrestricted-sat-clock.md)

The [finite audit](../audits/balanced_programmable_circuit_history.py) checks the local projections and all single-row failures, 1,460 contiguous moves across 36 circuits, and 224 pinned input assignments by independent SAT search. [Lean](../lean/BalancedProgrammableCircuit.lean) checks the storage, pin, equality and gate identities and proves the signed gate projection for arbitrary finite circuits by induction. The full grammar implementation and the matching argument are manuscript proofs.
