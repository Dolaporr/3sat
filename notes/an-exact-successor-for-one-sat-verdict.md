# An exact successor for one SAT verdict

For any Boolean function $f(X)$ and two fresh input bits $u,v$, define the
override $H(X,u,v)$ to equal $u$ when $v=1$ and $f(X)$ when $v=0$.
Let $M$ count binary ANDs in a circuit over $\mathbb F_2$ with free affine
operations and fanout. Let $D$ be minimum worst-case depth among parity
decision trees with an affine function allowed at each leaf. Then

$$
M(H)=M(f)+1,\qquad D(H)=D(f)+1.
$$

Both equalities hold for every core, including constants. In particular,
iterating $k$ times adds exactly $k$ to each optimum for **one output bit**.
Intermediate gates and parity queries may mix all inputs. The construction
also applies to a core which is the verdict of an ordinary 3-CNF file.

## Eliminating an AND

The identity $H=f+v(u+f)$ gives the upper bound. In any circuit for $H$,
write each AND operand and the output as an affine combination of input bits
and earlier AND outputs. Some AND operand explicitly contains $u$. Otherwise
every AND output is independent of $u$ and the output's coefficient on $u$
is constant, whereas $H(X,1,v)+H(X,0,v)=v$.

Choose the first such AND. Set $v=0$. Its chosen operand becomes $u+B$,
where $B$ uses only $X$, constants and earlier gate outputs independent of
$u$. Substitute $u=B$ throughout the remaining circuit. The chosen AND
becomes zero. The wires computing $B$ are already available, so the
substitution needs no new AND. The result computes $f$ on every $X$.
This proves the matching lower bound, including when the functions
represented by the earlier wires are nonlinear.

## Eliminating an adaptive query

The upper bound uses the query $v$ and on its two branches either returns
$u$ or computes $f$. For the lower bound, simulate a depth-$t$ tree for
$H$ on $v=0$. Until a question explicitly contains $u$, the specialized
questions are affine in $X$. Answer any question forced by earlier answers
for free. If the first question containing $u$ is reached, its value on
$v=0$ is $u+L(X)$. Set $u=L(X)$, take the zero branch for free, and
substitute into subsequent questions and the leaf label. All specialized
forms remain affine and the output is $f(X)$.

Consider instead a reached leaf with no question containing $u$. Its
original path equations involve only $X,v$, so both values of $u$ reach
that leaf for each feasible $X,v$. The $u$-coefficient of the affine leaf
label is constant and must equal $v$ throughout the leaf. The path reaches
$v=0$, hence the equations imply $v=0$. In a consistent affine system
over $\mathbb F_2$, an implied equation is in the span of the path
equations. Deleting the $v$ coordinate therefore drops the rank of their
coefficient matrix by one. At least one specialized query was forced by
earlier answers. The tree for $f$ saves a query on every path, proving
$D(f)\le t-1$.

The core Lean proof checks the shortcut on a full reachable path. If every
next specialized reply could vary while preserving the preceding replies,
ternary XOR of core inputs would realize every path reply pattern. In
particular it would compensate for switching the selector to one and reach
the same leaf. The incompatible data slopes zero and one give the
contradiction. The formalization proves the forced-query and mixed-query
lemmas; the construction of the complete tree and circuit is on paper.
[Lean path proof](../lean/SingleVerdictOverride.lean)

For trees with constant leaf labels, the same simulation and upper bound give
$D_{\rm const}(H)=1+D_{\rm const}(f)$ for a nonconstant $f$. A constant
core instead gives depth two. A single parity query with constant labels can
only compute an affine function, whereas the coefficient of $uv$ is one.

## Encoding the override in ordinary 3-SAT

Start with any fixed-layout width-three CNF template $\Phi_X$ with
externally varied input pins $X$. Introduce one existential bit $z$ and
replace every clause $C$ by $\neg z\vee C$. A resulting four-literal clause
$a\vee b\vee c\vee d$ has the equivalent existential encoding
$(a\vee b\vee t)\wedge(\neg t\vee c\vee d)$ using a private fresh $t$.
Thus $z=0$ is always feasible and $z=1$ is feasible exactly when the
core is satisfiable.

Starting at $y_0=z$, give each layer fresh bits $U_i,V_i$ fixed by unit
clauses to the two external input bits and require $y_i$ to equal $U_i$
when $V_i=1$, else $y_{i-1}$. Each conditional equality uses two
width-three implication clauses, or four clauses per layer. Add the positive
unit clause $y_k$. The last bit is monotone in $z$ for every fixed set of
pins, so existentially choosing $z$ computes precisely the nested
overrides of the true SAT verdict. This uses $O(|\Phi_X|+k)$ clauses, where
$|\Phi_X|$ counts literal occurrences. Signs in unit clauses can occupy
two equal-width DIMACS fields by placing a space or a minus before the same number.
For an original fixed-layout family in which every varying file bit is
affine in $X$, the new file bits are affine in the old and new pins.
This transfers the two lower bounds to algorithms for the **projected
function**. File length in bits also pays for printing variable identifiers.

## What happens on a word RAM

On the abstract input with packed arrays of $u_i,v_i$, inspect words of the
selector array in descending order. If all are zero, evaluate $f(X)$.
Otherwise, within the first nonzero word find the highest set bit by binary
partition in $O(\log w)$ word operations and read its data bit. Padding the
unused selector positions with zero gives worst-case overhead
$O(\lceil k/w\rceil+\log w)$, with $w$-bit comparisons, shifts and
ordinary word access. This is an algorithm for the packed projected input.
It does not assume a native solver is handed the pins extracted from a
general DIMACS file. An exact charge of one per extension in either Boolean
model therefore supplies no such charge for RAM instructions.

The earlier gate-elimination argument adds an independent second output.
Related work treats composition of parity certificates and direct sums for
parity trees. Priority for the scalar identities here is unverified.
[Independent dot product](adding-an-independent-dot-product-to-a-boolean-circuit.md) ·
[O'Donnell, Sun, Tan, Wright and Zhao](https://arxiv.org/abs/1312.2143) ·
[Besselman et al., direct sums for parity decision trees](https://doi.org/10.4230/LIPIcs.CCC.2025.16) ·
[Finite audit](../audits/single_verdict_override.py)
