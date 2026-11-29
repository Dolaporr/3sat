# Opposite SAT verdicts on the two sides of the same cubic graph

Use each row of a square zero-one matrix as an exactly-one constraint on its three incident variables. Suppose that each column also contains three ones. Transposition exchanges the roles of variables and constraints. Sharing a bit between three checks is the first occurrence count beyond the ordinary matching interpretation in which each shared bit is an edge between two checks. Moore and Robson proved NP-completeness for planar cubic monotone 1-in-3 SAT. [Moore and Robson, *Hard Tiling Problems with Simple Tiles*](https://arxiv.org/abs/math/0003039)

**Theorem.** For every integer \(g\) there is a finite connected simple cubic bipartite graph of girth greater than \(g\) with the following properties. With one shore designated as the variables, its exactly-one instance is unsatisfiable. With the other shore designated as the variables, it has a unique satisfying assignment. The two incidence matrices have rational corank one. Over every commutative ring with identity the two unrestricted affine systems with right-hand side all ones have isomorphic solution sets by an invertible affine change of coordinates. In particular the number of unrestricted solutions agrees over every finite ring. The systems have integer solutions on both shores, and both real relaxations have the uniform solution in the unit cube.

A second family at corank two also survives the degree-two equality test below on both shores.

Each positive exactly-one constraint on three variables can be written as five proper 3-CNF clauses, one for each forbidden bit pattern. The two SAT verdicts therefore also occur in ordinary proper 3-CNF. Within the underlying exactly-one instance every variable occurs three times, and any two supports intersect in at most one variable.

## A base on twelve variables

Number the variables from zero. Let \(A\) have the following row supports in order.

```
(0,6,8)   (1,3,5)   (0,2,10)  (3,7,9)
(1,4,6)   (4,5,7)   (6,10,11) (2,7,8)
(5,8,11)  (1,2,9)   (4,9,10)  (0,3,11)
```

The following vectors satisfy \(Az=0\) and \(A^{\mathsf T}y=0\).

\[
z=(-5,-11,10,7,4,4,7,-8,-2,1,-5,-2),\qquad
y=(1,1,-2,-2,-2,1,1,1,-2,1,1,1).
\]

Row reduction modulo 53 gives rank 11, so the displayed vectors span their respective rational kernels. All their coordinates are 1 modulo 3. Both systems consequently have an integral solution, given respectively by \((\mathbf1-z)/3\) and \((\mathbf1-y)/3\). Every rational solution on the first shore has the form \((\mathbf1+t z)/3\). At \(t=0\) it takes the value \(1/3\), and at every other \(t\) it takes at least three different values. This excludes a Boolean solution. On the second shore the coordinates of \(y\) equal 1 and −2. In \((\mathbf1+t y)/3\), the two values are simultaneously Boolean exactly when \(t=-1\). The support of this solution is \(\{2,3,4,8\}\).

More generally, on a cubic incidence matrix of rational corank one, Boolean feasibility is equivalent to the rational kernel line containing a vector with entries in \(\{-1,2\}\). The correspondence is \(x\mapsto 3x-\mathbf1\). Thus a single oriented kernel vector suffices to distinguish these instances by inspecting coordinate values.

## Increasing girth while preserving both kernel lines

Let \(B\) be the current square incidence matrix on a connected cubic bipartite graph of girth \(h\), with corank one and the stated right and left kernel vectors. Give its edges distinct weights \(w_e=2^i\) for \(0\le i<|E|\). Replace the one in position \(e\) of \(B\) by \(X^{w_e}\), obtaining \(B(X)\).

The determinant of \(B(X)\) is a nonzero integer polynomial. A regular bipartite graph has a perfect matching by Hall's theorem. Different perfect matchings use distinct edge subsets and therefore give different exponents in the determinant expansion. Let \(p\) be any prime greater than \(1+\sum_e w_e\). For every nontrivial complex \(p\)-th root of unity \(\zeta\), the polynomial \(\det B(X)\) has degree strictly less than the degree \(p-1\) of the minimal polynomial of \(\zeta\). Consequently \(B(\zeta)\) is invertible.

Build a graph on \(p\) copies of each vertex. From sheet \(s\) of the row endpoint of edge \(e\), connect to sheet \(s+w_e\bmod p\) of its column endpoint. The incidence matrix acts separately on vectors whose dependence on the sheet is \(\zeta^s\). On that subspace it acts as \(B(\zeta)\), since a shift by \(w_e\) multiplies the sheet dependence by \(\zeta^{w_e}\). These subspaces span by the discrete Fourier basis. Only \(\zeta=1\) contributes a kernel, namely the original right kernel repeated across the sheets. The transpose has the same corank and its repeated original left kernel vector spans its kernel. The vector \(\mathbf1/3\) is still a particular solution on both shores. The integral solutions and Boolean verdicts therefore persist, including uniqueness on the positive shore.

Every simple cycle of the base has nonzero net shift modulo \(p\). Its forward and backward edges are disjoint subsets, so their weights have distinct sums as integers, and the absolute difference is less than \(p\). A nonzero shift generates the additive group of prime order. Traversing such a cycle and then lifting paths from its basepoint reaches every vertex on every sheet, proving connectedness. A simple cycle in the cover projects to a closed walk with no immediate reversal, including at the closing edge. A closed walk of this kind whose length is at most the base girth must be a simple cycle of exactly that girth. A repeated vertex would give a shorter simple cycle by taking a shortest closed subwalk. No base cycle of length \(h\) closes after a single traversal in the cover. The new girth is therefore strictly larger. Repeating this finite construction proves the theorem for each requested \(g\).

## Which tests agree

An integer matrix and its transpose have the same Smith normal form. Integral row and column changes of basis relating them remain invertible over any commutative ring with identity. They identify their kernels over that ring. Translation by the respective integral particular solutions identifies the affine solution sets as well. The incidence graphs on the two orientations are the same uncolored graph and consequently have identical adjacency spectra. For any fixed radius \(r\), choosing girth greater than \(2r+1\) also makes all rooted neighborhoods of either designated type isomorphic to the corresponding colored cubic tree neighborhoods.

These facts defeat a test using only the unrestricted affine solution counts over all finite rings, even accompanied by fixed-radius neighborhoods and the global graph spectrum. A RAM can use the coordinate positions, which a Smith change of basis mixes. A lower bound on the time to distinguish the two presentations by arbitrary processing is still missing. The construction gives no lower bound on the cost of obtaining an oriented kernel vector either. No priority claim is made for the example or its lift.

## Degree two recovers the Boolean verdict at corank one

There is an exact test for every cubic instance of rational corank one using a degree-two lifting of the Boolean equations. Write \(y=3x-\mathbf1\), introduce a vector \(m\) and a symmetric matrix \(M\) of rational unknowns, and ask whether the following linear equations are consistent.

\[
Am=0,\qquad AM=0,\qquad M_{ii}=m_i+2\quad\text{for every }i.
\]

A Boolean solution supplies \(m=y\) and \(M=yy^{\mathsf T}\), since \(y_i^2=y_i+2\) on \(\{-1,2\}\). Conversely let \(z\) generate the kernel. The first equation gives \(m=t z\). All columns of \(M\) lie on the same line, and symmetry gives \(M=s zz^{\mathsf T}\) for some rational \(s\). Thus every coordinate of \(z\) is a root of \(sX^2-tX-2\). This nonzero polynomial has at most two roots. A nonzero kernel vector must take both positive and negative values because each column participates in a positive row sum. With exactly two levels, every row has either two copies of the positive level and one of the negative, or the other way around. Their ratio is therefore −2 or −1/2. Scaling \(z\) produces a vector with coordinates in \(\{-1,2\}\) and hence a satisfying assignment. On the displayed negative orientation the three entries −5, −11 and 10 already violate the quadratic condition.

This test uses products of coordinates in their original positions. The corresponding linear feasibility problem has quadratically many moment entries. Its size gives no lower bound on the instructions a solver needs.

## Both degree-two systems can pass at corank two

There are also opposite-verdict examples at arbitrarily large girth with rational corank two for which the displayed degree-two equalities are feasible on both shores. The following base has 21 variables in the groups \(J,A_0,\ldots,A_3,B_0,\ldots,B_3,U_0,\ldots,U_5,V_0,\ldots,V_5\). Use the ordered edges and colors

```
edge   01 12 02 34 45 35 03 14 25
color   1  0  3  2  1  3  0  3  2
```

Start with the three rows \((J,A_i,B_i)\) for \(0\le i<3\). For each edge \(ab\) of color \(c\), include the row \((B_c,U_a,U_b)\). Repeat the same edge list using rows \((A_c,V_a,V_b)\). The rows and columns all have three entries. Their bipartite graph is connected and has girth six.

For the five variable groups \((J,A,B,U,V)\), give the rows of a two-column matrix \(Z\) the respective values

\[
(1,1),\ (1,-2),\ (-2,1),\ (1,-1/2),\ (-1/2,1).
\]

The coordinates in every constraint sum to zero. The two columns are independent, and rank 19 modulo 53 shows they span the rational kernel. In particular all rational solutions are constant on each of the five variable groups. Calling their last two values \(u,v\), the other three must be \(B=1-2u\), \(A=1-2v\), \(J=2u+2v-1\). Boolean feasibility would force \(u=v=0\), leaving \(J=-1\). These same values give a valid integral solution. The transpose has one Boolean solution. In zero-based row order, with all nine \(U\)-rows before the nine \(V\)-rows, its support is \(\{1,9,10,11,18,19,20\}\). The audit checks uniqueness among the \(\binom{21}{7}\) supports of the required weight.

For the negative orientation take \(m=Z(-2,-2)^{\mathsf T}\) and \(M=ZSZ^{\mathsf T}\), where \(S\) has diagonal zero and off-diagonal entries −1. For each row \((X,Y)\) of \(Z\), the identity \((X-1)(Y-1)=0\) gives \(-2XY=-2X-2Y+2\). This proves \(M_{ii}=m_i+2\). The kernel property supplies the remaining moment equations. The positive orientation obtains its moments directly from its Boolean solution.

The prime-cover proof applies unchanged to any fixed corank. Every nonconstant sheet mode is invertible, hence both affine solution spaces consist entirely of repeated base solutions. Repeating the kernel rows also repeats the displayed moment witnesses. Over all finite rings the two unrestricted affine solution counts still agree by Smith equivalence and the integral solutions.

A simple inequality distinguishes this stronger pair. Any degree-two solution must have \(m=Zt\) and \(M=ZSZ^{\mathsf T}\) for some symmetric rational \(S\), because the columns of \(Z\) form a basis of the kernel. The quadratic \(Q(X,Y)=(X,Y)S(X,Y)^{\mathsf T}-(X,Y)t-2\) vanishes at the five displayed points. Three different points on \(X=1\) force that line to divide \(Q\), and three on \(Y=1\) force the other line to divide it. Its constant term gives \(Q=-2(X-1)(Y-1)\). Thus \(m_J=-4\) is forced. Any relaxation requiring first moments of \(3x_J-1\) to lie in \([-1,2]\) rejects the negative orientation. No conclusion about the cost of enforcing such inequalities on a RAM follows.

The audit enumerates all 4,096 assignments in each base orientation, checks the two integer witnesses and modular rank, and verifies a concrete 13-sheet cover of girth eight by direct elimination on its 156-by-156 incidence matrix. Its moderate voltages provide a separate finite example from the large primes in the existence proof. The audit also verifies the 21-variable moment witnesses and both verdicts. The Lean file checks both verdicts and uniqueness on the transpose of the twelve-variable base. The arbitrary-girth argument above is a mathematical proof on paper. [Audit](../audits/cubic_exact_one_transpose.py) · [Lean](../lean/CubicExactOneTranspose.lean)
