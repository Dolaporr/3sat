# A live accumulator's second bit and the one-error cost of scalar inner product

For \(s\ge1\), suppose that one fixed template recognizes the graph \(z=\sum_{i=1}^s x_i y_i\) over \(\mathbb F_2\). Its clauses are disjunctions of three arbitrary affine Boolean literals in all the ports and any auxiliaries. Every valid point must have one satisfying lift with at most \(h\) even-parity rows. It suffices for soundness that every such low-error satisfying lift has valid ports. Then the minimum clause count is **exactly \(2^s\) for \(h=1\)**, and \(\Theta(h2^{s/h})\) for \(1\le h\le s\). The upper bound satisfies full soundness with no restriction on a lift's errors.

This gives a reusable-state RAM example. Initialize one two-bit accumulator to zero, add \(n\ge2\) independently supplied two-bit words to it modulo four, and observe **only the high bit of the final register**. Its verification graph has exact one-error cost \(2^{\lfloor n/2\rfloor}\). Testing the whole final two-bit word instead adds exactly one clause. The template is free to guess different intermediate states or introduce unrelated variables; no intermediate sum is supplied at the ports. The native computation performs \(n-1\) additions by taking the first word as its initial value. Wider registers give the same example upon restriction to the low two bits. The statements concern a compilation cost on a function that a RAM actually evaluates in linear time.

## The common linear directions at budget one

Write \(F(a)=x\cdot y\) for \(a=(x,y)\), with nondegenerate polar form \(B(a,v)=F(a+v)+F(a)+F(v)\). Let \(L\) be the image in port space of the common homogeneous kernel of the clause-error indicators. At every legal port \(p\) there is a subspace \(W_p\subseteq L\) of codimension at most \(h\) with \(p+W_p\) entirely legal. Indeed, fix a working lift, keep all row parities fixed and keep one true literal fixed on each erroneous row. Projection can only reduce the number of extra independent equations. Also each error support projects into a single coset of \(L\). [General template argument](what-one-word-and-costs-in-a-low-defect-sat-template.md)

Let \(V\) be the projection of \(L\) to the \(2s\) operand coordinates. When \(h=1\), \(V\) is isotropic for \(B\). To see this, first suppose \(L\) contains the vertical vector \((0,1)\). No affine flat of legal ports contains that direction. Since \(\dim L=\dim V+1\), each \(W_p\) has dimension at least \(\dim V\) and projects injectively onto \(V\). The function \(F\) must be affine on the corresponding \(V\)-coset, forcing \(B|_{V\times V}=0\).

Otherwise \(L\) is the graph of a linear functional \(\phi\) on \(V\). At \(p=(a,F(a))\), projection of \(W_p\) gives a subspace of \(V\) of codimension at most one on which
\[
 F(v)+B(a,v)+\phi(v)=0 .
\]
As \(a\) varies the linear term runs through all of \(V^*\), by nondegeneracy. If there were \(e,f\in V\) with \(B(e,f)=1\), we could choose that term so this quadratic takes value one at both \(e\) and \(f\). It then also has value one at \(e+f\). Every subspace of codimension at most one meets their plane nontrivially, a contradiction.

An isotropic \(V\) has \(\dim V\le s\). A coset of \(L\) therefore contains at most \(2^s\) legal ports, one per operand vector in its projection. With no zero-error fiber, the at most \(q\) unit syndromes must cover \(4^s\) points, giving \(q\ge2^s\). If zero errors are attainable, all assignments of that fiber satisfy, so \(L\) has no vertical direction and \(\dim L\le s\). Covering all valid ports with at most \(2^s\) cosets would require every one to be fully legal and \(\dim L=s\). Then translating by any member of \(L\) preserves the whole graph. Its translation stabilizer is trivial: \(F(a+v)+F(a)\) is constant in \(a\) only for \(v=0\). Thus at least \(2^s+1\) low-error syndromes are required when zero is feasible, again giving \(q\ge2^s\).

## Selectors implement the scalar check

Use one selector \(e_v\) per \(v\in\mathbb F_2^s\) subject to the affine identities
\[
 \sum_v e_v=1,\qquad \sum_v e_v v=y .
\]
These identities impose no restriction on the ports. Eliminate \(s+1\) independent selectors, for example those at \(v=0\) and the unit vectors, expressing them affinely in \(y\) and the remaining independent auxiliary bits. For each \(v\), use the single clause with literals
\[
                   (1+z+x\cdot v,\quad 1+z+x\cdot v,\quad 1+e_v).
\]
Its error indicator is \(e_v\). When \(e_v=1\) it enforces \(z=x\cdot v\). Summing this identity over all active selectors gives \(z=x\cdot y\), since their total count is odd. Conversely, for legal ports choose the singleton \(v=y\); the cost is exactly one error. In particular allowing several true selectors cannot lead to false acceptance.

For general \(h\), any affine flat of legal ports has dimension at most \(s\), since its operand projection is injective and isotropic. Consequently \(\dim L\le s+\min(h,q)\) from one tangent \(W_p\), giving
\[
 4^s\le 2^{s+\min(h,q)}\sum_{j=0}^{\min(h,q)}{q\choose j}.
\]
For \(h\le q\), the sum is at most \((e q/h)^h\), so \(q\ge h2^{s/h}/(2e)\). For \(h>q\) the inequality instead gives \(q\ge s/2\); hence \(h>s/2\) and the same lower order holds over the stated range. At \(h=0\) the projection of the zero-error affine system is affine, so it cannot realize this graph. For the upper bound split the \(s\) pairs into \(h\) groups, use a singleton selector group for each subproduct and enforce that the XOR of the \(h\) scalar outputs is \(z\) by substituting for one of them. At most \(h2^{\lceil s/h\rceil}\) affine clauses suffice.

The asymptotic upper bound also has an ordinary proper 3-CNF realization. For a group of \(b\) coordinates compute the subset sums of \(x\cdot v\) for all \(2^b\) masks in Gray order, one XOR update per mask. With selectors as named bits, enforce their total parity and the \(b\) coordinate parities of \(\sum e_v v\) using \(O(2^b+b)\) XOR gates: first compute the parity at every node of the binary prefix tree; the sum of all right-child parities at depth \(j\) is the \(j\)th coordinate. Summed across all depths these calculations have linear cost in the tree size. Copy the repeated first literal to a distinct equal wire, use fresh wires and shared pins for shorter equations, and encode each XOR by its wrong-pattern clauses. All these auxiliary equations have odd clause parity on every consistent assignment. [Proper XOR and pin gadgets](what-one-word-and-costs-in-a-low-defect-sat-template.md)

## Recovering the final native bit

Write the \(i\)th summand as \(a_i+2b_i\). Its contribution to the final high bit, combined over all words, is
\[
    \bigoplus_i b_i\ \oplus\ Q(a),\qquad
    Q(a)=\sum_{i<j}a_i a_j .
\]
Indeed \(\binom{j}{2}\bmod2\) equals the high bit of \(j\bmod4\). The polar matrix of \(Q\) has zeros on the diagonal and ones elsewhere. Its nullspace satisfies \(v_i=\sum_jv_j\) for every \(i\); it is trivial for even \(n\) and the all-ones line for odd \(n\). Hence its rank is \(2s\), where \(s=\lfloor n/2\rfloor\). Successively select pairs with polar pairing one and pass to their simultaneous orthogonal complement. This gives an invertible basis change with \(s\) symplectic pairs and the possible radical coordinate. Subtracting the sum of pairwise products in these coordinates leaves zero polar part, hence a linear functional. Absorb that functional, including any linear radical term, and the \(\bigoplus b_i\) into the visible output bit. The graph is now scalar inner product with independent free coordinates. Pulling affine literals through an invertible affine change preserves both their number and their error count; removing free coordinates costs nothing.

The low output bit of the full checksum is given by the independent linear pin \(z_0+\sum_i a_i=0\). Its one-error cost is exactly \(2^s+1\). For completeness, suppose \(q=2^s\) clauses handled scalar inner product with one pin \(p=0\). On that pinned slab, if zero errors are feasible then the proof above needs at least \(2^s+1\) distinct low-error syndromes. Thus zero and *all* \(q\) unit syndromes occur on the slab, and its affine syndrome image is the full space. On \(p=1\) the image is a translate of the full space and therefore also contains zero, accepting forbidden ports. If zero is infeasible on the pinned slab, all \(q\) unit syndromes must occur there since each coset carries at most \(2^s\) legal points. The image is exactly the odd-weight hyperplane, the affine span of all units. A translate on \(p=1\) containing zero is again impossible. Otherwise every unit \(e_i\) also occurs there, and on each such fiber all three literals of row \(i\) must vanish identically to avoid accepting forbidden ports. The linear parts of every such row annihilate the homogeneous syndrome kernel on the pin-zero slab. Consequently all its contributing pin-zero fibers are fully accepted. Their visible periods must preserve the entire inner-product graph, whose stabilizer is trivial, so they each project to a single legal point, too few to cover \(4^s\). This rules out equality. An extra unary pin clause achieves the bound.

A checksum on this input takes a single pass on a RAM. The scalar graph tradeoff shows how a shared live register can absorb many nonlinear constraints even if only one final answer bit is required from it. The estimate supplies no superlinear elapsed-time bound for deciding arbitrary SAT. [Finite checks](../audits/inner_product_defect_accumulator.py)
