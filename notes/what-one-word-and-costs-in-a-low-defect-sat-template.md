# The cost of compiling one packed AND into SAT with few parity errors

Let \(x,y,z\) be \(s\)-bit strings. A template receives these three strings and has any number of Boolean auxiliary variables. It accepts when the auxiliaries can satisfy its \(q\) three-literal clauses. We even allow each literal truth value to be an arbitrary affine Boolean function of *all* the visible and auxiliary bits. An error is a clause with even literal parity in a satisfying assignment, so it contains exactly two true literals. Require acceptance precisely when \(z=x\mathbin{\&}y\), and require just **one** satisfying lift with at most \(h\) errors for each valid input. Other lifts are unrestricted.

The minimum number of clauses for \(1\le h\le s\) is
\[
                         \Theta\!\left(h\,4^{s/h}\right).
\]
The upper bound uses ordinary proper 3-CNF with three distinct named variables per clause. The lower bound allows arbitrary affine literals and uses only the decision bit. At \(h=1\) the exact affine-literal minimum is \(2\cdot4^{s-1}\). Each new operand pair quadruples the optimal cost. At \(h=0\) no affine-literal template exists when \(s>0\).

For an \(s\)-bit RAM word the underlying relation can be tested by a word AND and a comparison. With polynomially many clauses in \(s\), some valid triple requires \(\Omega(s/\log(s+2))\) errors in *every* lift. With \(O(s)\) clauses the bound is \(\Omega(s)\). A single native operation can therefore pay a large part of a proposed error-count lower bound. Below we also embed the decision test in ordinary DIMACS at *linear bit length*.

## Why the number of clauses grows exponentially in \(s/h\)

View each clause's literal parity as an affine function of the joint assignment. Let \(K\) be the common kernel of the linear parts of these parities. Let \(L\) be its projection to the \(3s\) visible coordinates. For every fixed set of parity errors, all assignments with that error set form either the empty set or one coset of \(K\). Projecting gives one coset of \(L\), irrespective of how many auxiliary bits there are.

At a valid visible point \(p\), choose a satisfying lift with at most \(h\) errors. In each erroneous clause, fix one of its true literals to its current value. These at most \(h\) linear conditions restrict \(K\) to a subspace whose image \(W_p\) has codimension at most \(h\) inside \(L\). The entire translate \(p+W_p\) is valid. An odd clause stays odd and hence true. An even clause keeps its selected true literal.

There is a short counting proof already sufficient for the asymptotic theorem. Use the three points with constant operand pairs \((0,0),(1,0),(0,1)\) in every coordinate. A translation \((a,b,c)\) in the intersection of their three subspaces must have, coordinatewise,
\[
 c_i=a_i b_i=(1+a_i)b_i=a_i(1+b_i).
\]
So \(a=b=c=0\), and \(\dim L\le 3h\). Each of at most \(\sum_{j\le h}{q\choose j}\) possible error supports contributes at most \(2^{3h}\) visible points. All \(4^s\) valid points must be covered. Lean verifies this counting inequality for arbitrary finite widths and templates, via a direct injection that records the error support and the selected literal values at the three reference points. [Lean counting proof](../upstream-checks/WordAndDefectCounting.lean)

One can improve \(2^{3h}\) to \(2^h\). In one coordinate the four legal triples form the set \(T=\{000,010,100,111\}\) over \(\mathbb F_2\), with coordinates ordered as \(x_i,y_i,z_i\). These four points are affinely independent. Order the \(s\) coordinates. In \(L\), set all earlier triples to zero and let \(E_i\) be the possible values of the next triple. Write \(e_i=\dim E_i\); then \(\sum_i e_i=\dim L\). For a local subspace \(E\), let \(M(E)\) be the maximum number of legal points in any of its cosets. Choose a legal local point in a singleton intersection if one exists; otherwise choose any legal point. Put \(t(E)=0\) in the singleton case, \(1\) otherwise. Any affine flat of legal points through the chosen point in its coset has dimension at most \(t(E)\), since \(T\) contains no affine plane. Also \(M(E)\le 2^{\dim E-t(E)}\):

* A zero-dimensional coset is a singleton. In dimension one a nonzero direction joins at most one pair of legal points, so a singleton intersection exists and \(M\le2\).
* A plane splits the four legal points \(3+1\) or \(2+2\) between its two cosets. These give \((M,t)=(3,0)\) or \((2,1)\).
* In dimension three, \(M=4\) and \(t=1\).

Choose \(p\) coordinatewise as above using the actual \(E_i\). Filter \(W_p\) by zeroing the same earlier triples. Its local dimensions are at most \(t(E_i)\). Consequently \(\sum_i(e_i-t(E_i))\le h\). On any coset of \(L\), fixing an attainable prefix leaves the next triple in one coset of \(E_i\). Hence the number of legal visible strings on a coset is at most \(\prod_i M(E_i)\le 2^h\). We have proved
\[
                 4^s\le 2^h\sum_{j=0}^{\min(h,q)}{q\choose j}.
\]
The local subspace and coset calculation is separately checked in Lean. For \(h\le q\), the binomial sum is at most \((e q/h)^h\), by weighting the binomial expansion at \(h/q\). Thus \(q\ge h4^{s/h}/(2e)\). In all cases the bound with the effective budget \(\min(h,q)\) gives \(4^s\le4^q\), hence \(q\ge s\ge h\). [Local Lean verification](../lean/AndTetrahedronSlices.lean)

## A matching construction with proper clauses

Divide the \(s\) operand pairs into \(h\) nonempty groups of at most \(\lceil s/h\rceil\) pairs. For a group of \(b\) pairs list its \(M=4^b\) valid boundary triples in binary reflected Gray order on the \(2b\) operand bits. Introduce a monotone sequence of bits \(p_0,\dots,p_M\) with endpoints \(0,1\). Implement each implication using the clause
\[
                  \neg p_{j-1}\ \lor\ p_j\ \lor\ c_0
\]
with \(c_0\) a separate pinned zero. There is exactly one switch from zero to one, and this is the only even row in this group. If it occurs at index \(i\in\{1,\ldots,M\}\), any desired output column \(f\) of the table is read out as
\[
 f(M)\ \mathbin{\oplus}
       \bigoplus_{\{j:\ 1\le j<M,\ f(j)\ne f(j+1)\}}p_j .
\]
Indeed \(p_j=1\) exactly for \(j\ge i\), so the changes telescope. Apply this formula to each of the \(3b\) visible columns, enforcing equality to the external port. Across all columns there are at most \(2(M-1)\) changes. A Gray step changes one operand bit and at most its corresponding product bit. The readout therefore needs \(O(M+b)\) ternary XOR equations, using fresh partial sums. Enforce each ternary equation by the four proper clauses excluding its four wrong-parity rows. On a solution all four clauses have odd literal parity, since the solution differs in an odd number of coordinates from each forbidden row.

A constant number of shared pins suffice. For four distinct bits impose a prescribed parity on each of the four triples that omit one bit. The resulting linear map is invertible: differences with all four triple sums zero have all four coordinates equal, and their common bit has triple sum equal to itself. Thus any desired constant vector can be pinned with only odd rows, including distinct zero bits for padding unary and binary equations. All input and output ports can be ordinary named variables. The total number of clauses is \(O(h\,4^{s/h})\); each valid port setting has a satisfying lift, and every satisfying lift has exactly \(h\) even rows. Order encoding for finite-domain variables is classical. Here the single switch accounts for one error and the Gray order pays for the entire readout. [Finite construction and tests](../audits/word_and_sparse_parity_templates.py) · [Tamura on order encoding](https://tamura70.gitlab.io/papers/pdf/owvv11slide.pdf)

## Exact exhaustion with one error

For \(s\ge1\) and **one** permitted error, the exact minimum in the affine-literal model is
\[
                         q_{\min}(s,1)=2\cdot4^{s-1}.
\]
Thus the first sizes are \(2,8,32,128\), and the minimum at \(s+1\) is exactly four times the minimum at \(s\), even if the next template is redesigned from scratch. For integer \(C\ge1\), the first positive width beyond \(C\) clauses is \(\lfloor\log_4(2C)\rfloor+1\). The templates in this exact result charge one clause for the OR of three affine forms and allow constants. Expanding those forms into ordinary proper clauses gives the preceding asymptotic upper bound.

**Lower bound.** If there is no assignment with all rows odd, only the \(q\) singleton error supports can occur at budget one. The sharper coset bound gives \(4^s\le2q\). If the all-odd system is feasible, its whole solution space satisfies every clause. Its visible image is a full coset of \(L\) contained in the AND graph. The projection of \(L\) on each coordinate triple is therefore at most one-dimensional. Where a projection is a line, choose a legal local point whose translate by its nonzero direction is illegal. Such a point exists because a given nonzero difference joins at most one pair in the tetrahedron. At the product of these chosen points the tangent \(W_p\) must be zero: all of its coordinate projections vanish. Thus \(\dim L\le1\).

If \(L=0\), at least \(4^s\) separate cosets are required. If \(L\) is a line, take any nonzero coordinate of its generator. At most half the legal points can have a legal partner under that translation. Every pair shares a coset, so the graph meets at least \(3\cdot4^{s-1}\) cosets. In either case \(q+1\ge3\cdot4^{s-1}\), and hence \(q\ge2\cdot4^{s-1}\) also in this case. The argument still works if soundness is required only for lifts with at most one error.

**Exact construction.** Call the first coordinate \((a,b,c)\). Take two monotone chains, each with \(M=4^{s-1}\) links. The two endpoint pairs, in start/end order, are
\[
   (c,\ c\oplus1\oplus a),\qquad
   (c\oplus b,\ c\oplus b\oplus a).
\]
When \(a=0\), only chain zero has opposite endpoints, and it is feasible exactly when \(c=0\). When \(a=1\), only chain one has opposite endpoints, and it is feasible exactly when \(c=b\). Thus the endpoints permit both chains to be monotone exactly when \(c=ab\). On any such input one chain is constant, and the other has exactly one upward switch. Each link is the clause \((\neg p_{j-1}\lor p_j\lor0)\), and the unique switch is the only even row.

Give both chains the same index of all \(4^{s-1}\) legal triples on the remaining coordinates. Impose, for each remaining visible bit, the affine equality saying that it is the XOR of \(p_{j-1}\oplus p_j\) over the links, in either chain, whose index has that bit set. There is exactly one switching link, so the rest of the visible word has precisely its index's value. Conversely, every legal input supplies a unique choice of both chains.

Those affine equalities can be removed without adding any counted clauses. Regard them, together with the endpoint definitions, as an affine system on the visible and internal bits. Its projection onto the visible bits contains the legal graph. That graph affinely spans the ambient space: one legal tetrahedron spans three bits, and changing just one coordinate at a time spans the full product. An affine projection containing it is surjective. Solve the affine system once, expressing the internal bits as affine functions of the visible bits and independent free auxiliary bits. Substitute those forms into the \(2M\) link clauses. This parametrizes exactly the same joint affine solutions; the monotonicity clauses enforce soundness even for witnesses of *unlimited* defect. The audit constructs the actual substituted masks and checks every auxiliary completion at \(s=1,2\). [Construction and signed-file audit](../audits/word_and_sparse_parity_templates.py) · [Formal chain and endpoint identities](../lean/OneDefectAndBanks.lean)

## Decision-only consequence for ordinary SAT files

Use just three occurring DIMACS variables, pinned to \(000\) by seven fixed proper clauses excluding every other assignment. For each visible input triple \((x_i,y_i,z_i)\) emit four more proper rows, one for each illegal triple \(a\). At position \(j\) use the positive literal on variable \(j\) if the data bit equals \(a_j\), and the negative literal otherwise. Under the pin, that clause is true precisely when the data triple differs from \(a\). The entire file is SAT exactly when \(z=x\mathbin{\&}y\). Every positive file has one model, always the same \(000\).

Pad a positive literal to the width of a negative literal using one leading space. In the comparative sign position the ASCII byte is either a space or a minus, and each bit of the byte is an affine function of one input bit. The header counts \(4s+7\) clauses and stays fixed at that width. Consequently this is an affine map from \(3s\) data bits into **all bits of the ordinary file**, of length \(N_s=\Theta(s)\). At these lengths, any fixed affine-literal template accepting exactly satisfiable files and giving every positive file some lift with at most \(h\) errors must obey the same counting inequality. In particular \(q=O(N_s)\) forces \(h=\Omega(N_s)\) and \(q=N_s^{O(1)}\) forces \(h=\Omega(N_s/\log N_s)\). These assertions use only the verdict of the encoded SAT input. The original witness contains no variable information about \(x,y,z\). The audit checks all 584 possible files through \(s=3\), including the affine difference on every input-bit edge.

The native decision cost on these files is exactly \(\Theta(N_s/w)\) in the worst case, for word width \(w=\Theta(\log N_s)\). Here is a single globally correct SAT program attaining that clock. Parse the short header, check its count against the byte length, and expect a body of fixed-width rows of the three signed names in order. The audit prints eleven bytes per row. Tabulate every string of \(B=88\lfloor\log_2 N_s/176\rfloor\) bits, recording whether it consists of correctly formatted rows and the eight-bit mask of assignments satisfying all of them. For sufficiently large lengths \(B=\Theta(w)\); decrease the constant in \(B\) if needed to fit one word. Uniform table construction by direct evaluation costs \(O(2^B B)=o(N_s/w)\). Extract each successive chunk from at most two packed words, intersect its mask, and evaluate the final partial chunk directly. Accept precisely when the mask is nonempty. On unrecognized syntax or header use a complete SAT fallback. The fast path checks the syntax before accepting or rejecting. This program decides every file in the family within the claimed clock, including all negative files.

Conversely, on each positive file every independent triple's output bit can be flipped to produce a negative file of the same length. Only bytes of its own four-row block change. Every correct program must read input covering one of those differences for each of the \(s\) disjoint blocks on that same positive execution, by determinism. A word intersects \(O(w)\) such blocks, so the execution costs \(\Omega(s/w)=\Omega(N_s/w)\). This gives a matching native clock on the very files exhibiting the exponential one-error induction.

The same obstruction survives attaching an arbitrary 3-SAT core. Take a canonical DIMACS file \(H\) with declared variable bound at least four and occurring names at least four. Prefix its body by the pinned rows above on names one through three. Give the combined file a comment specifying \(s\) and a header with the combined clause count. Call the resulting file \(J(H,x,y,z)\). Its verdict is
\[
                 \operatorname{SAT}(J)=\operatorname{SAT}(H)\land[z=x\mathbin{\&}y].
\]
For every fixed satisfiable \(H\) the affine-template lower bound persists, since the new header, comment and suffix are constant as the visible triples vary. Allowing \(H\) to vary gives an NP-hard family, already by fixing one valid operand triple and renaming the variables of an arbitrary 3-SAT formula away from the three reserved names.

Every correct solver \(P\) has a globally correct wrapper spending \(O(N/w)\) steps on the added structure and making at most one call to \(P\) on the original \(H\), for combined bit length \(N\). Recognize the comment and header, validate the fixed-width prefix and compute its eight-bit assignment mask in packed chunks. For the suffix, the condition that no literal uses a reserved name is regular on the canonical decimal syntax. A fixed finite automaton reads it in \(O(N/w)\) time by tabulating chunk transitions for every starting state, with the same construction cost as above. For a recognized positive prefix copy the suffix in packed words and reconstruct its header by subtracting the checked prefix row count. Hand the resulting file to \(P\), which checks the remaining syntax and count. A negative prefix suffices to reject. Use a complete fallback outside the recognized format. Canonical encodings can be chosen without leading zeros in header counts or literal names. The core call here means an invocation at its own input length and word width. If one RAM fixes word width at the combined length, each core instruction can be simulated with bounded overhead by masking to the smaller width, and its packed input can be repacked in \(O(N/w)\) time. Indeed for core length \(n\le N\), \(n/\log(n+2)=O(N/\log(N+2))\). This explicitly locates all possible superlinear work from this construction in the call on the core. Repeating the independent extension can grow the encoding cost exponentially while adding only a scan to any given core solver.

## An ordinary SAT family with maximum scalar encoding cost

Pin the only variable \(u\) to false with the unit clause \(\neg u\). For a data bit \(t\), write \(L(t)=u\) for \(t=0\) and \(L(t)=\neg u\) for \(t=1\). Under the pin this literal evaluates to \(t\). Given data \(x_1,\ldots,x_a\) and a proposed bit \(y\), print one long clause
\[
            L(y)\lor L(x_1)\lor\cdots\lor L(x_a)
\]
and the \(a\) binary clauses \(L(1-y)\lor L(1-x_i)\). The file is SAT exactly when \(y=[x=0]\). The header, length and occurrence positions are fixed at each width, and each padded sign byte is affine in a single data bit. This family of length \(N=\Theta(a)\) therefore attains on its free inputs the *largest possible* one-error cost of verifying the output of any \(a\)-bit Boolean function, \(2^{a-1}\). This construction uses an unbounded-width clause; the preceding three-variable construction uses proper 3-CNF throughout.

A correct RAM handles all files of this one-variable form in one packed scan. Tabulate chunks for a finite automaton validating the body and evaluating both assignments, tracking the truth of the clause currently open. Each transition also reports the number of completed clauses. Accumulate this count and check it against the header. Use a complete fallback if the format check fails. On \(y=1,x=0\) flipping any one data bit makes SAT false. The changed bytes belong to disjoint sets for different bits, since the sign positions in both occurrences are distinct. Each word can touch only \(O(w)\) such sets, giving the matching \(\Omega(N/w)\) native cost. [Scalar maximum, zero comparison and table lookup](one-parity-defect-for-a-random-access-lookup.md)

## The exact one-error cost of verifying a word addition


On \(w\)-bit ports \(a,b,d\) the relation \(d=a+b\pmod{2^w}\) requires exactly \(2\cdot4^{w-2}+1\) affine-literal clauses at error budget one for \(w\ge2\). At \(w=1\) it takes a single affine check. To see the extra clause, first write \(c_i=a_i\oplus b_i\oplus d_i\). The change of coordinates
\[
 X_i=a_i\oplus c_i,\quad Y_i=b_i\oplus c_i,\quad Z_i=c_{i+1}\oplus c_i
 \qquad(0\le i<w-1)
\]
retains \(c_0\) and the two high operand bits. It is invertible on all triples of words. Recover the carries successively from \(c_0,Z\), then the operands, then \(d\). The carry recurrence makes the legal triples precisely \(G_{w-1}\) times two free bits and the pin \(c_0=0\). This is the graph equivalence of Schulte-Geers. Adding the clause \((1\oplus c_0,0,0)\) to the one-error AND template proves the upper bound. This coordinate change verifies a supplied sum. [Schulte-Geers, Theorem 1](https://doi.org/10.1007/s10623-012-9668-4) · [Forward addition with affine inputs](native-addition-and-independent-bit-products.md)

For the lower bound fix the two free bits. Write \(s=w-1\), call the pin \(p\), and suppose \(q=2\cdot4^{s-1}\) rows suffice. On the slab \(p=0\) the template attains the optimum for \(G_s\). If the zero-error syndrome is attainable on this slab, the one-error lower proof gave \(q+1\ge3\cdot4^{s-1}\), which excludes \(s\ge2\). At \(s=1\), at least three occupied cosets must be served, so all of \(0,e_1,e_2\) occur in the syndrome image. That image is all of \(\mathbb F_2^2\). The image on \(p=1\) is its translate and would contain the zero syndrome, an accepting lift on an illegal input.

If the zero syndrome is absent on \(p=0\), every one of the \(q\) singleton syndromes must be realized there, since each covers at most two graph points. Their affine hull is the odd-weight hyperplane, so this is the entire image on the slab. Its translate on \(p=1\) must also be the odd-weight hyperplane, since the even one would contain zero. Fix any row \(j\). On the entire \(p=1\) fiber of singleton syndrome \(e_j\), every literal in row \(j\) must vanish. Otherwise all rows would be satisfied with just one error on an illegal input. Consequently each literal of row \(j\) is constant along the common homogeneous kernel of the syndrome map restricted to a slab. This holds for every row. Each successful singleton fiber on \(p=0\) is therefore accepted in full, and the union of their visible projections is all of \(G_s\). The projection of the slab kernel acts on that union by translations. The only translation preserving \(G_s\) is zero, since in any nonzero coordinate it cannot preserve the tetrahedron. Hence each singleton covers only one visible point, contradicting \(q<4^s\). This proves the extra pin costs one clause even under low-error-only soundness.

## Adaptive affine preprocessing

Suppose an encoder may first ask at most \(b\le s\) affine parity questions about the visible input. At each reachable leaf it selects a template with at most \(q\) clauses and the same low-defect guarantee on valid inputs in that leaf. Then
\[
                  4^{s-b}\le 2^h\sum_{j\le h}{q\choose j}.
\]
Fix a leaf reached at a legal point \(p\). Its transcript fixes the values of at most \(b\) linear forms, collected in a linear map \(D\) after removing constant terms. Starting from no reserved coordinates, look for an unreserved coordinate where moving its local point \(p_i\) to another legal point produces a \(D\)-image outside the span already collected. Reserve that coordinate and retain the corresponding image. At most \(b\) coordinates are reserved, and their images are independent. When the process stops, every change in any remaining coordinate maps to that span: the differences from a legal vertex to the other three legal vertices span all three bits. Vary all unreserved triples arbitrarily. Compensate their \(D\)-image by making the selected legal moves on reserved coordinates with the necessary basis coefficients. Those coefficients are affine functions of the free triples. This is an affine substitution staying on the same transcript leaf, and the reserved triples always remain legal. The restricted template therefore recognizes an unrestricted product of at least \(s-b\) AND relations. Apply the previous inequality. If \(b=s\) the displayed inequality is automatic for a reached positive leaf.

At zero errors at least \(s\) such preprocessing bits are necessary. Querying the \(s\) bits of one operand suffices: the remaining graph is then specified by affine equalities, encodable using only odd rows at every solution. A RAM with ordinary word operations can instead inspect an operand a word at a time. Passing from a lower bound on this bit transcript to arbitrary native elapsed time loses exactly the distinction the sought SAT proof must capture.

## Randomized one-sided encoders still need a large output

The decision-only obstruction survives a source-independent random choice of template. Require that on every random tape a low-error witness is sound: it can exist only on valid inputs. Suppose each valid input has a low-error witness with probability at least a fixed \(\alpha>0\). The successful templates can differ across inputs and need not cover all \(4^s\) legal points at once. By averaging, one template covers at least \(\alpha4^s\) points. At any covered point, the earlier tangent argument gives \(\dim L-h\le s\), since the projection of a flat of legal triples into each coordinate fits in an affine line. This argument needs soundness only for the low-error assignments: the entire chosen translate keeps its error support. It now suffices to bound each projected coset by \(2^{s+h}\) points. Thus
\[
 \alpha\,2^s\le 2^h\sum_{j\le h}{q\choose j}.
\]
For an encoder first asking at most \(b\) adaptive affine questions, fix both its random tape and a leaf covering at least \(\alpha4^s/2^b\) legal points. Intersect its homogeneous parity kernel with the kernel of the leaf tests before projecting. The same proof gives \(\alpha\,2^s\le 2^{b+h}\sum_{j\le h}{q\choose j}\). These inequalities do not charge the CPU time of nonlinear preprocessing; such preprocessing is outside their hypotheses.

For example, suppose a reduction claims to put arbitrary \(n\)-bit SAT files inside the error budget \(h=O(\sqrt{m\log m})\) on a wiring with \(m\) slots and \(q=O(m)\) clauses. If the wiring is chosen independently of the file, every resulting literal is affine in the file bits and auxiliaries, and soundness/completeness hold as above, then at the pinned-file lengths
\[
 n=O\!\left(\sqrt{m\log m}\log(m+2)\right),\qquad
 m=\Omega\!\left(\frac{n^2}{(\log n)^3}\right).
\]
For the second assertion take \(m\le n^2\) without loss, substitute \(\log m=O(\log n)\), and square. In the canonical matching layout the encoded target has \(\Theta(m\log m)\) bits, hence at least \(\Omega(n^2/(\log n)^2)\) bits. This also follows by squaring \(n=O(\sqrt{m\log m}\log m)\) before rearranging. The bound persists for \(b=o(n)\). It imposes a size cost on a plain decision reduction even when positive files all have the same original model. A reduction that selects a wiring nonlinearly from the file, or allows two-sided errors on the encoded predicate, needs separate analysis. [Repair clock at this error budget](weighted-repair-of-adversarial-parity-witnesses.md)

## Paying for nonlinear instructions directly

Give the template an extra straight-line computation on its visible and existential bits. Allow free affine forms and \(r\) scalar AND gates, each taking two affine forms of the inputs, auxiliaries and earlier gate outputs. The template's literal bits can depend affinely on the final collection of all wires. Any sound template with the promised coverage satisfies
\[
                 2^s\le 2^{r+h}\sum_{j=0}^{\min(h,q)}{q\choose j}.
\]
Guess the value of the first operand at every AND gate. For each of the at most \(2^r\) guesses the computation becomes affine in all original bits. Enforce the guessed operand equalities as an affine system, retaining only jointly realizable guesses. On each such branch take the common homogeneous kernel of these equations and the row parities. At one covered point, fixing at most \(h\) true literals in the erroneous rows gives a flat inside the legal graph as in the partial-coverage argument above. Its dimension is at most \(s\), so the projected kernel has dimension at most \(s+h\). Each attainable error support contributes at most \(2^{s+h}\) valid points per branch. Cover all \(4^s\) points. Guessing operand bits works even if the operands depend on the existential witness.

At zero errors, precisely \(s\) scalar products are necessary and sufficient. Compute each product \(x_i y_i\) and use one clause with literal truths \((1\oplus z_i\oplus x_i y_i,0,0)\). Every satisfied clause then has odd parity. With \(w\)-bit packed ANDs in the same straight-line model, the exact minimum is \(\lceil s/w\rceil\), since each instruction supplies at most \(w\) scalar gates and the disjoint products can be packed. The Lean theorem permits even simultaneous gate equations, with existential auxiliaries and an affine final check. [Formal zero-error gate lower bound](../upstream-checks/AndFlatBranchCover.lean)

## Verification and related models

A stronger calculation charges simultaneous nonlinear equations and counts the full triple of wire values at each gate. With \(r<s\) such equations the exact one-error minimum is \(2\cdot4^{s-r-1}\). The counting file below proves the mixed bound with the three-reference factor. [Sharp mixed tradeoff](scalar-products-and-parity-defects.md) · [Exact two-error bound at even residual widths](two-parity-defects-for-independent-and-gates.md)

Lean checks the three-reference counting inequality in Mathlib with Lean 4.33.1. From the pinned Mathlib checkout, run `lake env lean /absolute/path/to/3sat/upstream-checks/WordAndDefectCounting.lean`. The sharper local subspace calculation and chain identities use core Lean 4.19.0. The sharper global inequality, the exact optimum, and the extensions to preprocessing and RAM operations have written proofs. The audit separately checks the generated affine clauses and ordinary file bytes. Riazanov, Sofronova and Sokolov study lower bounds for a circuit class containing disjunctions of parity conjunctions. Their size parameter and our budget for even clauses on one existential witness are different. Priority for this clause-versus-error tradeoff remains unestablished. [Pin and build environment](../upstream-checks/lumina-rank-two/check.sh) · [Lower Bounds Beyond DNF of Parities](https://doi.org/10.4230/LIPIcs.ITCS.2026.112)

## Several independent pins and a batch of native additions

For \(s\ge1\) let \(Q=2\cdot4^{s-1}\). Adding \(r\ge0\) independent visible zero pins to the graph \(T^s\) raises its exact one-error affine-clause cost from \(Q\) to **\(Q+r\)**. Arbitrarily many extra free coordinates leave this cost unchanged: fix those coordinates for the lower bound and ignore them for the upper bound. The \(r\) additional unary affine clauses in the upper bound have one true literal when their respective pins are zero. The lower bound only requires soundness of accepting assignments of defect at most one.

Write \(P\) for the linear map from all visible and auxiliary coordinates to the \(r\) pin bits. It is onto. Write \(S\) for the affine map to the \(q\) clause-error indicators, \(M\) for its linear part, and \(K=\ker M\). Let \(d=\operatorname{rank}M\), \(d_0=\operatorname{rank}(M|_{\ker P})\), and \(b=\dim P(K)\). Then
\[
 d_0=d-r+b .
\]
Indeed \(M\) induces a surjection from the full domain onto \(\mathrm{im}(M)/M(\ker P)\) with kernel \(\ker P+K\). The quotient dimension is the codimension of \(P(K)\) inside the \(r\)-dimensional pin space. Also \(b\le1\). At any positive point take a lift with at most one error and fix one true literal of that row, if present. A subspace of \(K\) of codimension at most one then preserves acceptance and the error support. Its translations must leave every pin at zero.

If the full syndrome image contains zero, every point of the all-odd fiber satisfies, so the entire fiber is pinned to zero and \(b=0\). On the pin-zero slab the all-odd argument above shows that at least \(3\cdot4^{s-1}\) distinct low-error syndromes are needed: the kernel projects to a line or a point and its cosets must cover \(T^s\). Besides zero, these syndromes are distinct unit vectors, which are linearly independent. Hence \(d_0\ge3\cdot4^{s-1}-1\ge Q\), and \(q\ge d=d_0+r\ge Q+r\).

If the full image avoids zero, it is a proper affine subspace, so \(d\le q-1\). On the pin-zero slab at least \(Q\) distinct unit syndromes must contribute, since a projected syndrome fiber meets at most two legal points by the sharp coset bound. Those unit vectors are affinely independent, giving \(d_0\ge Q-1\). For \(b=0\) this yields \(q\ge d+1\ge Q+r\).

It remains to handle \(b=1\) in the zero-avoiding case. Choose a nonzero \(\eta\in P(K)\). For each unit \(e_i\) contributing a positive witness on the pin-zero slab, there is also a nonempty fiber with \(S=e_i\) and \(P=\eta\): translate a positive lift by a member of \(K\) with pin component \(\eta\). Every row except \(i\) is odd throughout the latter fiber. All three literals of row \(i\) must therefore vanish identically on it, since acceptance there would give an invalid nonzero pin at defect one. Their linear parts annihilate \(K_0=K\cap\ker P\). Back on the pin-zero slab the entire contributing fiber is consequently accepted, because all three literals of its exceptional row are constant there. The projection of \(K_0\) to the \(3s\) AND coordinates must translate every point of \(T^s\) within \(T^s\): every legal point has some such lift. The translation stabilizer of \(T^s\) is trivial because the four affinely independent points of \(T\) have six distinct pair differences. Each contributing fiber thus gives a single legal point, requiring \(4^s=2Q\) distinct unit vectors. Now \(d_0\ge2Q-1\), and \(q\ge d+1=d_0+r\ge Q+r\).

In particular consider \(r\) separate proposed \(w\)-bit modular additions, all operands and proposed sums being visible, with \(w\ge2\) and \(r\ge1\). Apply the invertible linear carry change on each triple of words separately. Their joint verification relation is \(T^{r(w-1)}\) with \(r\) independent zero pins and \(2r\) free upper operand bits. Its exact one-error cost is
\[
 2\cdot4^{\,r(w-1)-1}+r .
\]
The verifier template can share its auxiliary variables across all the additions. The formula prices verification of independently specified words. Outputs reused as later operands impose additional equalities in these coordinates, and this direct-product lower bound need not survive those restrictions.
