# Seven and eight visible parity bits need four and five auxiliary bits

Write $h(n)$ for the least number of auxiliary Boolean variables in a width-at-most-three CNF whose existential projection is even parity on $n$ visible bits. The number of clauses and the number of witnesses of an accepted input are unrestricted. Then $h(7)=4$, $h(8)=5$, and
$$
                 h(n)\ge \lfloor n/2\rfloor+1\qquad(n\ge7).
$$
Both finite lower bounds have hand proofs. Seven uses the behavior at one rejecting input and its immediate neighbors. Eight additionally uses how those neighborhoods fit together. The previously established exact values on three through six bits are $0,1,2,3$. [Five-to-six proof](the-fifth-to-sixth-bit-of-a-ternary-parity-encoding.md)

## A clause that rejects one input

Let a visible input be rejected and let $s$ of the inputs obtained by flipping a single coordinate be accepted. Select any one witness for each of these neighbors. Put their multiplicities on the Boolean cube of the $h$ auxiliary bits. For every vertex $z$ there exists a face through $z$ such that
$$
               \text{total multiplicity on the face}
                      +\text{codimension of the face}\le3.                 \tag{1}
$$
Indeed, take a clause false at the rejected input with witness $z$. Remove repeated literals and tautologies in advance. Fixing the $t$ auxiliary bits that occur in the clause to their values at $z$ gives a codimension-$t$ face. Every neighbor whose selected witness belongs to that face must make the clause true by its one changed visible bit. The clause mentions at most $3-t$ such bits, and the neighbors changed distinct bits.

Extra unused hidden bits may be added when testing an upper budget on $h$. The argument also applies after restricting attention to any chosen set of accepting neighbors.

## Seven neighbors on three hidden bits

Place one unit for each of the seven neighbors on the three-cube, allowing several units at the same vertex. The entire cube has load seven. A face satisfying (1) at an occupied vertex has positive codimension, so has load at most two. If a vertex has weight two, its face must have codimension one and contain no other occupied vertex. Call the coordinate defining this face private to the doubleton. At least four vertices are occupied. Two doubletons cannot have the same private coordinate, since the same side would contain both, and opposite private sides would leave no room for another occupied vertex.

Let $t$ be the number of doubletons. If $t=0$, seven vertices have weight one and one is empty. Every half cube contains at least three units. A face satisfying (1) through an occupied vertex must then be an edge adjoining the empty vertex. The empty vertex has only three neighbors. If $t=1$ or $t=2$, the $7-2t$ singleton vertices lie on the sides opposite all private vertices. That leaves only $2^{3-t}$ positions, fewer than required in either case.

If $t=3$, orient the three private coordinates so that each doubleton is alone on its 1-side. The three doubletons are $100,010,001$ and the singleton is $000$. At $000$ the smallest loads at codimensions $0,1,2,3$ are respectively $7,5,3,1$. None satisfies (1). This exhausts all possibilities. Hence no existential ternary CNF with three auxiliaries has a rejecting input with seven distinct accepting neighbors. Odd words in seven-bit parity give precisely such an input.

## Two equal witnesses can be merged

Consider a distribution of total weight $s>3$ satisfying (1) on the $h$-cube. Suppose a vertex occurs twice. It has weight exactly two and has a private coordinate, by the same load argument. Orient this coordinate so that the doubleton is on side 1, and identify side 0 with an $(h-1)$-cube. Discard the doubleton and add one unit at its projection onto side 0. The new total is $s-1$, and the new distribution still satisfies (1).

To verify this, take any vertex on side 0 and a face witnessing (1) there. If the face ignores the private coordinate, its projected face has the same codimension and no greater load. If the face fixes the private coordinate, the projected codimension decreases by one and the load increases by at most one. This proves the claim even if the projection was already occupied.

Consequently, any four-bit witness distribution for eight accepting neighbors must assign them all **distinct** witnesses. A repeated witness would produce the impossible seven-unit distribution on three bits.

## Gluing the eight neighborhoods

Suppose even parity on eight bits had an encoding with four auxiliaries. Consider any two distinct even inputs at distance two. They have a common odd neighbor, and all eight one-bit neighbors of that odd input are even. If the two inputs admitted a common witness, choose it for both and select arbitrary witnesses for the other six. This contradicts the preceding result. Thus every fixed-witness solution set has minimum distance at least four.

A clause on visible literals alone is tautological or invalid for this encoding, since every assignment on three visible coordinates extends to even parity. After fixing the witness the remaining formula is 2-CNF, whose solutions are closed under coordinatewise majority. For any majority-closed family of $p$-bit words of pairwise distance at least $d\ge1$,
$$
                         |S|\le 2^{\lfloor p/d\rfloor}.
$$
If the family has two or more members, take a nearest pair $a,b$ and let $D$ be their differing positions. For every $c\in S$, the word $\operatorname{maj}(a,b,c)$ agrees with $a$ outside $D$ and with $c$ on $D$. If it were distinct from both $a,b$, it would be closer to $a$ than the nearest-pair distance. Thus only two patterns occur on $D$. Partition on that pattern and erase $D$. Each part remains majority-closed with pairwise distance at least $d$. Induction removes at least $d$ coordinates at each split and proves the bound. The repository also gives an intersection-closure proof after translating one member to zero. [Closed-family distance bound](linear-kernel-for-positive-pairs-in-a-radius-two-edit.md)

Each of the sixteen witness fibers can therefore cover at most four words, for a total of at most 64. Eight-bit parity has 128 even words. This proves $h(8)\ge5$. The ordinary chain of ternary XOR relations attains $h(n)\le n-3$ for $n\ge3$, proving both stated equalities.

The last use of parity is essential to this eight-neighbor argument. An eight-input OR has a ternary encoding with four hidden bits. Place three equality relations and one disequality around a cycle of four hidden bits and write each as two binary clauses. The resulting eight clauses are unsatisfiable together. For each one there is an assignment violating only that clause. To see this, break its edge, solve the three remaining equations, and choose the global complement as needed to select the violation on the broken edge. Adjoin a different positive visible literal to each binary clause. This represents OR, whose all-zero input has eight accepting neighbors.

## Extending the lower bound to longer parity inputs

For $n\ge5$,
$$
                            h(n)\ge h(n-2)+1.
$$
If there is a clause with two visible literals, it has exactly one hidden literal after normalization. Pin both visible literals false, forcing the value of the hidden bit, and substitute all three constants. The projection on the other $n-2$ bits is one of the two parities, which have identical encoding costs by complementing one visible coordinate. This saves one auxiliary. If there is no such clause, every fixed-witness fiber is a subcube cut out by visible units or is empty. A subcube contained in parity contains at most one word, giving $h(n)\ge n-1$. The chain upper bound on $h(n-2)$ then suffices. Iteration from seven and eight proves the stated bound for all $n\ge7$. For nine the bounds give $5\le h(9)\le6$.

The audit checks all 3,432 histograms of seven neighbors on three bits and the 1,716 possible normalized histograms with a designated doubleton for eight on four. It also independently synthesizes arbitrary ternary clauses on seven visible and three hidden bits. Its 1,192 Boolean choices and 44,097 constraints include all 680 ternary clauses with at least one hidden position. Shorter clauses can be padded with both signs of unused variables. A visible-only clause cannot exclude any input of an even-parity encoding. Each even input must have a witness, each odd input must be excluded at every witness, and the all-zero input may choose the all-zero witness by complementation. CaDiCaL produces an LRAT refutation and a separate unit-propagation checker verifies it. The audit tests chain encodings at $(6,3)$ and $(7,4)$. [Reproducible audit](../audits/seven_bit_parity_ternary_encodings.py)

Emdin, Kulikov, Mihajlin and Slezkin prove a general width bound $k\ge n/(h+1)$ for existential CNF encodings of parity. At width three that gives $h\ge\lceil n/3\rceil-1$. Priority of the finite thresholds and the stronger width-three bound above remains unestablished. These theorems measure the size of a parity representation. A RAM can compute parity by XOR. [CNF Encodings of Parity](https://doi.org/10.4230/LIPIcs.MFCS.2022.47)
