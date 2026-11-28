# Every binary neighbor-insertion rule has a regular descendant language

Fix any relation $R\subseteq\{0,1\}^3$. In one step insert $x$ between any two consecutive bits $i,j$ whenever $(i,x,j)\in R$. Both the gap and the inserted bit may be chosen adversarially. For each of the 256 relations and each fixed seed, the set of all descendants is regular. The expressions below give a deterministic linear-time recognizer on a one-tape machine and an $O(n/\log n)$-step recognizer for packed input on the standard logarithmic-word RAM. The result includes all binary gates $x=f(i,j)$.

## Four edge languages

Read a bit string by its first bit and its directed edges. Write $a=00$, $b=11$, $c=01$ and $d=10$. Let $A,B,C,D$ be the respective languages of edge words descended from one such edge. The three-bit permissions are

| Initial edge | Insert 0 | Insert 1 |
|---|---|---|
| $a$ | $\alpha$ | $\beta$ |
| $b$ | $\delta$ | $\gamma$ |
| $c$ | $s$ | $t$ |
| $d$ | $v$ | $u$ |

An insertion subdivides one edge. After the first insertion its two new edges evolve independently because the middle vertex remains present. Consequently the alternatives at $A$ are $a$, $AA$ if $\alpha$, and $CD$ if $\beta$. The alternatives at $B$ are $b$, $BB$ if $\gamma$, and $DC$ if $\delta$. At $C$ the recursive alternatives are $AC$ if $s$ and $CB$ if $t$. At $D$ they are $BD$ if $u$ and $DA$ if $v$. Each crossing derivation has exactly one continuing crossing edge until it stops at the terminal $c$ or $d$.

Put $P=A^*$, $Q=B^*$, and write $P_e=P$ for a true permission $e$, $P_e=\{\epsilon\}$ otherwise, with the same convention for $Q_e$. Following the continuing crossing gives the exact identities

$$ C=P_s c Q_t,\qquad D=Q_u d P_v. $$

Conversely, any finite sequence of side words in those products can be attached to the continuing crossing in the required order and then developed independently.

## Eliminating the recursion

Write $h=t\lor u$ and $k=s\lor v$. The two closure languages are

| Condition | $P$ | Condition | $Q$ |
|---|---|---|---|
| $\neg\beta$ | $a^*$ | $\neg\delta$ | $b^*$ |
| $\beta\land\neg h$ | $(a\mid cd)^*$ | $\delta\land\neg k$ | $(b\mid dc)^*$ |
| $\beta\land h$ | $(a\mid cb^*d)^*$ | $\delta\land k$ | $(b\mid da^*c)^*$ |

For $P$, turning off $\beta$ permits only the terminal $a$ and possibly its iterated concatenation. With $\beta$ on, expanding a loop by crossing gives $P_s c Q_h d P_v$, since two adjacent copies of $Q=B^*$ concatenate to $Q$. If $h$ is off this introduces only the atom $cd$ between sequences of previously generated $A$ words. Induction on the derivation therefore bounds every word of $P$ by $(a\mid cd)^*$. Both atoms are realized, and $P$ is closed under concatenation.

If $h$ is on, $Q$ contains every $b^j$ by its definition and the always available terminal $b$. Thus $A$ contains the first-return excursion $cb^j d$ for every $j\ge0$. It also contains $a$. Every walk from zero back to zero splits at its visits to zero into exactly those kinds of pieces. Every word in $P$ is such a walk by its endpoint types, and conversely all such walks lie in $P$ by concatenation. Interchanging zero and one proves the column for $Q$.

If $\alpha$ is on, $A$ consists of all nonempty words of $P$ because the production $A\to AA$ realizes every nonempty concatenation. If $\alpha$ is off, then

$$ A=\{a\}\ \cup\ \bigl(P_s c Q_h d P_v\quad\text{if }\beta\bigr), $$

where a disabled alternative contributes the empty language. Likewise $B=Q\setminus\{\epsilon\}$ when $\gamma$ is on, and otherwise

$$ B=\{b\}\ \cup\ \bigl(Q_u d P_k c Q_t\quad\text{if }\delta\bigr). $$

Together with the crossing identities, these are regular expressions for all four descendant languages. For XOR, for example, the equal-zero seed generates only all-zero strings. From unlike endpoints it generates exactly the strings without consecutive zeros. From two ones it generates $11$ itself and all strings with those endpoints, at least one zero, and no consecutive zeros. Complementing bits gives XNOR.

## Recognition and the scope of the induction

The edge words replacing the original edges of an arbitrary fixed seed concatenate in seed order. The original vertices persist, so every reachable file decomposes this way; conversely one can interleave the chosen derivations in their disjoint gaps. This proves regularity for every fixed seed and, by regular substitution on edge words with the initial bit retained, for every regular set of seeds. A zero- or one-bit seed is already terminal. When a length-$m$ seed is supplied together with a length-$n$ candidate, concatenate constant-size nondeterministic automata for its successive edges and simulate in $O(mn)$ time and $O(m)$ space. For a fixed seed, one DFA scan suffices. On a packed RAM, tabulate its transitions on blocks of $\lfloor(\log_2 n)/2\rfloor$ bits. The table takes $O(\sqrt n\log n)$ work by direct simulation, which is eventually below the scan's $O(n/\log n)$ cost.

A successful recognition can also return an insertion history in $O(n)$ word operations for a fixed seed. Retain predecessor choices in a fixed automaton for the displayed regular expressions to recover a parse. In a $P$ star, the factors are either original loops or the explicit excursions from the proof. Each excursion $cb^j d$ is one $a$ split into crossing edges with $j$ original $b$ loops attached on a permitted side. For $Q$ use the symmetric construction. When $A=P$ on nonempty words, concatenate its factors with the $A\to AA$ rule; in the other cases side factors attach along their continuing crossing. This yields the subdivision tree with one internal node per inserted bit. All factors and attachments can be emitted in time proportional to their terminal lengths. Traverse each tree parent first, completing its left subtree before its right. At a node spanning final vertex positions $i$ to $j$, the current left endpoint already has rank $i$. Emit the gap after that endpoint and the split bit. Completing the left subtree moves the new middle vertex to its final rank before the right subtree starts. Original seed gaps may be processed from left to right with the same invariant. This produces current-string gap ranks directly.

In particular, if a proposed SAT induction produces a family consisting of entire descendant languages of finitely many verdict-labeled seeds and these labels are sound on all their descendants, one scan determines the verdict on that family. Additional global filters on which steps may be taken can change the language. For example, starting with $00$, permit insertion of a zero anywhere on the first, third and subsequent odd steps and insertion of a one anywhere on the even steps. The interior can then be any bit string with equally many zeros and ones or with one additional zero. Intersecting the even-length interiors with $0^*1^*$ gives the nonregular language $\{0^j1^j:j\ge0\}$. This time-dependent rule falls outside the fixed relation theorem.

Lean 4.19 verifies the equations for both loop stars and both crossing languages, the duplication and nonduplication cases for an individual loop, and all three rows in the closure table. It also identifies each concrete bit insertion with its edge split and proves that chronological rewrites in arbitrary gaps are exactly subdivision trees for one edge and concatenated subdivision forests for a seed. Its theorem `binary_orbit_regular` produces an existentially quantified ordinary regular expression, over the directed-edge encoding, matching exactly the chronological descendants of any fixed seed and any binary permission table. The file uses the core `Std` library. The running-time bounds and the construction of ranked insertion histories above are mathematical arguments. [Lean development](../lean/BinaryNeighborInsertion.lean)

The calculation independently checks all 256 relations on every word of lengths 2 through 13 by comparing the regular expression with exact deletion of a possible last-inserted interior bit. Contextual pure insertion grammars have a broader literature that permits larger alphabets, contexts, and postprocessing. Priority for this binary, single-bit, two-immediate-neighbor characterization is unestablished. [Exhaustive check](../audits/binary_neighbor_insertion_languages.py) · [Verlan, Fernau and Kuppusamy, *Universal insertion grammars of size two*](https://doi.org/10.1016/j.tcs.2020.09.002)

A binary-versus-ternary distinction was also reported for leftist grammars, whose one-sided rules may insert and delete. Jurdziński credits Bandyopadhyay, Mahajan and Narayan Kumar for that result. The two-context pure insertion equations above give the explicit languages for this different rule class. [Jurdziński, *Leftist Grammars*, slide 41](https://ksvi.mff.cuni.cz/workshop/abcd09/index_soubory/Jurdzinski.pdf)

A single fixed RAM program can also recover a shortest eligible seed in one packed scan, including when the seed grows with the target length. [Shortest-seed transducer, uniform clocks and DIMACS syntax](a-shortest-seed-for-every-binary-insertion-history.md)
