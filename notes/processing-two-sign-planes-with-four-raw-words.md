# Processing two packed sign planes on one satisfiable file

At aligned lengths each positive mask $P_i$ and negative mask $M_i$ is one physical $w$-bit word. There are $k$ masks of each kind. Where present, a trailing selector is fixed to zero. The specified affirmative files have $P_i\mathbin{\&}M_i=0$ for all $i$ and leave a free bit in the negative plane. Any nonzero AND makes the SAT file negative. Use the twenty binary numerical instructions and the separate loads, stores and comparisons of the native catalog. The time count allows arbitrary program text and memory. [Catalog, model and earlier two-plane bound](nine-steps-for-the-twenty-first-negative-unit-selector.md)

The first construction gives a lower bound of $7/4$ instructions per marked word up to an additive constant, at every sufficiently large width. A seven-step test for four marked words attains the coefficient on the corresponding edit promise. A second construction increases the lower bound to $11/6$ on an infinite sequence of widths using additional possible edits. Both results count instructions on the original affirmative file, before any edit is supplied.

## The four-word promise

Put $U=2^w$, $s=\lceil w/2\rceil$, and let $o$ be the odd part of $w$. Write $L=o2^s$ and $H=L2^{\lceil\log_2(o+1)\rceil}$. Their bit supports are disjoint. Both are divisible by $w$. At all sufficiently large widths their occupied digits are below the top six bits. Take
$$
 A=22U/64+L,\qquad B=9U/64+H.
$$
Use $A$ in all positive masks and $B$ in all negative masks. The high digits 22 and 9 have disjoint bit supports. They also lie strictly below the sign bit. An edited positive word adds $H$ and an edited negative word adds $L$. Every nonempty set of edits creates a bit conflict in at least one pair. Both the center and the edits are multiples of $2^s$.

Apply the repository's trace count. It builds the incidence graph of the executed binary instructions after following actual addresses and most recent writes. A literal-free tree on $h$ original sources contains $h-1$ factors. It suffices to find a nonempty edit preserving the comparison outcomes of each such tree on at most three source words. The marked original-load address observations are charged separately. [Trace replay and counting lemma](charging-native-addresses-in-a-fixed-ram-trace.md) · [Earlier $7/4$ result for different ordinary DIMACS words](seven-quarters-on-the-original-dimacs-words.md)

If all comparisons use raw words, change every source. Signed order, unsigned order and equality between the two types are preserved. The sole other relevant case compares one ALU output $f(x,y)$ with a third raw word. The operands have different source positions because the incidence component is acyclic.

* For bitwise AND and OR of equal types, simultaneous edits preserve the diagonal projection. For distinct types, AND stays near zero and OR stays near $31U/64$, separated in both orders from the two raw values. XOR on equal types stays zero. XOR on distinct types stays near $31U/64$.
* A sum is near $18U/64$, $31U/64$ or $44U/64$. A difference is near $0$, $13U/64$ or $51U/64$ modulo $U$, and differences for equal types under simultaneous edits remain exactly zero. These values stay separated from either raw type in signed and unsigned comparisons. Products are zero modulo $U$ because both factors are divisible by $2^s$.
* For a shift or rotation, change only the count. Both counts exceed $w$ and have the same residue modulo $w$. This preserves the output for saturating and modulo-width shifts, arithmetic shifts and rotations. Every comparison producing a numerical word returns zero or one, separated from either raw type.

For the trace lemma's exceptional addresses, a base wire in a component of at most three sources is the value of an ordered constant-free formula with at most two gates over the two letters $A,B$. A common bound on the number of such values is $E_3=2+4J+16J^2$ for $J=20$ opcodes. This gives $4T+3E_3\ge7m$ on the affirmative file with $m=2k$ marked words. The bound applies even to a program required to decide only its edit promise.

On two pairs the base value $A+B=A\mathbin{\mathsf{xor}}B$ is less than $U/2$ at large widths. On that promise,
$$
           P_1+M_1\le P_2\mathbin{\mathsf{xor}}M_2
$$
in unsigned order exactly when all four words are original. Any left edit strictly increases the sum without wraparound. Any right edit removes a formerly single low mask from the XOR and adds none. Four loads, addition, XOR and a comparison with its chosen branch take seven instructions. Unroll by pairs of pairs, testing any remaining pair directly. The optimum worst-case time on the promise is $7m/4+O(1)$, allowing specialization to the finite length. The test can accept an actual conflict outside that promise. For example $P_1=M_1=1$, $P_2=0$ and $M_2=3$ give an accepting inequality.

## More alternatives expose every tree on five raw words

For $w=2^j\ge32$ put $K=2^{w-10}$. Use the normalized values
$$
 A=354K,\qquad B=145K,\qquad
 \mathcal E=K\{3,7,147,355\}.
$$
Each site allows either its original value or any of $\mathcal E$. Both centers have disjoint bit masks. The normalized alternatives all end in binary 11, while the centers end in 10 and 01. An arbitrary single change conflicts with the original opposite mask. If both masks change, their two low active bits conflict. Thus every input in this product family except its center is negative. The earlier $7/4$ construction at this same width used a different edit promise.

Consider a literal-free acyclic component with at most five sources, hence at most four factors. With no comparison any edit works. With no more than one numerical factor, change every normalized positive to 355 and every normalized negative to 147. Every raw comparison and every comparison between the one numerical result and a raw word keeps its outcome. The audit checks all $2^3$ choices of raw types and all twenty opcodes. There remain components with one guard or ones with two numerical factors and two guards.

### One guard

The two guard arguments have disjoint source cones, with each original used once. A repeated ancestor would close an undirected cycle. Sources outside the expression can change freely. For a numerical subtree record the center value $v$ and the set $S$ of its outputs on nonempty edits of its leaves. If $v\in S$, changing just those leaves preserves everything further up the tree. Call $(v,S)$ rigid when $v\notin S$. For two rigid subtrees enumerate the Cartesian product of $\{v\}\cup S$ on each side. Disjoint leaves make every pair realizable. Retain an operation precisely if no pair other than the two centers gives the center output. This constructs all rigid expressions, including both operand orders. At sizes one through five there are respectively **2, 9, 28, 125 and 474** distinct rigid descriptors at width 32. None of the six comparison opcodes is rigid at any size from two through five. Thus the guard has an alternative with its original branch outcome. [Executable census and promise audit](../audits/two_sign_plane_guard_forests.py)

### Two guards

Delete both comparison edges. The three remaining arithmetic trees occur on a path when joined by the two guards. Each outer component exposes just one word. If its exposed expression omits a source, edit that source. If the expression is nonrigid, edit within it while preserving the exposed word. We need consider only the rigid tables above for both outer components.

Let $b$ be the number of sources in the middle component. It ranges from one to three and has $b-1$ arithmetic factors. For $b=1$ the sizes of the outer components are $1,3$ or $2,2$. For $b=2$ they are $1,2$, and for $b=3$ they are $1,1$. Enumerate all two raw types at each middle source. The first operation, if present, joins the first two sources up to permuting their names. The next joins the third source to either of those two raw words or to the result of the first operation, in either order. This allows two outgoing guards to share an intermediate result or to use the same word. If arithmetic factors have disjoint cones and share a raw word, the enumeration also includes them. The enumerated middle layouts number **2, 80 and 19,200**, with repetitions.

For each exposed middle word form its column of values on the $5^b$ middle assignments, with the original assignment first. For each choice of outer descriptor and permissible comparison, retain its branch outcome at the two centers only if every changed outer value with that middle center switches outcome. Otherwise such an outer edit already escapes both guards. For each retained branch, collect the middle assignments allowing that branch for at least one value of its outer descriptor, including the center. Intersect such sets from the two outer components. The audit finds every intersection contains a noncenter assignment. Its two witnessing outer choices are simultaneously realizable because their source sets are disjoint. This settles the remaining four-factor incidence trees.

### Transfer across widths

The comparisons tested at width 32 transfer to powers of two $w\ge32$. A raw value is $qK$ with $0\le q<1024$. A first ALU on two such values returns a scaled word of this form or one of $1,-1$ modulo $U$, with the same normalized description at every width. Products vanish since $K^2$ is divisible by $U$. Counts from scaled words are zero modulo $w$ and, unless zero, exceed the word width. The exceptional value $-1$ is the sign fill of a saturated arithmetic shift. Bitwise operations on scaled words act on their ten-bit labels.

With at most two arithmetic factors a word has the form $aC+e$ modulo $U$, where $C=K/2$, $|e|\le1$, with width-independent $a,e$. The second operation has at most one exceptional input $1$ or $-1$. Bitwise XOR with $-1$, for example, gives $-qK-1$. A shift or rotate by one of these exceptional counts either saturates, shifts or rotates one position, or shifts by $w-1$. The endpoint bits determine the correction term. If $1$ or $-1$ supplies the data and a scaled word the count, that count is zero or saturating, and is zero modulo $w$.

A third gate on two such words produces a width-independent pair of coefficients in the finer form $a'(C/2)+e'$ modulo $U$, $|e'|\le3$. To see this for multiplication use $C^2=0$ modulo $U$. Addition and subtraction add or subtract the small corrections. For bitwise operations write $aC+e$ with unsigned low part in $\{0,1,C-1\}$. Combining low parts by AND, OR or XOR leaves one of $0,1,C-2,C-1$. The high part operates on the width-independent coefficients modulo $2048$. The residue of a shift count modulo $w$ is $e$ modulo $w$. A saturating shift count is either zero, one or at least $w$ according to its normalized coefficients. The modulo shifts therefore use $0,1$ or $w-1$. A one-bit right shift divides the coarse unit by two and floors the signed or unsigned data as required. Left shifts double the coarse term and correction, and rotate operations add the wrapped endpoint bit. A shift by $w-1$ retains only an endpoint or the sign fill. These descriptions and all order tests are width-independent, since $U/(C/2)=4096$ and the corrections cannot overlap adjacent coarse positions. Equality, signed order and unsigned order thus have identical truth tables at every claimed width. A single final guard has at most three preceding arithmetic factors. The two-guard layouts have at most two. This suffices for both censuses.

A common bound on base address values of up to four-gate expressions is $E_5=2+4J+16J^2+80J^3+448J^4$ for $J=20$. The actual affirmative execution satisfies
$$
                   6T+5E_5\ge11m .
$$
Infinitely many aligned lengths use these widths under $w=\lceil\log_2 N\rceil$. Choose $N=2kw+1$ strictly between $2^{w-1}$ and $2^w$. The bound also holds at the same width without the extra tip. The journal's uniform scanner decides the full family in $O(N/w)$ steps under either convention. The theorem charges computation interspersed with raw loads on an unrestricted native execution. Its scale in encoded bits is still $\Theta(N/\log N)$. The ordinary DIMACS result for the same opcode model already reaches two steps per physical word on another family. Priority of these two-plane constructions has not been established. [Ordinary DIMACS sparse-edit theorem](exact-executed-clocks-for-sparse-word-edits.md)

### Where the extension in the number of words breaks

On the richer promise a single read-once comparison isolates the original row of **seven** words, two positive and five negative. In the formula below the variables denote their ten-bit labels and all additions reduce modulo $1024$.
$$
p=m_1 + \bigl(m_2\mathbin{\mathsf{or}}(m_3+(q\mathbin{\mathsf{xor}}(m_4+m_5)))\bigr).
$$
Direct evaluation on all $5^7=78{,}125$ rows gives exactly one equality, at $p=q=354$ and every $m_i=145$. In particular the innermost original sum is 290, its XOR with 354 is 64, the next sum and OR are both 209, and the final sum is 354. All the operations on full words preserve scaling by $K$, so the calculation transfers at once.

This guard takes seven loads, five numerical instructions and one comparison. A length-specialized program can partition $\lfloor k/5\rfloor$ groups of two positive and five negative words, then compare each remaining word to its original literal. This accepts exactly the center on the promise, in at most $2m-\lfloor k/5\rfloor=(19/10)m+O(1)$ instructions. Thus the present edit alphabet admits an explicit obstruction to extending the forest count to every component size. The rigorous range from this calculation on the richer promise is $11m/6-O(1)$ to $19m/10+O(1)$.
