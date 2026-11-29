# Exact affine certificates for a dense, core-sensitive SAT family

Fix the core and the two offsets in the proper DIMACS family built from two inner products. Every execution of a correct deterministic word-RAM SAT solver on this family uses $\Omega(N/\log N)$ nonlinear word operations, data-dependent branches, or data-dependent accesses in total. Here $N$ is the complete encoded length. The assertion holds at every point, including the files on which the core decides the answer, even with arbitrary affine processing of all physical input bits available for free. The precise number of independent parity constraints needed to certify the verdict varies with the file. [DIMACS construction](private-prediction-on-inner-product-sat-files.md)

## Which inputs change the core's answer?

Let $m=2h$ be the independent bits on each side. The construction has $N=\Theta(m)$ and every physical input bit is affine in the $2m$ source bits after fixing the core, offsets and syntax. Its verdict is $\operatorname{Maj}(D_0,D_1,s)$, where $s$ is the fixed core's satisfiability bit and
$$
(D_0,D_1)=a+(x\cdot y,x\cdot Jy)
$$
for fixed $a\in\mathbb F_2^2$. Each diagonal block of $J$ sends $(b,d)$ to $(d,b+d)$. Write $K=\mathbb F_4=\mathbb F_2[\omega]$ with $\omega^2=\omega+1$. Encode each pair of $y$ in the basis $(1,\omega)$ and each matching pair of $x$ in the trace-dual basis. Multiplication by $\omega$ induces $J$. For $z=(u,v)\in K^h\times K^h$ put $Q(z)=\sum_i u_i v_i$ and $T(q)=(\operatorname{Tr}(q),\operatorname{Tr}(\omega q))$. The trace pairing is nondegenerate, so $T$ is invertible and the two dot products equal $T(Q(z))$.

There is exactly one exceptional value $c=T^{-1}(a+(1-s,1-s))$. The SAT verdict is $1-s$ on $Q=c$ and $s$ elsewhere. On $D_0\ne D_1$, changing only the core verdict changes the file's verdict. These files lie outside the exceptional fiber.

## Certificates through a prescribed input

Let $C_c(z)$ be the least binary codimension of an affine flat through $z$ on which $[Q=c]$ is constant. For every $h\ge1$ its exact values are

| Target | Point | $C_c(z)$ |
|---|---|---|
| $c=0$ | Any $z$ | $m$ |
| $c\ne0$ | $z=0$ | $m$ |
| $c\ne0$ | $Q(z)=c$ | $m+1$ |
| $c\ne0$ | $z\ne0$ and $Q(z)\ne c$ | $m-1$ |

**Flats contained in a fiber.** Suppose $Q$ is constant on $z+L$. Its second difference is the $K$-bilinear alternating form $B((u,v),(u',v'))=u\cdot v'+u'\cdot v$. Thus $B(L,L)=0$. Its $K$-span $W$ is also totally isotropic. Nondegeneracy gives $\dim_K W\le h$ and $\dim_{\mathbb F_2}L\le m$. At equality $L=W=L^{\perp_B}$. For every $\ell\in L$ and $\lambda\in K$,
$$
0=Q(z+\lambda\ell)-Q(z)=\lambda^2Q(\ell)+\lambda B(z,\ell).
$$
Both coefficients vanish since this polynomial has four roots. Hence $z\in L$, and $Q(z)=0$. For a nonzero target even dimension $m$ is impossible on the equality side.

**Flats missing a fiber.** For $A=z_0+L$ let $U$ be the annihilator of $L$ under the binary pairing $\langle (\alpha,\beta),(u,v)\rangle=\operatorname{Tr}(\alpha\cdot u+\beta\cdot v)$. Write $s_\xi=(-1)^{\langle\xi,z_0\rangle}$. Averaging first over $v$ gives the normalized Walsh coefficient of $(-1)^{\operatorname{Tr}(tQ)}$ at $\xi=(\alpha,\beta)$ as $2^{-m}(-1)^{\operatorname{Tr}(Q(\xi)/t)}$ for $t\ne0$. In $K$, $t^{-1}=t^2$ for $t\ne0$, and $\operatorname{Tr}(dt^2)=\operatorname{Tr}(d^2t)$. Summing the three nontrivial characters gives
$$
4\Pr_{z\in A}[Q(z)=c]
 =1+2^{-m}\left(4\sum_{\xi\in U:\,Q(\xi)=c^2}s_\xi-\sum_{\xi\in U}s_\xi\right).
$$
The parenthesis has magnitude at most $3|U|$. If the codimension is at most $m-2$, every fiber occurs. At codimension $m-1$ one has $|U|=2^{m-1}$. If $0\in A$, all signs are positive, so the probability is positive for every $c$. Otherwise the signs are balanced. For $c=0$ the restricted sum includes the positive sign at $\xi=0$, and is at least $1-|U|/2$. Again the probability is positive. These arguments give all the claimed lower bounds.

**Matching flats.** A $K$-linear isometry of $Q$ sends any nonzero $z$ to $((1,0,\ldots),(q,0,\ldots))$, where $q=Q(z)$. Swap the two sides if the first is zero. Apply an invertible change of basis to the first taking it to $e_1$, and the inverse transpose to the second. Add $Su$ to $v$, where $S$ is symmetric with zero diagonal and its first column contains the unwanted tail of $v$. Since $u^{\mathsf T}Su=0$, this removes that tail while preserving $Q$.

In the remaining $h-1$ planes take $u_i=0$ and allow every $v_i$, contributing $m-2$ binary dimensions. In the first plane $(u_1,v_1)$ proceed as follows.

- For $c=0$ and $Q(z)=0$, a coordinate axis through the point gives dimension two. For $c=0$ and $Q(z)\ne0$, take an affine binary line through each of $u_1,v_1$ avoiding zero. Their product has dimension two and misses zero product.
- At the origin a coordinate axis gives dimension two for any target.
- For $c\ne0$ the exceptional points in one plane are $(1,c),(\omega,\omega^2c),(\omega^2,\omega c)$. Through each, the line to another has dimension one and lies in the fiber. The three points sum to zero, so their affine span is the binary plane consisting of those points and the origin. Through any other nonzero point take a binary affine hyperplane disjoint from this plane, using a linear functional on its quotient. Its dimension is three.

## An algebraic extension that always increases the certificate

Append $j\ge1$ planes by fixed $e,f\in K^j$. Set $z'=((u,e),(v,f))$ and $c'=c+e\cdot f$. Then $Q(z')-c'=Q(z)-c$. Shifting the public offsets by $T(e\cdot f)$ preserves both guard bits separately. In the enlarged ambient family all new coordinates may vary, even when the particular embedded file uses the fixed $e,f$.

On the equality side $C_c(z)-m$ lies in $\{0,1\}$, and on the other side it lies in $\{-1,0\}$. The verdict is preserved and the bits per side increase by $2j$. Consequently
$$
  2j-1\le C_{c'}(z')-C_c(z)\le 2j+1
$$
for every point and every choice of appended values. Appending zero vectors gives exactly $2j$. Already with $j=1$ both extremes occur, by taking $c=0$, $ef\ne0$, and starting either inside or outside $Q=0$. This is an induction for the number of parity constraints needed to certify a verdict. One plane adds four binary source coordinates. The DIMACS construction uses the subsequence of sizes permitted by its packing layout, and the machine simulation charges up to a word of constraints to one instruction.

## What the machine has to do

On the path of any fixed input, a charged instruction of bounded arity can be resolved using at most $bw$ binary parity queries for a machine-dependent constant $b$ and word width $w$. Fix its data-dependent addresses and the operands needed for its branch or nonlinear result. Between resolutions, fixed-address registers and memory are affine on the surviving flat, including previously written cells. The last returned bit costs at most one further parity query once affine. If the path has $j$ charged instructions, its verdict certificate therefore has codimension at most $bwj+1$. The table gives $bwj+1\ge C_c(z)\ge m-1$ on every file. This includes both core-sensitive guard patterns for every fixed core. [Machine simulation](nonlinear-word-steps-on-guarded-sat.md)

In the free-affine model this charge is tight in order on each fixed-core slice. Gather the lanes of $x,y,Jy$ by affine operations, use two banks of $\lceil m/w\rceil$ packed bitwise ANDs, then take parities by affine operations and evaluate the majority with constant $s$. The earlier dense one-product family already attained this order. The two-product calculation here covers arbitrary embedded cores in proper DIMACS and determines the pointwise certificate. A pointwise affine certificate on $2m$ bits can charge at most $2m$ independent bits, so this argument cannot exceed the order of a packed scan. [One-product affine bounds](affine-dimension-along-sat-runs.md)

## A packed native scanner attains the bound for each fixed core

Fix a proper core $H$, its verdict $s$, the two offsets and a canonical rendering of the cited two-rail construction. Order the public table lexicographically, number the gates of each XOR chain consecutively, use the prescribed minimum alignment (two full words of spaces plus the residue), and fill the final budget with spaces. A single globally correct solver takes $O(N/w)$ **ordinary native instructions** on all these files, across all sufficiently large scales for this fixed core. On any failed format check it restarts a complete SAT solver on the preserved input. The fast branch can hardwire $s$, obtained by solving the fixed $H$ once. Here the RAM has ordinary word loads, stores, Boolean operations, shifts and arithmetic on byte-aligned words, with unrestricted scratch space.

1. From the known bit length $N$ recover the scale $r=2^t$, $k=2\lfloor t/128\rfloor$ and $W=w/8$ bytes per word, checking $N=2^Krt$ for the template's fixed budget constant $K$. This takes $O(t)$ work even by enumerating the scales with bounded arithmetic. At these scales $w=\Theta(t)$, $N/w=\Theta(r)$ and $k+2\le W$. Generate and compare the public header (including both counts), all pin-table clauses, and the fixed core text. Enumerating all $2^{2k}$ table entries, computing their two flags and generating the ordinary decimal bytes costs $O(2^{2k}\operatorname{poly}(t))=o(r)$. The fixed core contributes $O_H(1)$.
2. Each of the $O(r)$ gate records contains a constant number of tokens, each of $O(t)$ **bytes**, and $O(W)$ alignment bytes. A record consequently occupies at most a fixed number of native words. Keep each running gate number's decimal spelling as packed ASCII and increment it by changing its trailing nines and the preceding digit. Across $r$ increments the total digit updates are $O(r)$ by the sum of $\lfloor r/10^i\rfloor$. A new leading digit costs at most $O(t)$ per power of ten, also $o(r)$ in total. Current and adjacent counter spellings, fixed prefixes, signs, clause punctuation and all separator or alignment spaces can therefore be generated and compared in amortized constant work per record. Comparing an unaligned token needs only a bounded number of aligned loads, shifts and masks. Check all public fields and the trailing spaces through the final meaningful byte. A partial final word is masked to the advertised length.
3. At each private occurrence take the last $k$ bytes before its designated boundary and the first $k$ after it. Verify in parallel that the upper seven bits of **each byte** are those of ASCII zero. Store the low bits of both fields at the first occurrence of a block and compare every repeated field in both chains against those two words. This uses $O(r)$ scratch words and validates all payload bytes, including their consistency across clauses.
4. In little-endian byte order let $X,Y$ be those two low-bit-per-byte words, the first printed digit in bit zero. Let $E$ and $O$ mask the low bits of even and odd byte lanes among the $k$ digits. The transformed right word is $Y'=((Y\gg8)\mathbin{\&}E)\mathbin{|}(((Y\ll8)\mathbin{\mathrm{xor}}Y)\mathbin{\&}O)$. This sends each printed pair $(b,d)$ to $(d,b+d)$. XOR $X\mathbin{\&}Y$ and $X\mathbin{\&}Y'$ into their respective accumulators once per block. The masks cost $O(w)$ to build once. Fold each final word to a parity by XOR with shifts of lengths $1,2,4,\ldots$ in $O(\log w)$ steps, add the offsets and apply the majority with $s$. Reversing the lane numbering gives the same calculation on a big-endian RAM.

The total is $O(r+N/w)=O(N/w)$, including recognition on a matching file. For **varying** $H$, recovering or regenerating the corresponding gated text byte by byte costs $O(|H|)$ on the template, and disagreement can require one SAT call on an equivalent core of $O(|H|)$ bits. With long decimal names, a trie on ten digits can relabel active identifiers in linear byte time in numeric order (bucket terminals by digit length during a lexicographic traversal). The $i$th active number is at least $i$, so its new spelling never grows. The dual-rail encoding copies each source literal only a bounded number of times. Thus constructing the wrapper at the first adequate scale and applying a hypothetical linear-time SAT solver would itself cost linear time. [Core encoding](pivotal-address-generation-around-an-np-complete-core.md)

Changing the coordinate basis offers no repeated charge for this scan. Every $G\in\mathrm{GL}_h(K)$ gives the identical $Q$ in the basis $(Gu,G^{-\mathsf T}v)$, so one pair of accumulators settles all $2^{\Theta(m^2)}$ such descriptions. More generally, if flats $A_1,\ldots,A_L$ through one file represent successive evidence and $H_i=\bigcap_{j\le i}A_j$, their fresh codimensions sum to $2m-\dim H_L\le2m$, taking $H_0$ to be the full input space. Any larger processing charge must justify work after all those independent constraints have been supplied.

## What an arithmetic coder can predict

Choose the two source vectors uniformly and independently on a fixed slice. Let $E=[Q=c]$, and let $Y$ be the complete transcript of an adaptive tree using at most $r$ parity bits. Every nonempty leaf is uniform on a flat of codimension at most $r$. The character formula therefore bounds its exceptional probability $p_Y$ by $|p_Y-1/4|\le(3/4)2^{r-m}$. If $r\le m-2$, every leaf has $p_Y<1/2$. Always predicting the core verdict is exactly optimal for binary prediction at that depth.

For ideal arithmetic coding the expected saving on this one verdict from seeing $Y$ is its mutual information $I(E;Y)$. With $p=\Pr(E)$, the inequality $\ln t\le t-1$ bounds this by $(\log_2 e)\,\mathbb E[(p_Y-p)^2]/(p(1-p))$. Since $p=\mathbb E[p_Y]$, this variance is at most $\mathbb E[(p_Y-1/4)^2]$. The full-cube count below gives $3/16\le p\le7/16$ for $m\ge2$. Thus the expected saving is $O(4^{r-m})$ bits, uniformly over adaptive trees. Reaching a constant expected saving requires $r\ge m-O(1)$. This measures the uncertainty of the next verdict given the transcript. The original files obey the usual lossless coding bounds.

## Exact adaptive parity depth

More generally let $K=\mathbb F_{2^k}$ and take $m=kh$, $h,k\ge1$. A parity decision tree for $[Q=c]$ has worst-case depth exactly $m+k$. Every correct tree has both an accepting path and a rejecting path at least that deep. For each nonzero first vector $u$, the map $v\mapsto Q(u,v)$ surjects onto $K$, with $2^{m-k}$ preimages for each value. The zero first vector contributes all $2^m$ second vectors to the zero fiber. Thus
$$
\#\{Q=c\}=2^{m-k}(2^m-1+2^k [c=0]).
$$
Both this number and its complement in $2^{2m}$ have exact power of two divisor $2^{m-k}$. A parity leaf of depth at most $m+k-1$ has a multiple of $2^{m-k+1}$ points. Such leaves alone cannot partition either verdict. For the upper bound query all $m$ first-vector bits, then the $k$ coordinates of $Q$, now linear in the other side. This divisibility argument is a special case of the Fourier granularity method for parity decision trees. [Chistopolskaya and Podolskii](https://arxiv.org/abs/1810.08668)

The finite audit exhausts all binary linear directions and point/target pairs at $h=1,2$. These comprise 67 directions and 64 pairs at the smaller size, and 417,199 directions and 1,024 pairs at the larger size. It also tests all 1,024 one-plane extensions of the smaller case, the packed rail arithmetic on 23,568 pairs, and extraction and duplicate consistency on two serialized DIMACS files. The full scanner is a manuscript algorithm. Lean checks the three-character identity over the four-element field, the induced successor inequality from the table, and the dyadic divisibility lemma for a partition of either verdict. The proof of the unrestricted-dimension certificate table and its transfer to a RAM are manuscript arguments. [Finite audit](../audits/affine_certificates_dense_sat.py) · [Lean lemmas](../lean/DenseSatFiberCounts.lean)
