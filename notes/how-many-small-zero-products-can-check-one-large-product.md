# How many small zero-products can check one large product?

Let $1\le h\le d$. An encoder seeing just a binary $d$-square matrix $A$ can compute arbitrary binary $h$-square matrices $F_1(A),\dots,F_m(A)$. Allow the same unrestricted preprocessing of $B$ into $G_1(B),\dots,G_m(B)$ separately. Require for all $A,B$ that
$$
             AB=0\quad\Longleftrightarrow\quad
             F_i(A)G_i(B)=0\quad\text{for every }i.
$$
The minimum number of tests is exactly
$$
                 m=\left\lceil\frac{2^d-1}{2^h-1}\right\rceil.
$$
The lower bound permits arbitrary nonlinear encoders, different tables at every position, unrestricted workspace and unbounded preprocessing time. For $h$ of order $\sqrt{\log d}$, the size for which complete pairs of small matrices fit in a native word, independently packing the operands in this way requires $2^{d-O(\sqrt{\log d})}$ tests. Classical blocking with cross-tile sums uses a different final condition. [Word lookup construction for genuinely independent products](word-lookups-for-independent-matrix-products.md) · [Finite-ring transfer for a zero-product verdict](testing-formal-matrix-verification-over-eight-elements.md)

## Every failed tile supplies a rectangle

The $i$th product is nonzero exactly if some $v\in\mathbb F_2^h\setminus\{0\}$ lies in $\operatorname{im}G_i(B)$ and outside $\ker F_i(A)$. For a fixed $v$, these are separate conditions on the two operands, so the set of pairs satisfying them is a rectangle. All nonzero source products thus have a cover by at most $m(2^h-1)$ rectangles, each containing only nonzero products.

Give $A$ just one potentially nonzero row $x$ and $B$ just one potentially nonzero column $y$. Then $AB\ne0$ means $x\cdot y=1$ on $\mathbb F_2^d$. This has $(2^d-1)2^{d-1}$ input pairs. On a nonempty monochromatic rectangle $X\times Y$, fix $x_0\in X$ and put $L=\operatorname{span}(X-x_0)$. All $y\in Y$ annihilate $L$ and satisfy $x_0\cdot y=1$. The latter requirement implies $x_0\notin L$, so $|Y|\le2^{d-\dim L-1}$ and $|X|\le2^{\dim L}$. Thus each rectangle covers at most $2^{d-1}$ pairs, proving the lower bound. Fixing a nonzero $y$ attains the underlying $2^d-1$ rectangle-cover number.

For public random encodings with perfect acceptance on all genuine zero products, if every nonzero product is rejected with probability at least $\gamma$, the same count averaged over the coins gives $m(2^h-1)\ge\gamma(2^d-1)$. For a deterministic protocol allowing $b$ bits of two-party communication before selecting its tile encoders, every transcript is a rectangle. Intersect each leaf's tile rectangles with its transcript rectangle; the new count gives $2^b m(2^h-1)\ge2^d-1$. More generally, if nonzero answers are certified by the simultaneous failure of at most $s$ specified tiles, whose failure alone must imply the source product is nonzero, there are at most $\sum_{j=0}^s\binom mj(2^h-1)^j$ certificate rectangles. This quantity must be at least $2^d-1$.

## A covering design attains the bound

Cover $\mathbb F_2^d$ by $h$-dimensional subspaces $W$. For each $W$ fix a binary basis. The left encoder forms an $h$-square matrix of kernel $W\cap\ker A$ in these coordinates. The right encoder forms a matrix of image $W\cap\operatorname{im} B$. Such matrices are constructed by linear algebra on their respective operands. Their product is zero if and only if $W\cap\operatorname{im} B\subseteq W\cap\ker A$. Across a covering family this is equivalent to $\operatorname{im}B\subseteq\ker A$, exactly $AB=0$.

The minimum covering size for one-dimensional subspaces is classical. Here is a direct construction at all binary dimensions. When $d=h$, use the entire space. For $d\ge2h$, write $\mathbb F_2^d=H\oplus K$ with $\dim H=h$ and $K=\mathbb F_{2^{d-h}}$. Identify $H$ linearly with an $h$-dimensional subspace of $K$. The $2^{d-h}$ graphs $(x,ax)$, $a\in K$, cover every vector with $x\ne0$, since multiplication by $x$ bijects $K$. Recurse in $0\oplus K$. The stated ceiling satisfies this recurrence by subtracting $2^{d-h}$ inside it. For $h<d<2h$, put $r=d-h$ and quotient by a fixed $(h-r)$-space. In the $2r$-dimensional quotient, identified with $\mathbb F_{2^r}^2$, the graphs of the field multipliers and the vertical subspace form $2^r+1$ subspaces of dimension $r$ covering the quotient. Their inverse images have dimension $h$ and attain the ceiling. [Etzion and Vardy, *On q-analogs of Steiner systems and covering designs*](https://doi.org/10.3934/amc.2011.5.161)

## Joining small products in the reverse direction

Suppose $m$ independent $h$-square products are encoded, separately on the two sides, in a single zero test $F(U)G(V)=0$ with inner dimension $d$. The least possible inner dimension is $mh$, even if the maps are nonlinear and their outer matrix dimensions are unrestricted. Take the $mh$ distinct one-coordinate diagonal matrix units $e_j$ across the tiles. The source has a nonzero product at $(e_j,e_j)$ and zero at $(e_i,e_j)$ for $i\ne j$. For each $j$ choose $v_j\in\operatorname{im}G(e_j)$ with $F(e_j)v_j\ne0$. Every $F(e_i)$ with $i\ne j$ kills $v_j$. Applying each $F(e_i)$ to a putative linear dependence proves that the $mh$ vectors $v_j$ are independent. Block-diagonal concatenation attains equality.

## Reversing the single verdict

Changing the polarity of the test gives a different exact cost. Write $L_d$ for the number of all subspaces of $\mathbb F_2^d$. To encode
$$
               AB=0\quad\Longleftrightarrow\quad
               F_i(A)G_i(B)\ne0\ \text{for some }i
$$
with the same separate encoders requires exactly $\lceil L_d/h\rceil$ tiles. Here $L_d=\Theta(2^{d^2/4})$, by summing the standard Gaussian-binomial estimates for dimension $r$, each within constant factors of $2^{r(d-r)}$.

Stack all tiles on block diagonals to obtain maps $F,G$ with inner dimension $mh$ and one nonzero test. List every binary subspace $W_1,\dots,W_{L_d}$ in nondecreasing order of dimension. Choose $A_i$ with kernel $W_i$ and $B_j$ with image $W_j$. The new product is nonzero on the diagonal $i=j$ and zero whenever $i<j$, since $W_j\not\subseteq W_i$. For each $j$ take $v_j\in\operatorname{im}G(B_j)$ with $F(A_j)v_j\ne0$. In a putative dependence apply $F(A_i)$ for the **least** index having nonzero coefficient. All later terms vanish. This proves $mh\ge L_d$ without any restrictions on how the operands were encoded. Conversely allocate one coordinate to each possible $W$. The left bit tests $W\subseteq\ker A$, and the right bit tests $\operatorname{im}B\subseteq W$. Some bit pair is simultaneously true exactly when $AB=0$. Placing groups of $h$ bits on diagonals of $h$-square tiles gives the matching upper bound.

This argument prices a specific global combination of word-sized computations on separately accessible matrix operands. A native RAM solver can mix those operands and accumulate partial products before choosing its final verdict. No unrestricted SAT time conclusion follows. Priority of the reductions combining rectangle covers with the known subspace covering number is unestablished. [Finite covering and rectangle audit](../audits/small_tiles_for_one_zero_product.py)
