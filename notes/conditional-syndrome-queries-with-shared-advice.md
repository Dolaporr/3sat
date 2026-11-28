# Shared advice for successive zero-syndrome queries

Let $A$ have $r$ independent rows over one fixed prime field $\mathbb F_p$ and $n$ columns. Suppose every nonzero vector in its row space has Hamming weight at least $\Delta$. An input is $x\in\mathbb F_p^n$. At row $i$ a procedure receives the exact field values of all earlier entries of $Ax$ and must decide whether $(Ax)_i=0$. One arbitrary $s$-bit advice string, computed from the entire input, is available in all rounds.

If each honest round on **every input** costs at most $D$ in real or complex Boolean polynomial observations of the input, then
$$
                    s\ \ge\ k
          \qquad (1\le k\le r,\quad kD<\Delta).
$$
For procedures required to output the complete field value at every row, $2^s\ge p^k$ under the same assumptions. In particular zero-degree zero testing needs exactly $r$ bits of shared advice. For a constant-rate code with linear minimum distance and $D\ge1$, the tradeoff gives $s=\Omega(n/D)$ for $D\le(1-\epsilon)\Delta$ and fixed $\epsilon>0$. [Code rows and conditional certificates](quadratic-conditional-degree-with-linear-shared-circuits.md)

## Model and fiber averaging

The degree of an observation is the smallest $d$ such that it is a sum of functions each depending on at most $d$ input coordinates. This is ordinary coordinate degree on a product alphabet, allowing an arbitrary unary function of a field symbol. Products add degree bounds. Observations are Boolean-valued on the entire symbol domain for each fixed choice of advice, public history and internal branch. A deterministic decision tree within one round chooses observations adaptively, paying the sum of their degrees on the executed path. Between rounds the shared advice and the disclosed earlier syndromes are the available input-dependent state. The procedure may use the public matrix, the current row index and unbounded computation on its observations. The honest bounds count both affirmative and negative paths. The guarantee concerns inputs together with their actual advice and actual earlier syndromes.

Write $B$ for the first $k$ rows of $A$. Each coset $\{x:Bx=y\}$ projects uniformly onto any fewer than $\Delta$ coordinates, under the uniform distribution on that coset. Otherwise the projection of $\ker B$ onto some such coordinate set would be a proper subspace. A nonzero linear functional annihilating it would extend by zero to a nonzero row-space vector of $B$ with weight below $\Delta$. Surjectivity gives uniformity because every projection fiber then has the same cardinality. In particular every real or complex function of coordinate degree less than $\Delta$ has the same expectation on each coset as on the full domain. This is the elementary dual-distance characterization of orthogonal arrays. [Delsarte, *An algebraic approach to the association schemes of coding theory*](https://users.wpi.edu/~martin/RESEARCH/philips.pdf)

## One fixed advice predicts a fraction of the chosen syndromes

Fix a candidate advice value $a$, an endpoint $i$ and a public history $h$. Build a finite decision tree by keeping all paths seen on inputs with correct advice $a$ and genuine earlier history $h$. The input space is finite and honest runs terminate. Fill every missing branch by a default answer, and use a constant root if there were no honest inputs. Every path in the completed tree costs at most $D$. In particular a newly filled branch terminates immediately after a query paid on some honest path with the same prefix. This construction imposes no running-time or degree promise on the original behavior following false advice. Global Booleanity makes the completed tree give a Boolean output on every input.

Its zero-test output $P_{i,a,h}(x)$ has coordinate degree at most $D$. Sum the matching-answer products over leaves returning one. Each factor is the queried function or its complement according to the branch, and the products have disjoint Boolean support.

Choose $Y$ uniformly in $\{0,1\}^k\subseteq\mathbb F_p^k$. Then choose $X$ uniformly subject to $BX=Y$. Every such coset exists by independence of the rows. For a fixed $y$ form the product $F_{a,y}$ of the $k$ predictions matching the claimed bits along this history. Its $i$th factor is $P_{i,a,y_{<i}}$ if $y_i=0$ and $1-P_{i,a,y_{<i}}$ if $y_i=1$. Its degree is at most $kD<\Delta$. Consequently
$$
 \Pr[\text{all first $k$ predictions using $a$ are correct}]
  =2^{-k}\sum_{y\in\{0,1\}^k}
       \mathbb E[F_{a,y}(X)\mid BX=y]
  =2^{-k}\mathbb E_{U\ \mathrm{uniform}}\sum_y F_{a,y}(U)
  =2^{-k}.
$$
The last sum is one pointwise. For fixed $U$ each binary history has exactly one next symbol matching the computed zero/nonzero answer, so exactly one full binary history satisfies all $k$ tests. Honest advice succeeds everywhere and the union of at most $2^s$ such success sets covers the distribution. This gives $2^s2^{-k}\ge1$.

For full-symbol prediction, use all $p^k$ histories uniformly and sum the matching leaf products for the specified output symbol at each round. Again exactly one full history matches any fixed input under the hypothetical histories. The resulting coverage inequality is $2^s p^{-k}\ge1$. At $D=0$ the zero-test upper bound stores the $r$ verdict bits themselves. Storing the full syndrome packed in $\lceil r\log_2 p\rceil$ bits also attains the full-output lower bound at zero degree.

The proof uses ordinary expectations of Boolean outputs. A degree bound valid only along the single all-zero accepting path does not meet the hypothesis. The construction of the advice is uncharged, so this result bounds the amount of cross-round information such queries can share. An unrestricted RAM can build and retain the entire syndrome vector in its workspace. The tradeoff gives no superlinear time lower bound for that computation or for general SAT. [Finite fiber and advice audit](../audits/conditional_code_row_degrees.py)
