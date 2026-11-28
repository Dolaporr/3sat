# An optimal cover when the cyclic SAT catalog gains several bits

Write $C_n$ for all $n$-bit cyclic masks with the two verdicts given by the presence or absence of two adjacent zeros. For $k\ge1$ and $n\ge4k+2$, exactly $2^k+1$ verdict-preserving injections suffice to cover $C_{n+k}$ with images of $C_n$. Each map rewrites only the initial $4k+2$ bits and leaves both ends of that window and the entire exterior unchanged. The local maps may recode old bits within the window. At $k=1$ the earlier three quadratic rules also keep every old bit in order. Iterating those three rules gives $3^k$ maps. [One-bit insertions](three-quadratic-images-cover-the-next-cycle.md)

## Lower bound even under unrestricted recoding

Let $L_n=F_{n-1}+F_{n+1}$ be the number of cyclic words without adjacent zeros, with $F_0=0,F_1=1$. Since $L_{n+1}<2L_n$ for $n\ge4$, one has $L_{n+k}<2^k L_n$. There are therefore more words **with** adjacent zeros at length $n+k$ than $2^k$ times their number at length $n$. Any $2^k$ verdict-preserving images miss some such word.

## Exact width of a window

Fix a window length $b\ge4$. Put $D=2^k$. The necessary and sufficient inequality for $D+1$ maps that preserve the endpoints and exterior is
$$
               (D+1)F_b-F_{b+k}\ \le\ 2^{b-2}.
$$

Fix the endpoints and split the words between paths with and without adjacent zeros inside the window. If $z$ of the two endpoints are zero, the number of good paths (no adjacent zeros) is $a=F_{b-z}$. Indeed each zero endpoint forces its inner neighbor to one, leaving a free path of $b-2-z$ bits. There are $m=2^{b-2}$ words with these endpoints in total. At the larger width the corresponding counts are $A=F_{b+k-z}$ and $Dm$. We have $a\le A\le Da$, so the good stratum can be covered by $D+1$ injections and the bad stratum only requires the upper capacity test
$$
                 Dm-A\le(D+1)(m-a).
$$
Its source never exceeds its target since $A\le Da$. These tests hold for all four endpoint choices precisely when they hold at $z=0$. Indeed $H_j=(D+1)F_j-F_{j+k}$ is nondecreasing for $j\ge2$, from $H_{j+1}-H_j=(D+1)F_{j-1}-F_{j+k-1}\ge0$ for $j\ge2$. The last inequality follows from $F_{i+k}\le2^k F_i$ for $i\ge1$.

For necessity, fix both endpoints and all exterior bits to one. For these words the cycle verdict is determined by the internal path. Every preimage must have those same endpoints and exterior, even if a map chooses its recoding using the exterior. The bad-stratum capacity test at $z=0$ therefore holds for any such cover.

For sufficiency, order each source and target stratum by the binary integer in the window. For a stratum of source size $s$ and target size $t$, the inequalities give $1\le s\le t\le(D+1)s$. On the source word of rank $i$ use the target of rank $\min(js,t-s)+i$ in map $j$, for $0\le j\le D$. Each map is injective. Every target rank $r<t$ occurs in the interval for $j=\lfloor r/s\rfloor$. If $js>t-s$, the final interval ends at $t-1$ and still contains $r$. Physical endpoints, the internal path verdict and the exterior then agree, so the entire cycle verdict agrees even if the window fills the source. For fixed $k$, each output bit of each map is also a Boolean polynomial over $\mathbb F_2$ of degree at most $b$, by multilinear expansion of its finite table.

For the explicit bound $b=4k+2$, divide the $4k$ interior bits into $k$ disjoint blocks of four. A good path must avoid adjacent zeros within every block. Exactly eight of the sixteen four-bit patterns do so. Consequently $Da\le m$, and $(D+1)a-A\le Da\le m$. The exact smallest widths for $k=1,\ldots,8$ are **4, 7, 11, 14, 18, 21, 25, 28**. More generally the minimum is $k/\log_2(2/\varphi)+O(1)$, where $\varphi=(1+\sqrt5)/2$. Indeed $F_b$ is bounded above and below by positive constant multiples of $\varphi^b$ uniformly for $b\ge4$, and $F_{b+k}/(2^k F_b)=O((\varphi/2)^k)$. Substitution in the capacity test gives the stated asymptotic. [Finite enumeration against the width test](../audits/many_bit_cycle_cover.py)

## Consequence for the finite RAM search

Use the aligned initial window at the target's native word width $w$. A target program can dispatch to one of the image programs using at most $h+\lceil h/w\rceil+1$ instructions, where $h=b+k$. With unrestricted *finite* program text at this length, load each prefix word and decode its value by binary comparisons against literals. A full word takes at most $w$ comparisons. The last partial word needs one mask and at most as many comparisons as it has relevant bits. The leaf jumps directly to a program for an image containing that prefix. Fresh dispatch registers leave the original program inputs and memory intact. This accounts for executed instructions with no charge for program size. The index of an image covering the target depends only on this prefix.

Thus even after adding $k$ bits at once, the optimal number of local images can be used with $O(k)$ extra dispatch instructions. A stand-alone dispatcher with a distinct exit for each image needs at least $k+1$ binary branches on one path. Omitting an exit would give a cover by $2^k$ images. A binary control tree of depth $k$ has at most $2^k$ leaves. This prices explicit image selection only. Lean verifies the endpoint counts, the capacity bounds, the strict count of bad targets and the interval cover on ranked strata. [Lean counting and covering lemmas](../lean/ManyBitCycleCover.lean)

These clocks all refer to the same target representation. Establishing strict growth would still require showing that every sufficiently fast target program fails on a member of the union. A direct packed scan decides the cyclic family.
