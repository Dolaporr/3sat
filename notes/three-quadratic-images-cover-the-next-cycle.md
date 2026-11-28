# Three quadratic insertion rules cover the whole next cyclic SAT catalog

Consider the cyclic selector family $C_n$ on $n$ bits. Its cover verdict is true exactly when every neighboring pair contains a one. The SAT verdict is its complement. For every $n\ge4$, the following three fixed injections preserve both verdicts and have images whose union is **all of $C_{n+1}$**. Write the first four physical bits, starting at the least significant bit, as $a,b,c,d$. Keep every bit, including the entire suffix. Arithmetic in the table is over $\mathbb F_2$.

| Gap | Inserted bit |
| --- | --- |
| Between $a,b$ | $ac+bc+d+cd$ |
| Between $b,c$ | $b+c$ |
| Between $c,d$ | $1+b+bc+bd+cd$ |

Deleting the bit in its stated position inverts each map. To check preservation, check the three adjacent pairs inside the original four-bit path and the four pairs in its five-bit image. Their conjunction has the same value in all 48 cases. The two endpoints stay fixed, so every exterior edge, including the closing edge for an empty suffix, retains its value. The 32 possible five-bit words all occur. The same dispatch table chooses an inverse for every suffix and every length. [Lean proof for arbitrary exterior strings and explicit dispatcher](../lean/ThreeQuadraticCycleImages.lean)

**Three is minimal.** Even if injections may change the entire representation as long as they preserve the verdict, two cannot cover all target masks. Write $L_n$ for the number of covered labelled cycles. It equals $F_{n-1}+F_{n+1}$, with $F_0=0$ and $F_1=1$. Indeed if the first bit is one the remaining path has $F_{n+1}$ covers. If it is zero its neighbors are forced to one and the inner path has $F_{n-1}$ covers. Consequently $L_{n+1}=L_n+L_{n-1}$ and $2L_n-L_{n+1}=L_{n-2}>0$. The target contains $2^{n+1}-L_{n+1}$ negative-cover masks, strictly exceeding **twice** the source count $2^n-L_n$.

**Quadratic degree is minimal among these fixed-gap insertions.** A globally preserving affine insertion on a cycle of length at least four must insert the XOR of its endpoints. In particular it cannot produce the all-ones target. For the three internal gaps of the four-bit path, enumerating the $2^{11}$ algebraic normal forms of degree at most two leaves 16, 64 and 16 rules that preserve the path verdict, respectively. Exactly 14 of their ordered triples cover every target word. [Affine-edge characterization](polynomial-rules-for-subdividing-a-vertex-cover-edge.md) · [Independent finite census](../audits/three_quadratic_cycle_images.py)

## What this transfers to actual RAM clocks

Fix a target length $N=n+1$ and its single canonical word width $w=\lceil\log_2 N\rceil$. Let $T$ be the least worst-case native clock for the complete target $C_N$. Let $T_j$ denote the least worst-case clock on the image of map $j$, with the **same target packing, native instructions and initial memory**. Specialization to the length and the image is permitted. For $N\ge17$,
$$
\max_j T_j \ \le\ T\ \le\ 6+\max_j T_j.
$$
The first inequality follows by restriction. For the second, load word zero into a fresh register and mask with 31. Since $w\ge5$ and the window starts at bit zero, all five bits are present in that one word, with their original order. The checked dispatcher uses at most four unsigned comparisons with literals, jumping straight to the entry of a program correct on the indicated image. The glue uses no store. Its two registers, or a single reused register, can be chosen fresh for the finite list of specialized programs; all of their original registers and memory therefore start unchanged. All literals fit in $w$ bits. These six steps include the load and mask. No step for deleting, repacking or copying the input is charged or needed. This argument uses the model's fixed-target binary branches and unrestricted program text. [Machine conventions](worst-labelling-clock-with-unbounded-program-text.md)

This construction resolves a witness issue in a size induction. A failed target program always fails on the image of at least one of three explicitly given quadratic maps. Even allowing a separate target program on each image loses at most six instructions in the worst one. The inequality compares four clocks **at the target length**. It supplies no lower bound for $T$ in terms of the source clock, and a full-catalog lower bound just one tick above the source would be smaller than the possible dispatch overhead. The cyclic selector language already has a uniform constant-work-per-packed-word algorithm. Its existence precludes using this family alone to prove an asymptotic superlinear ordinary SAT bound. [Source and target models](the-xor-insertion-raises-the-seven-bit-native-clock-and-stops-at-nine.md)

At the eight-to-nine-bit step, translate the four-bit block to start at source position two. The resulting images still cover the whole nine-bit target by the same local proof, and each has a verified eight-instruction solver at width four. A common program for all 512 inputs takes at most nine. The six-step bound above is only for the aligned initial block when $w\ge5$; the eight-to-nine statements are independently replayed native programs. [Eight-to-nine specialization](arbitrary-inserted-bits-at-two-inner-nine-bit-gaps.md)
