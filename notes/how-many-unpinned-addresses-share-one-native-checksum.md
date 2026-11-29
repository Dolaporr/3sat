# Recovering several unpinned SAT addresses from one native word

The [single-residual construction](cancelling-hidden-addresses-in-batches-of-sat-words.md) extends to a growing number of unknown data labels. A single XOR of displayed selector words suffices on infinitely many ordinary proper DIMACS promises with $k$ independent pins and $s=k/32$ old payloads per block. At a fixed physical length the optimum unrestricted RAM clock on the lifted promise exceeds the optimum on the pinned promise by at least $7k/32$ **per block**, totaling $\Omega(N/\log N)$. The positions of the old labels in their lists may be arbitrary. If a permutation-invariant summary instead confuses two possible residual sets, recovering the verdict can require rereading almost the entire list even when all payload values are free.

## A sharp reread cost

Suppose every selector list is a permutation of a fixed set $Y$ of pins and one of two different residual sets $S,T$ of the same cardinality $s$. Let $m=|Y|+s$ and $r=|S\setminus T|$. Suppose the persistent state of an earlier phase depends on the list only through a permutation-invariant summary and that the two residuals yield the same summary. This includes any scratch words or written copies available to the next phase. Give the next phase all payloads for free. Fix them to zero except for one member of $S\mathbin\triangle T$, whose value is one. The two residual verdicts differ.

The exact worst-case number of distinct original selector queries needed on this two-candidate promise is $m-r+1$. Answer the first $m-r$ distinct selector queries with the distinct common labels, in discovery order. The remaining positions can still contain the exclusive labels of either candidate. Repeated queries and additional reads of the already supplied payloads cannot distinguish the completions. Conversely, inspect successive list entries until an exclusive label appears. At most $m-r$ entries can be common. No bounds on subsequent computation or workspace enter this query proof. In a physical file with four separate copies of each selector, learning each new logical answer still costs an original word LOAD.

For example, with three ordinary decimal digits in a word, the pair 164, 167 has precisely the same raw ASCII XOR as 165, 166. With 64 pins this gives **65** necessary selector rereads after retaining only that raw checksum. The audit constructs opposite-verdict proper DIMACS files for these two residuals. An order-dependent state that records where an exclusive label occurred falls outside this assumption. [Physical and minimax checks](../audits/hidden_address_residuals_and_tiers.py)

## A working code for a positive fraction of residuals

In each block let $m=k+s$ selectors give a permutation of the $k$ pin labels $Y$ and a size-$s$ subset of an old pool $D$ with $L=m+2s=k+3s$ labels. Each label's variable carries a separate arbitrary bit. The block output is the XOR of the bits for all selected labels. Combine the block outputs by XOR.

On every block of one actual pinned run, a correct lifted solver must query at least $m+s$ distinct selector or old-data coordinates. Answer newly discovered selectors with the $k$ pin labels first. Subsequently answer with distinct data labels not previously selected whose payloads have not been queried, while this is possible. Give every payload answer zero. If fewer than $m+s$ total selector and data coordinates have been queried in a block, at least $s+1$ pool payloads are unqueried. Before its final selector is known there is room to complete the list with some still-unselected and unqueried data label. Flipping that datum in one of two consistent completions reverses the verdict. After all $m$ selectors are known, all $s$ distinct selected data bits have to be queried. If the query count already reached $m+s$, complete the remaining answers consistently in any order. Independent block adversaries work simultaneously.

All $k$ pin words must also be loaded and used on this run, since flipping any one reverses the verdict. Raw full ASCII words cannot address the selected physical input cells at these sizes. The original-load simulation and two-operand charge in the single-residual proof therefore give at least $m+s+k=2m$ selected original LOADs per block and at least another $k/2$ instructions per block in aggregate.

Choose a common suffix length $L$ decimal digits. Give each data label an $L$-digit string with one digit 1 and all others 0. Give the pins different strings outside that set, for example distinct strings with two digits 1. The full variable name starts with the block's fixed nonzero decimal prefix, so leading zeros in its suffix are ordinary inner digits. Align the suffix inside one physical word and use spaces for the remaining bytes of that word. XORing the selector words, then the known sum of all pin codes, leaves the raw XOR of the $s$ selected data codes. Subtracting the common ASCII background gives their membership vector in separate byte positions. In particular, different sets give different native words.

At a fixed length a comparison tree among the $\binom{L}{s}$ possible checksum values has depth at most $\lceil\log_2\binom{L}{s}\rceil$. Each leaf names the $s$ data sign addresses. Two instructions per sign (a direct LOAD and a comparison) suffice, with the output parity carried in the control. Counting the $m$ selector LOADs and $m$ XORs, the resulting clock gap per block is at least

$$
\frac{k}{2}-\left\lceil\log_2\binom{k+3s}{s}\right\rceil-2s.
$$

Take $k=32s$. Since $\binom{35s}{s}\le(35e)^s<2^{7s}$, the gap is at least $7s$. This is a claim about arbitrary finite program text at each length. No uniform implementation of the whole comparison tree within that same clock is assumed. [Lean clock deduction](../lean/HiddenAddressTierCosts.lean)

The physical formula uses the single occurrence of a sign to set each labelled variable and the four proper clauses for each XOR gate. All $m$ selectors have separate four-word groups of copies. A block has $6k+7s$ rows. As before the header, seven anchor rows and two initial/final state rows use 160 words altogether; allot 16 native words per row. For native width $w_t=16t$, let

$$
s_t=\left\lfloor\frac{\log_{10}w_t}{100}\right\rfloor,\quad
k_t=32s_t,\quad B_t=\left\lfloor\frac{2^{w_t-1}}{128w_t k_t}\right\rfloor
$$

for sufficiently large $t$. The one-hot suffix length $35s_t$ is $o(w_t/8)$, and $10^{35s_t}\le w_t^{0.35}$. Choose a common-length decimal block prefix ranging from $10^{\operatorname{digits}(B_t)}$ upwards. All label IDs are then $O(B_t w_t^{0.35})<N_t$, with disjoint state IDs also below $N_t$ for large $t$. The name length is at most $\log_{10}N_t+O(1)$, so the 16-word fields fit as in the singleton construction. At

$$N_t=(160+16(6k_t+7s_t)B_t)w_t,$$

the actual coefficient-one rounded width is $w_t$: the ratio $N_t/2^{w_t-1}$ tends to $16(6+7/32)/128$. Thus $k_tB_t=\Theta(N_t/\log N_t)$ and $s_t$ tends to infinity. All selected variables, gate states and anchors in a clause are distinct. Variable IDs containing long decimal suffixes are encoded in full.

A smaller example uses actual 32-bit words. Take 48 pins, two unknown labels and a pool of 54. Encode each $a=0,\ldots,53$ by the four octal digits for $(a,a^3)$ over the six-bit field with modulus $z^6+z+1$. These digits are also legal decimal characters inside the variable name. For unequal $a,b$, the sum $d=a+b$ is nonzero. The cubic sum and $d$ determine $ab=(a^3+b^3+d^3)/d$, hence the unordered roots $a,b$. The audit independently checks all 1,431 unordered pairs have different actual ASCII-word XORs, decodes them using at most 11 comparisons and checks the SAT answers against MiniSat. The resulting bound is a gap of at least nine native instructions per block. [Executable examples](../audits/hidden_address_residuals_and_tiers.py)
