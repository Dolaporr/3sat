# A degree-five polynomial raises the complete seven-bit RAM clock to eight

There is an explicit injective Boolean polynomial map $P:\{0,1\}^7\to\{0,1\}^8$ with all three properties below. The input is the packed cyclic selector used in the finite native RAM; both seven- and eight-bit inputs use three-bit words.

* On **all 128** source masks $P$ preserves the cyclic SAT verdict. The best native worst-case clock on the source is seven.
* On **exactly those 128 images**, every correct native program needs eight instructions in the worst case. This includes computed addresses, stores, arbitrary program text and every native opcode. An eight-step program works on every image.
* The same seven-to-eight substitution can be made on any seven consecutive bits of **every longer cycle**. It remains injective and preserves the verdict with any exterior path. Its exact polynomial degree is five over $\mathbb F_2$.

The previously tracked sixteen inputs behave differently: every fixed-position insertion keeping their old bits has an image clock of at most six. This theorem starts with the full seven-bit cube, allows the seven old positions to change, and proves a lower bound on the resulting images. [Previous finite clocks and sixteen-input maps](a-strict-clock-increase-under-one-bit-cycle-subdivision.md)

## Choosing the images to retain hard inputs

The [complete eight-bit lower bound](eight-instructions-for-the-complete-eight-bit-cycle.md) considers two kinds of possible prefixes of a seven-tick program. For the prefixes that have yet to load two distinct input words, retain a smaller specified set of masks in each fixed-word fiber. Their union has 58 elements. All the one-store memory cases and all 526 initial scratch dictionaries still reject five-tick continuations on these restrictions. The six opposite-verdict pairs witnessing loss of an unread word remain. The [prefix audit](../audits/eight_cycle_initial_reads.py) exposes these exact lists as its compact mode.

For prefixes loading two distinct words, use a **single set of 64 masks**, identical for each of the three unordered pairs. Give the machine both words and all five remaining instructions. It cannot classify these 64 masks starting from any of the three register pairs. The [suffix audit on the actual images](../audits/eight_cycle_degree_five_transfer.py) verifies the negative results and that every one of the retained masks is printed in the mapping table. The union of the prefix and suffix witnesses has **94 distinct masks**, of which 25 are covers. The full eight-tick program supplies the upper bound. Truncating all unfinished paths to one verdict at tick seven shows that any correct program exceeds seven on an image of each verdict. [Verified upper program](../lean/EightCycleArithmeticProgram.lean)

To embed all 94 witnesses without depending on the rest of a longer cycle, distinguish paths with an internal $00$ from paths with every internal edge covered. For a covered path keep its two endpoint values in physical bit order. The counts are small enough to choose distinct images class by class:

| Path class | Seven-bit source masks | Required eight-bit witnesses |
| --- | ---: | ---: |
| An internal $00$ | 94 | 66 |
| Covered, ends $00$ | 5 | 3 |
| Covered, ends $01$ | 8 | 7 |
| Covered, ends $10$ | 8 | 5 |
| Covered, ends $11$ | 13 | 13 |

Add unused eight-bit paths in their respective classes until all source rows can be matched. The selected set in the certificate has XOR zero. Match source and target within each class, then swap images within disjoint pairs of same-class sources to lower the polynomial degree. In the Boolean polynomial representation the sole degree-seven coefficient equals the XOR of all images. Once it vanishes, the seven degree-six coefficient words are the seven binary sums $\bigoplus_{x:x_j=1}P(x)$. These are eight-bit vector equations. Swapping the outputs $a,b$ of a pair of inputs $u,v$ changes the seven sums by $(u\oplus v)\otimes(a\oplus b)$. Disjoint swaps can be chosen by solving a linear system over $\mathbb F_2$. In this construction its rank was 56. Direct Möbius inversion on the final table verifies all coefficients of degrees six and seven are zero; the coefficient word on support mask 47 is 133, so the degree is exactly five. [Explicit table and Lean checks](../lean/EightCycleDegreeFiveTransfer.lean)

An internal uncovered edge forces the verdict for the whole cycle on either side of the substitution. Otherwise both paths are internally covered and their two endpoint values agree. Keeping the exterior fixed preserves its internal edges and the two joins. When the exterior has no vertices, the single closing edge also has the same endpoints. A decoder inverts the finite table on the substituted block and copies the exterior, proving injectivity at every length.

## What survives a second application

Applying the map repeatedly to the leftmost seven positions retains state $T(x)=P(x)\bmod128$ and emits the high bit of $P(x)$ to the exterior. All 128 states satisfy $T^{38}(x)=T^{14}(x)$, and some state has $T^{37}(x)\ne T^{13}(x)$. Thus emissions from that fixed end repeat with period dividing 24 after 14 iterations. The endpoint-preservation theorem itself has no iteration limit. The eight-tick lower bound above concerns the first application to all 128 source masks. No growing time bound follows on the iterated images. The entire cyclic selector predicate has a uniform constant-work-per-packed-word algorithm, and the unrestricted worst-case SAT time question remains open.
