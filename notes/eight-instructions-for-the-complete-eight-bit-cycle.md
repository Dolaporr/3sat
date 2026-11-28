# The complete eight-bit cycle has exact unrestricted native clock eight

On all 256 eight-bit cyclic selector masks, every correct program on the finite three-bit-word RAM executes at least eight instructions in the worst case. A program attaining eight uses three direct loads followed by at most five word operations and comparisons. At seven selector bits the corresponding minimum is seven. The eighth bit thus increases the minimum on the complete catalogs even though every fixed-gap insertion lowers the clock on the previously tracked sixteen rows. These counts use the selector encoding: a mask is accepted as SAT when it has adjacent zero bits on the cycle. They count executed instructions on a finite domain. [Seven-bit lower and upper bounds and the shared sixteen-row suites](a-strict-clock-increase-under-one-bit-cycle-subdivision.md)

The input words are $x=f\bmod8$, $y=\lfloor f/8\rfloor\bmod8$, and $z=\lfloor f/64\rfloor$ in addresses 0, 1, 2. Addresses 3 through 7 start at zero. All addresses are writable. Code and register destinations are unrestricted. A load, a store, a binary numerical opcode or a comparison costs one tick. The 24 numerical opcodes include the multiplication, shifts and division conventions of the [native census](../audits/small_cycle_word_ram_census.cpp). Return labels can give either answer at zero cost. Complementing all return labels exchanges SAT with the predicate that every edge is covered.

## The first two instructions

Suppose a program finishes in at most seven ticks. If it writes an input word before reading it, two files differing only in that word can become identical despite having opposite verdicts. For a write after reading a different word, the following pairs also keep the previously read word fixed to 3.

| Fixed word | Word overwritten | Opposite-verdict file masks |
| --- | --- | --- |
| $x$ | $y$ | 67, 91 |
| $x$ | $z$ | 27, 91 |
| $y$ | $x$ | 88, 91 |
| $y$ | $z$ | 26, 218 |
| $z$ | $x$ | 208, 213 |
| $z$ | $y$ | 194, 218 |

If the first two steps perform no input read, any initial scratch writes leave at most two nonzero scratch cells. Pin $x=3$. There are $1+5\cdot7+\binom52 7^2=526$ possible scratch dictionaries. On each of those initial memories, five more ticks fail on the 32 files in the fiber. All register values computed through such a prefix are constants and the census already supplies every immediate.

If just one input word is read, pin it to 3. Comparisons involving it now have fixed outcomes. Numerical operations on it and constants also produce constants. There is room for at most one store. A store to an unread varying word loses one of the pairs in the table. Allow every value at the already-read address and at every scratch address. For each of $x,y,z$ this gives $6\cdot8$ tests and includes unchanged memory. None permits a five-tick continuation. When the second instruction is a register-indirect load addressed by the first word, that address is 3 on this fiber. It reads scratch instead of a second varying input word. The same observation covers a second load from a constant scratch address or a repeated address. If the first instruction was input-independent, the address of the first actual input read is fixed and the same fiber reasoning applies. Thus the only remaining prefixes load **two distinct original words directly**. [Initial-fiber verifier](../audits/eight_cycle_initial_reads.cpp) · [All scratch cases and opposite-verdict pairs](../audits/eight_cycle_initial_reads.py)

## Different short witnesses for different next instructions

For each of the three unordered pairs of loaded words, retain both registers, provide all eight immediates, and keep the original input and scratch memory. Enumerate every third numerical operation, comparison, load and store in that state, identifying identical effects on all 256 files. Two fixed sets of 64 input masks suffice for the tests. For each effect, test ordinary subfamilies of at most 64 files. An operation is excluded as soon as one such subfamily cannot be completed in four further ticks. For a comparison it suffices to exclude one of its two subdomains with the verdict supplied by the underlying file. The witness files can depend on the operation: a program must choose that instruction before learning any branch outcome from it. Unconditional no-ops can be counted or deleted without weakening the lower bound.

| Initially loaded words | Enumerated next effects | Only possible next load after excluding other effects |
| --- | ---: | --- |
| $x,y$ | 502 | Load $z$ |
| $x,z$ | 445 | Load $y$ |
| $y,z$ | 445 | Load $x$ |

On the first set the three pair cases retain three, two and two effects respectively. On the second set even the final direct load fails the four-tick continuation test for each pair. For an independent check one can grant that last load and examine every fourth effect. Register names and the order of the direct loads have no effect on the available numerical columns. After those three loads the program would have four ticks left. An independent enumeration gives 730 possible fourth effects. The first restricted test excludes all except the comparison $1<z$. A second restricted test excludes that comparison as well. This exhausts the seven-tick hypothesis, with conditional branches, computed addresses and stores included throughout each suffix. [Enumerating effects and replaying the restricted tests](../audits/eight_cycle_suffix_exhaustion.py) · [Native continuation checks](../audits/eight_cycle_suffix_exhaustion.cpp)

The row-state search retains the complete register columns and writable memory on the tested rows. Each comparison must have successful continuations on both children. A load, store or numerical operation has a single successor. Fresh register destinations suffice for the unrolled programs as they retain all old values. Impossibility on a subset implies impossibility on the full required domain regardless of how the rest of the program is chosen. This explains why different subsets at different prefixes can establish a full-catalog lower bound even when an individual subset admits a shorter program. [Detailed native search semantics](a-strict-clock-increase-under-one-bit-cycle-subdivision.md#exhaustion-of-all-small-executions)

The union of the three fixed-word fibers and the two suffix test sets contains 155 masks, including 44 covers. All prefix witnesses lie in these fibers. Thus even this particular subset has exact clock eight. For any correct program there is both a SAT mask and a cover mask in the subset on which it exceeds seven ticks. Otherwise truncating every live path at tick seven to the opposite verdict gives a seven-tick classifier.

The [Lean upper program](../lean/EightCycleArithmeticProgram.lean) verifies all 256 verdicts and charges every executed operation. It takes seven ticks on 69 masks and eight ticks on the remaining 187. The lower bound above is a computer-assisted proof with C++ and Python replays. If attention is restricted to direct loads and comparisons, an independent exhaustive recursion rejects eight ticks and accepts nine. [Direct-load and comparison census](../audits/direct_comparison_eight_cycle.py)

A [degree-five polynomial substitution](a-degree-five-block-rule-raises-the-complete-seven-bit-clock.md) carries the full seven-bit catalog to an actual 128-row subset of exact clock eight. It also preserves the two path endpoints whenever its internal edges are covered.

The complete clocks at two through eight selector bits are therefore $3,4,4,6,6,7,8$. This is compatible with the uniform program that decides arbitrary-length cycles in a constant number of operations per packed word. The calculation supplies neither an unbounded increase per physical input bit nor a superlinear time lower bound for ordinary SAT.
