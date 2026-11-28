# One XOR raises the seven-bit native clock to eight, and the next insertion stops the increase

Let $C_L$ be the complete $L$-bit cyclic selector catalog. Its SAT verdict is positive precisely when the selected mask has a cyclically adjacent pair of zeros. These selectors parametrize a fixed SAT clause construction. The length $L$ counts selectors. The clock is the least worst-case number of **executed** native instructions over programs correct on the specified set of packed masks. The RAM supports 24 binary numerical operations, writable random-access memory and unrestricted program text; its word width is $\lceil\log_2 L\rceil$. [Catalog, native model and connection to formulas](a-shared-nine-step-obstruction-and-the-next-native-width.md)

Number source bits from the least significant one, and define the linear map over $\mathbb F_2$
$$ I(a,b,c,\ldots)=(a,a\oplus b,b,c,\ldots). $$
It keeps all source bits and changes only the edge between the first two. If the old edge has two zeros, both new edges have two zeros. Otherwise neither new edge does. Thus it is injective and preserves the answer on **every** cycle. The following are worst-case clocks on the actual images.

| Source family | Source clock | Image family | Image clock |
| --- | ---: | --- | ---: |
| All 64 six-bit masks | 6 | Their 64 seven-bit XOR images | 7 |
| All 128 seven-bit masks | 7 | Their 128 eight-bit XOR images | **8** |
| All 256 eight-bit masks | 8 | Their 256 nine-bit XOR images | **At most 8** |

The first row is the previous full six-bit result. The second gives a finite size-increase theorem with one explicit algebraic map. Some image escapes every seven-instruction program, even if that program is specialized to this image. An eight-step program classifies the image. In fact every correct program takes at least eight on an image of each verdict: if one verdict were always fast, truncation at seven ticks to the other verdict would decide the whole image. The third row rules out propagating the same strict increase at the next canonical word width. [Six-bit source and first XOR transfer](a-strict-clock-increase-under-one-bit-cycle-subdivision.md) · [Unrestricted eight-bit clock](eight-instructions-for-the-complete-eight-bit-cycle.md)

## Why seven instructions fail on the eight-bit images

At length eight the three input words are $x,y,z$, with $z$ using just two bits. The 128 images are exactly the product $x\in\{0,3,5,6\}$, $0\le y<8$, $0\le z<4$. Deleting the second bit recovers the source. The [Lean image and program checks](../lean/EightCycleXorImageProgram.lean) verify this equality, all 128 verdicts, injectivity and a direct-load/comparison program using at most eight instructions.

Suppose a seven-tick program worked on that product. If its first two steps directly load distinct input words, the following checks pre-supply those two registers and still give it five further ticks. Each listed subfamily defeats every continuation, including branches, arithmetic operations, indirect loads and stores.

| Words available after two ticks | Size of the rejecting subfamily |
| --- | ---: |
| $x,y$ | 50 |
| $x,z$ | 52 |
| $y,z$ | 61 |

Every mask in each subfamily belongs to the XOR image. To reproduce a preloaded test using the existing suffix verifier, feed it the AND of two immediate zeros as a state initializer. Zero is already available, so this does not change the state. The verifier then grants the full five ticks. [Physical masks and native replays](../audits/eight_cycle_xor_transfer.py)

With no input read in the first two steps, pin $x=3$. The original 32-row fiber survives intact in this image. The [initial-memory exhaustion](eight-instructions-for-the-complete-eight-bit-cycle.md#the-first-two-instructions) already excludes a five-step continuation for all 526 scratch dictionaries obtainable by two initial writes. Erasing an unread input word first fails on opposite-verdict images differing only in that word. If the first store is to scratch and the second instruction directly reads an input word, those operations commute. Hence it suffices to account for one read followed by any operation that has yet to supply a distinct raw word.

* **Read $x$ first.** Pin it to 3, keeping its full fiber. An instruction using only its value and constants produces no new varying register on that fiber, and an indirect load through $x$ reads scratch. The complete five-tick checks allow a constant store to the known address or any scratch address. Overwriting an unread varying word destroys an opposite-verdict pair.
* **Read $z$ first.** On $z=1$, the 32 remaining rows exclude five ticks both with unchanged memory and after each possible single constant store. The indirect load from address $z$ requires separate treatment because 1 names an input word. On the 64 rows with $z\in\{2,3\}$ this precise load, followed by five further ticks, fails. The program must choose that operation before seeing its result. The other direct loads either supply a distinct original word or supply a known value.
* **Read $y$ first.** A comparison involving only $y$ and immediate operands has a branch containing all rows of either its low quartet or its high quartet. Each quartet alone defeats five ticks with $y$ available. Repeated and scratch loads add no information there, and on the high quartet a register-indirect load through $y$ addresses an initially zero scratch cell. Stores to a not-yet-read word, including a store to address $y$ at $y=2$, merge explicit opposite-verdict inputs. For the remaining six fixed addresses, the high quartet excludes all nine data operands at each address. A unary numerical operation can supply one of 161 distinct word-valued columns as a function of $y$. On one of six explicitly tested subsets, 121 of them reduce to a literal or to $y$. The other 40 are checked through their actions on finite slices, with every additional suffix instruction charged. [Middle-word case and exhaustive numerical checks](../audits/eight_cycle_xor_middle.py)

These cases account for arbitrary first instructions: before a read, operands and control choices are constant; after exactly one read only that input word and constants are available. Inputs and scratch have the same initial layout as in the full-catalog proof. Copies and arbitrary register destinations are covered by retaining every available column. The general normalization to finite execution trees and the correctness argument for the exhaustive suffix routine are given with the earlier census. The machine lower bound is computer-assisted. Lean checks the encoding and executable upper bounds. [Semantics of the native census](a-strict-clock-increase-under-one-bit-cycle-subdivision.md#exhaustion-of-all-small-executions)

## Where this induction fails

At nine bits the canonical native word width becomes four. Load all three input words. A bounded tree of arithmetic operations and comparisons then classifies the 256 images of $C_8$ in at most five further ticks. Its exact histogram is 61 inputs at seven ticks and 195 at eight. The subset descended from the original 128 seven-bit masks also fits: 31 at seven and 97 at eight on this program. These counts establish an upper bound on the optimal clock, which is enough to rule out the required strict rise to nine on these images. [Lean program and both complete replays](../lean/NineBitXorImageUpper.lean)

There is also a difference between restarting at a complete catalog and carrying the same witnesses. Apply $I$ twice to the **same 64 six-bit masks**. The first image has exact clock seven. Its 64 eight-bit descendants also have exact clock seven: a seven-step direct program suffices, and the full native six-step search fails on those rows. Hence the first two strict increases in the table cannot be concatenated on those same 64 ancestors. [Two-insertion clock audit](../audits/twice_subdivided_six_bit_clock.py)

For any number of repeated insertions at the first gap the original bits are still present. Only the first old bit $a$ and the second old bit $b$ determine the newly emitted bits. The inserted bit next to $a$ alternates between $a\oplus b$ and $b$; the remaining old suffix is copied. The cyclic predicate on the entire unrestricted selector catalog also has a constant-work-per-packed-word algorithm. This family therefore cannot support an asymptotic superlinear lower bound for ordinary encoded SAT. A different family must force an unbounded time-to-input-length ratio for each fixed globally correct RAM program.
