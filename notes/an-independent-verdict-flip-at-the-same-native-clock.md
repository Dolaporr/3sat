# An independent verdict flip at the same native clock

A byte RAM has a fixed input position for a selector and five further positions for data. All six original words can be chosen independently. A further physical word is fixed at the initial value 1. Freeing its high bit reverses the answer on every original input. The optimal worst-case clock is **seven executed instructions on both families**.

There is also a version on five independent payload *bits* in full byte cells. Its extra cell is ordinary zero scratch before the new bit is supplied. Both clocks are **six**. The same phenomenon on actual ASCII SAT files has an independent five-step construction. Its two address fields have a promise relating them. The theorem here removes that dependence between original words. It concerns the separate LOAD, STORE, native binary operation and binary branch model with free terminals and arbitrary finite program text. The numerical basis has 24 operations, including the modulo-count shift specified below. [Ordinary DIMACS construction](a-single-physical-sat-bit-can-leave-the-optimal-ram-clock-unchanged.md) · [Native instruction model](exact-clocks-for-two-word-sat-inputs.md)

## The two clocks

Number the 256 writable physical byte cells from 0 through 255. Address 255 contains the selector $x$. The data addresses are
$$D=\{2,4,6,64,128\}.$$
Use the two address calculations
$$u=x\mathbin{\&}6,\qquad v=(64\ll (x\bmod 8))\bmod256.$$
The modulo-count left shift is one of the native operations. Exactly one address is zero. The other, denoted $h(x)$, takes the following values.

| $x\bmod 8$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h(x)$ | 64 | 128 | 2 | 2 | 4 | 4 | 6 | 6 |

In the full-byte theorem put a byte $b_d$ at each $d\in D$ and $1+128z$ at address 0. The pinned inputs have $z=0$. All remaining cells and registers start at zero. Load $x$, form $u$ and $v$, and load $M[u]$ and $M[v]$. Add the loaded bytes modulo 256 and branch according as the sum is less than 128. This costs seven steps. The extra 128 from $z=1$ flips the verdict for every choice of $x$ and the five bytes. In the bit-payload version $b_d,z\in\{0,1\}$, the value at 0 is $z$, and the final instruction after the five loads or address calculations is an inequality comparison. Its output is $b_{h(x)}\mathbin{\mathrm{XOR}}z$.

## Five probes that cannot all be scheduled by tick four

Use just the selector settings $16,22,25,27,29$, whose respective required addresses are $64,6,128,2,4$. Set all pool bytes to zero. A correct program must read the original byte at $h(x)$ on each of these five inputs. Changing that byte leaves execution unchanged until the first such read. An overwrite beforehand erases the only difference. The argument works when cell 0 contains either fixed initial value 0 or 1.

If all five required reads occur by tick four, the original selector must also be read by then on the zero-pool runs. Before the first pristine selector read, each resolved address and numerical result is independent of the selector. If that read never takes place, or the selector is overwritten first, four ticks can touch at most four of the five required addresses. Thus the first selector read occurs on a common fixed prefix. Move it to the front with a fresh destination, run any preceding fixed instructions, and substitute the saved operand for the old destination. Preceding stores had not changed the selector. This rearrangement preserves the tick-four deadline for the five required reads. It suffices to analyze the next three instructions with $x$ available.

On the five test rows $x,0,1$ are all outside $D$. Before a store, any load returns $0$, $1$ or $x$. A load from a literal address, or through $x$ itself, returns a single literal column or the selector column across all five rows. Call a function of $x$ **unary** here if one native numerical instruction computes it from $x$ and literals, allowing $x$ as both operands.

* If the first of the three instructions is a **branch**, it makes one native comparison of the selector with a literal, or has constant outcome. With two remaining instructions on a branch, at most two fixed target addresses can be visited, unless a single unary address calculation followed by a load reaches every required address on that branch. Two consecutive loads cannot exploit their first result to reach another nonconstant target because $0$, $1$ and $x$ all miss $D$. A second branch can select between at most two fixed targets.
* If it is a **numerical operation**, let its output be $q(x)$. Two more numerical instructions do not read memory. One more numerical instruction followed by a load can read an address given by a two-operation expression. Otherwise two loads, or a branch and a load, can use $q(x)$, $x$ or literal destinations. A second load through the value returned by the first misses $D$. Accordingly either at most two fixed targets are covered, or $q(x)$ together with one fixed target covers every row. A store followed by a load still uses one of the same operands for the load address.
* If it is a **load**, it can already have touched one fixed target. Its result can be replaced on these rows by a literal or $x$. The two remaining instructions can reach at most two further fixed targets or use one unary address function. Five distinct targets exclude the fixed-target case.
* If it is a **store**, it touches no target by an original read. In the special case of two subsequent loads, the first can read one fixed target. An address obtained from its result is $0$, $1$, $x$, or the one stored payload literal. These possibilities contribute at most one other target. If the last load uses an older operand, that operand directly reaches at most one target. Other continuations allow at most two fixed targets, or one unary address followed by a load.

It remains to test three finite conditions. Can a unary function cover four of the five required addresses? Can one native comparison partition the rows into two parts, each covered by two literals or one unary function? Can two native numerical operations compute the five required addresses? All three answers are negative. There are 2,630 different first numerical columns on these rows and 16 different oriented comparison cuts. Checking the second operation in both operand orders, with a literal, $x$, or the first result as the other operand, covers 32,569,920 cases. Lean independently computes the finite sets and verifies the three exclusions. The arbitrary-program Lean proof below verifies this reduction on the pinned full-byte face. [Lean certificates](../lean/OneMoreWordWithoutAnExtraTick.lean) · [C++ enumeration](../audits/byte_selector_acquisition.cpp)

For bit payloads, a decision-changing read needs at least one later branch. A five-step solver would therefore need all five zero-pool acquisitions by tick four, which is impossible. For unrestricted byte payloads, fix $x$ and all bytes except the selected $b$. The prefix up to and including the first pristine read has the same length for all 256 values of $b$. If there is at most one tick left, its branch can distinguish only an equality, a signed or unsigned initial or terminal interval, or a constant, with either orientation. On pinned inputs the accepting values are $255$ and $0$ through $126$. They contain both unsigned endpoints and neither signed endpoint. They are neither a singleton nor its complement. A six-step solver would consequently have to acquire the required word by tick four on every line. This proves the seven-step lower bound, which carries over on freeing the pin by restriction to its original value.

## Two slow inputs differing only in one high bit

Twenty pinned inputs already have optimal clock seven. Use the five selectors above and, for each, set all other pool words to zero while the selected word ranges over $B=\{0,127,128,255\}$. For **every program correct on these twenty inputs** there is one of the five selectors and a pair of values, either $(0,128)$ or $(127,255)$, for which **both** runs require at least seven instructions. The two physical files in the pair differ in just the high bit of the selected payload word and have opposite verdicts. The selector and pair can depend on the program.

The five-address obstruction gives a selector whose selected word has not been read by the end of tick four on the zero-pool row. A correct program cannot already have overwritten that byte before reading its original value; otherwise the four inputs on this selector could never be distinguished. All four therefore follow the same prefix through that deadline. On this line the accepting bytes are $0,255$ and the rejecting bytes are $127,128$. No single native comparison of the selected byte against a constant, in either operand order or orientation, separates these two pairs. The accepting pair contains both endpoints of the unsigned order on $B$ and excludes both endpoints of the signed order. Equality and disequality cannot select exactly two of four distinct bytes. Comparing the byte to itself or two cached constants yields a constant.

If the selected word has still not been read by tick five, tick six cannot both read it and choose a data-dependent terminal. A terminal reached independently of the value would have the wrong verdict on part of this line. Otherwise tick five first reads it, leaving only one instruction through the deadline. Without a branch all four runs have the same next label. With a branch, if both successor labels are free terminals, the comparison would have to classify all four values, which is impossible. At most one branch outcome can therefore reach a terminal by tick six. Its subset of $B$ is monochromatic. It has at most one member: a monochromatic cut containing two values would contain an entire color class, and its complement would contain the other class. Thus at least three of the four do not finish by tick six. One of the two displayed disjoint opposite-verdict pairs has both members among them. This argument allows arbitrarily long correct computations after the deadline. The original seven-instruction program supplies the upper bound on the twenty inputs. [Lean check of the four-value comparison cuts and missed pair](../lean/FourPayloadsOnOneDelayedSelector.lean)

The three-tick acquisition obstruction after preloading the selector is formalized on the five zero-pool rows with sentinel 1. The Lean program model has unrestricted register and control-flow labels, real indirect loads and stores, all 24 numerical operations and arbitrary two-operand branches. It unrolls a program, including back edges, to its clocked instruction tree. Even an access to an already overwritten target cell is credited in this obstruction. If any one of the five selector settings is removed, two unsigned threshold branches and one direct load suffice; Lean checks the five deletion programs. In general any four ordered selectors admit this binary search for any prescribed destinations. The four-tick formalization explicitly renames registers and replays the old stores when it moves the first selector read. The labeled-program formalization proves that all four runs agree on control and cached words until the selected cell is read. It verifies the arbitrary-program opposite-verdict slow pair, excludes every six-step decider and runs the seven-step upper program on all twenty inputs. [Three-tick native proof](../lean/FiveSelectorThreeTickAcquisition.lean) · [First-read normalization and four-tick miss](../lean/FiveSelectorFourTickAcquisition.lean) · [Exact twenty-input clock and slow pair](../lean/TwentyInputsForceSevenNativeTicks.lean)

## Why a smaller exhaustion suggested the opposite inference

With width two, put two independent native words at cells 0 and 1. The other two cells start at zero. For each of the 65,536 Boolean functions $f$ on this complete square, let $T(f)$ be its optimal clock. Free a previously zero bit at cell 2 and use $f(x,y)\mathbin{\mathrm{XOR}}z$ as the target. On **every** one of these functions the lifted clock is strictly larger. The exact cumulative counts below concern arbitrary shared decision trees with real stores, indirect loads, 24 numerical operations and binary comparisons.

| Deadline | Original functions decidable | Functions whose lift is decidable |
| ---: | ---: | ---: |
| 2 | 22 | 2 |
| 3 | 72 | 2 |
| 4 | 4,604 | 26 |
| 5 | 64,874 | 74 |
| 6 | 65,536 | 8,194 |

The census checks the pointwise inclusion of each lifted set in the previous original set. For the last original upper bound, load both words and use two binary comparisons each to determine their values, with the truth table in program text. Four functions of original cost three have lifted cost six. One example is the 16-bit table 254, with input row indexed by $x+4y$. Three extra ticks always suffice by first loading the new bit, dispatching on it, and restoring scratch to zero before the complemented copy of the base program if needed.

For the computation, represent *all possible assignments of labels to the original sixteen rows* as one Boolean bitset. On a path domain, terminal verdicts impose compatible truth-table bits, with the labels reversed on the upper $z$ layer. A numerical, load or store choice contributes its feasible set. At a branch, intersect the feasible-table sets of its two successors, since the same function has to work on both, then take the union over instruction choices. Finite program text can implement the resulting decision tree with new destinations for each produced word. Discarding dead stores and previously available results preserves the clock. The first nonconstant physical read can move to the front across any fixed prefix, retaining fixed scratch writes and substituting fixed register values. The width-two counts use exhaustive Python. The width-eight exclusions use separate C++ and Lean programs. [Complete width-two census](../audits/two_bit_xor_lift.py)

The increase at width two is genuine. The byte examples exhibit a specific way it fails to persist. A base program already has to distinguish which native address supplies its data. The same sequence of paid instructions can use a newly independent bit stored at the other address. This counterexample addresses a proposed induction across instances. It gives no unrestricted asymptotic SAT lower bound.

## Moving one bit while keeping the native word width two

The strict increase for all functions of two full words depends on their placement. Keep exactly four independent original bits on the same two-bit architecture. Put a full word $x$ in cell zero and independent low bits $y,v$ in cells one and two. Cell three is initially zero on the original family. The lift writes the independent bit $z$ there. The truth table with row index $x+4y+8v$ and mask 6495 represents
\[
 f(x,y,v)=\neg\bigl((\mathrm{low}(x)\land y)\lor([x\in\{1,2\}]\land v)\bigr).
\]
Both $f$ and its lift $f\mathbin{\mathrm{XOR}}z$ have optimal worst-case clock **six**. This program attains it, with comparisons as native instructions and with an immediate verdict on each terminal comparison.

    r = LOAD [0]
    s = LOAD [r]
    if signed(s) < signed(r):
        a = LOAD [2]
        b = LOAD [3]
        return a == b
    if 2 < r:                         # unsigned
        a = LOAD [1]
    else:
        a = LOAD [3]
    return s == a

On all 32 assignments the program returns the claimed function. Under the pinned promise it executes the same code. The full native census allows arbitrary program text, new register destinations, branches, computed reads and writes, and all 24 numerical operations. It realizes 15,384 original truth tables within five instructions. Exactly 3,322 lifted truth tables fit six instructions. Ten lie outside the original five-instruction set, with masks 6495, 15182, 19513, 26280, 28200 and their 16-bit complements. Each has exact clock six on both promises, since restricting a lifted program to the original inputs retains its clock bound. This calculation gives a width-two instance of the failed clock induction before increasing the machine word size. [Reproducible census and explicit program check](../audits/moving_one_bit_between_two_bit_words.py)
