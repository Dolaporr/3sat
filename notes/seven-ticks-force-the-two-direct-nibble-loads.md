# A seven-tick nine-bit classifier would start by loading both full nibbles

The physical cells are \(x,y,z\) in addresses 0, 1, 2. The first two are four-bit words and the last is a bit. The other 13 cells start at zero. Every load, store, comparison and numerical instruction costs a tick. Both indirect addresses and arbitrary program text are allowed. For coverage of the nine cyclic selector bits, existence of any classifier with worst-case clock seven implies existence of one beginning with the two direct reads of \(x,y\), in either order, on **all 512 files**. Its remaining five ticks must handle the tail and decide the verdict. This implication also holds for the complementary SAT verdict. The reduction covers initial stores, computed addresses, comparisons and the 24 native numerical operations. [Native model and coverage](eight-instructions-for-the-complete-eight-bit-cycle.md)

## Two input words still unseen

Fix one of the full nibbles and make its value public. The other full nibble and the tail vary, giving 32 rows. An initial block before the first varying read has only constant registers and follows a fixed branch. Any surviving writes use fixed addresses and values. Both unknown input words are essential on the cases below, so neither may be destroyed. Move their first genuinely varying direct read ahead of those constant writes. It suffices to test the indicated first read on clean physical memory followed by up to four native instructions.

| Public fixed word | First varying read | Exact minimum ticks from the fixed-word state |
| --- | --- | ---: |
| \(x=6\) | \(y\) | 6 |
| \(x=6\) | \(z\) | 5 |
| \(y=11,13,15\) | \(x\) | 6 |
| \(y=11,13,15\) | \(z\) | 6 |

The five-tick tests use the full 32-row domains. Every case requiring six has an upper bound obtained by reading both unknowns in the specified order, dispatching on the tail, and using at most three comparisons for the one-nibble cofactor. In particular the 16-bit accepting set A8A0 has a three-comparison tree. As a function of the remaining nibble it has no two-tick implementation after the original read while at most four other cells have been prepared. In a seven-tick run this forces the \(y\) read by tick four when \(x=6,z=1\), and the \(x\) read by tick four when \(y=11,z=0\). [One-nibble deadlines](nine-bit-pinned-tail-from-actual-memory.md) · [Two-variable and prefix audit](../audits/seven_tick_raw_pair_normalization.cpp)

The first genuinely varying original read can be taken first. Constant computations and branches specialize before it. Earlier constant writes cannot destroy an essential original input, and every remaining such write commutes with that first read. A start with the tail is impossible at seven ticks because specializing its value deletes the first tick on the whole cofactor, whose six-tick physical classification is already excluded. A register identical on an entire node to a previously available operand can be substituted in the rest of that node's tree. When a native comparison chooses between two such aliases, it can take the place of a numerical instruction, with a specialized continuation on each side. [Seven-tick pinned floors](nine-bit-pinned-tail-from-actual-memory.md)

## Starts with the second physical nibble

Suppose tick one reads \(y\). Fix \(y=11\). Deleting that first read already consumes the entire one-tick margin above its native six-tick floor. Until some \(x\) or \(z\) value is seen on this slice, every ALU, comparison or scratch load would delete a second tick. Thus only stores can occur until a genuinely varying read. At that point all available address operands are literals or \(y\). On the fixed slice \(y=11\), so the actual instruction must read literal 0 or literal 2. No fixed-address write to either unknown cell before that read is possible on the full domain.

A literal tail read is excluded on \(y\ge3\): stores through \(y\) cannot touch address 2 there. Specialize the tail and delete the read, obtaining a six-tick classifier beginning with \(y\), which the pinned-floor audit excludes even on this restricted domain. Thus the literal read must be \(x\). It occurs by tick four on \(y=11,z=0\), so at most two stores precede it.

On \(y=11\), the fixed-value first-store census tries all 224 choices of one prepared known cell, including its actual original value. Only writing a nonzero word at address 4 or 5 permits the remaining five-tick fixed-\(y\) task; only \(x\) can be the first varying read in those cases. In particular the first store cannot address \(y\). If there is a second store through \(y\), it writes address 11 on this slice; the subsequent \(x\) read is tick four. None of the \(2\cdot15\cdot16=480\) states obtained by preparing 4 or 5 and then 11 admits the three-tick remaining continuation, even with all literals and the complete patched memory. Consequently every surviving initial store has a fixed address different from 0. The \(x\) read is pristine on **every** file and commutes to tick two.

## Starts with the first physical nibble

Now suppose tick one reads \(x\). A direct second read of \(y\) already has the required form. A read of the tail wastes a tick on a full pinned cofactor. A read through \(x\) returns zero throughout the pinned \(x\ge3\) case and is likewise excluded by the restricted pinned floor. Fixed scratch and repeated input reads are redundant.

For a second numerical instruction, write its value as \(f(x)\). Fix \(x=6\) and delete the first read and this constant calculation. Only five ticks remain. The next varying read must be \(z\), since taking \(y\) first requires six ticks on this slice. On \(z=1\) the still-unknown \(y\) must nevertheless be read by tick four. It follows that tick three must immediately read \(z\) on \(x=6\), and tick four must read \(y\) on \(x=6,z=1\).

The literal tail address at tick three would again be redundant on a complete pinned domain. Thus tick three is a load through \(f\), with \(f(6)=2\). Of the 261 canonical unary ALU columns remaining after comparison substitution, exactly 28 have this value. If \(v=\mathrm M[f]\) is the result, tick four's address can only be literal 1 or \(v\), since \(x=6,f=2,v=1\) on the forcing rows. All 28 through-\(v\) continuations have a three-tick obstruction on actual files. With a literal read of \(y\), supply \(x,y\) in the first two ticks and replay the intervening computations without the now redundant read. No write has occurred.

For a second comparison the same two deadlines apply on the child containing \(x=6\). Tick three there must load literal \(z\), and tick four must load literal 1 or use the just-read \(z\) as its address. Testing the two continuations excludes 40 of the 41 canonical comparison partitions. The remaining partition isolates \(x=6\). On \(x\ne6\) this comparison has a fixed outcome, so deleting it and specializing \(z=1\) yields a six-tick physical classifier beginning with \(x\). The restricted pinned audit excludes all 1,134 required raw-four cases and all 558 second effects on this domain. Hence this last comparison also fails.

It remains to consider an initial sequence of stores after the \(x\) read. The operands before the first nonstore are literals and \(x\). An ALU or comparison following the writes can precede them, using the cases above. A fixed load from any already-known cell, including initial \(x\), has an old-operand value on each side of the native comparison \(x=k\): the last fixed store to \(k\) or matching store through \(x\) supplies it, with the initial cell as fallback. Move this comparison before the writes and substitute the operand on each side. A load through \(x\) after any positive number of writes is constant on \(x=6\). Deleting that load and the first read leaves five ticks from the public-6 state, so the first varying word would have to be \(z\). But \(z\) would then be read no earlier than tick four and \(y\) no earlier than tick five, contradicting the hard \(z=1\) line. A first literal tail load after writes is redundant on the pinned \(x\ge3\) restriction, where stores through \(x\) cannot have changed it.

The remaining load is literal \(y\), by tick four. If all preceding stores have fixed addresses then none could have touched the unread \(y\), and the load commutes to tick two. Otherwise at least one preceding store is through \(x\). Fix \(x=6\). If there is just one store, it targets cell 6. A zero write can be deleted, leaving a five-tick algorithm whose first varying read is \(y\). For all 15 nonzero values, the audit excludes four further ticks after reading \(y\) on the patched memory. If there are two stores whose net effect changes at most one cell, one literal write suffices to recreate their visible state; the same five-tick ordered obstruction applies. If two distinct cells really change, one is scratch cell 6 and the other is one of the 13 known cells different from 6, 1 and 2. Their changed values have 15 choices each. All \(15\cdot13\cdot15=2,925\) patched states fail the required three-tick continuation after the \(y\) read. This excludes the last way a dynamic store could interfere with moving that direct read.

## Replay

The two-variable and scratch checks use complete 32-row slices. For a forced prefix on a larger set, failure on one actual subset suffices. The only surviving terminal test on the exceptional comparison's 32-row branch is retained and handled by its other child. Build and run from the repository root.

```sh
c++ -O3 -std=c++17 -Wno-return-type -Iaudits audits/seven_tick_raw_pair_normalization.cpp -o /tmp/seven-raw
/tmp/seven-raw lines
/tmp/seven-raw x-preparations
/tmp/seven-raw y-single
/tmp/seven-raw y-double
/tmp/seven-raw x-patches
c++ -O3 -std=c++17 -Wno-return-type -Iaudits audits/pinned_nine_bit_clock_from_memory.cpp -o /tmp/pinned-clock
/tmp/pinned-clock --raw-four 1 0 0xffbf 0 1
/tmp/pinned-clock 1 0 0 1 0xffbf
```

For both tail values and both first addresses, the same two pinned commands with value mask \(\mathtt{0xfff8}\) reproduce the \(r\ge3\) restrictions used in the store argument. The preceding reductions establish a finite normal form. Deciding whether a five-tick continuation exists from initial registers \(x,y\) on all 512 files requires the separate direct-prefix exhaustion.
