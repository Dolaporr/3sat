# The full nine-bit native cycle takes at least eight ticks

For the complete 512 physical nine-bit selector files, every correct four-bit native RAM classifier executes at least **eight instructions** on some file. The machine has all 24 specified numerical operations, an arbitrary static program, unlimited registers in the unrolled model, computed reads and writes, and all 16 writable cells. The existing dispatching program uses at most nine instructions. The resulting interval for the unrestricted finite clock is \([8,9]\). The nine bits encode the varying selector of a fixed SAT template. [Model and encoding](eight-instructions-for-the-complete-eight-bit-cycle.md) · [Nine-tick upper program](five-ticks-after-pinning-the-ninth-cycle-bit.md)

The seven-tick prefix theorem reduces every candidate, including those with data-dependent reads or early stores, to one starting with both full nibbles \(x,y\) in registers after two ticks. Five further ticks would have to classify all \(x,y,z\) while \(z\) initially occurs only in writable memory. The exhaustion of this last root closes the reduction. [Seven-tick prefix theorem and verification](seven-ticks-force-the-two-direct-nibble-loads.md)

| First effect after the direct nibble reads | Distinct representatives | Unresolved |
| --- | ---: | ---: |
| Numerical operation | 553 | 0 |
| Store | 291 | 0 |
| Comparison | 87 | 0 |
| Load | 3 | 0 |
| **Total** | **934** | **0** |

The census generates the first two of the five remaining instructions and verifies the final three on actual physical rows. It identifies only effect-equivalent word values, memory changes and comparison partitions on the current node domain. For the first effect, a numerical value equal to one of two old operands on the two sides of an existing comparison can be replaced by that comparison. Substitute the appropriate operand in each specialized continuation. An omitted unchanged result or store can be bypassed. Overwriting an unread tail before reading it on a pair with opposite labels destroys the possibility of a correct continuation.

On each pinned tail the clock from granted \(x,y\) is five. Therefore for each of the two verdicts on each pin there must be a path with zero locally erasable instructions in the five-tick suffix. If all paths of one verdict could erase at least one tick, truncate all other paths after four to the opposite verdict and contradict the pinned lower bound. The stronger tail-one result on the 123 sensitive-promise pairs with both nibbles at least four gives the same requirement for a sensitive covered file. These are existential constraints on the **same** program. At a branch the search considers every consistent assignment of the witnesses to the two children. In the last three instructions the checker permits any valid continuation, which safely relaxes the witness constraints. [Pinned fractions and the sensitive witness](a-sensitive-witness-and-eight-ticks-with-direct-memory-addresses.md)

A three-tick impossibility on an actual subset is sufficient to reject the larger state. The 64-row implementation exhausts the tree shapes using native bit-sliced operations and precomputed tables for an ALU followed by a comparison with at most three live operands. Independent results, conditional control flow, literal and computed loads, and a store followed by a read and comparison are also covered. Larger samples use the independent scalar checker. A possible result on sampled rows is retained as unresolved. Across all 934 first effects the complete uncapped campaign retained none. The compact replay provides a scalar-only option to check even the 64-row cases through the scalar implementation. [Five-tick replay](../audits/raw_words_five_tick_continuations.cpp) · [Bit-sliced suffix checker](../audits/word_plane_three_tick_search.hpp)

## The exact clock after loading all three raw words first

If the first three ticks load $x,y,z$, the exact worst-case clock is **nine**. A full eight-tick program with this prefix would have just five instructions after the three loads. Giving it all three raw registers on all 512 rows, while leaving the complete writable memory intact, gives the following first-effect census.

| First effect after the three loads | Representatives | Unresolved |
| --- | ---: | ---: |
| Numerical operation | 585 | 0 |
| Store | 345 | 0 |
| Comparison | 98 | 0 |
| Load | 3 | 0 |
| **Total** | **1,031** | **0** |

The extra register is just an immediate on each pinned domain. Both five-tick pinned floors and the sensitive covered witness therefore apply unchanged. The complete search used 2,847,020 nodes across the 1,031 first effects. The file order of the three initial loads is immaterial. Loading the tail and dispatching to the existing five-tick pinned programs attains nine. The unrestricted eight-tick cases can interleave computation and input acquisition. A separate eight-tick census eliminates the tail-indexed start. [Nine-tick dispatch program](../lean/NineBitLocalInsertionClocks.lean) · [Tail-indexed start](eight-ticks-exclude-the-mixed-tail-prefix.md)

## Reproduction

```sh
c++ -std=c++17 -O3 -Wno-return-type -Iaudits audits/raw_words_five_tick_continuations.cpp -o /tmp/raw-five
/tmp/raw-five --controls
/tmp/raw-five xy
/tmp/raw-five xyz
/tmp/raw-five xy 4 10000 --scalar
```

The two integers select a shard among the canonical first effects. For an eight-way full replay, run each residue 0 through 7 with count 8 for each of the two modes. The controls exhaust all 6,144 numerical table entries and 1,280 comparison entries, then compare the scalar and bit-sliced suffix engines on small physical states. The verified clock prices this finite physical file family. A growth transfer from these files to unrestricted SAT on arbitrarily long encodings remains open.
