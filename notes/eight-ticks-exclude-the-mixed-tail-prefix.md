# An eight-tick classifier cannot begin by reading the tail and then indexing with it

On the complete 512-file nine-bit cycle, no eight-tick classifier can begin with the two reads \(z=\mathrm M[2]\), \(r=\mathrm M[z]\). This covers later computed loads, writable input, all scratch cells, branching and all 24 numerical instructions. Together with the earlier normalization of all other tail-first possibilities, a putative eight-tick program can therefore be taken to start with the first or second full nibble. Its unrestricted existence with such a start is a separate finite question. [Pinned-tail clock](nine-bit-pinned-tail-from-actual-memory.md) · [Commuting initial writes](commuting-the-first-stores-after-a-mixed-tail-read.md)

The prefix exposes \(x\) if \(z=0\), and \(y\) if \(z=1\). In either case let \(u\) be the other full nibble. Restrict one tail at a time to \(r\ge2\). Starting with its actual first nibble read, each of these two 224-row restrictions still needs seven ticks. The initial tail load is redundant on each of them. This gives four simultaneous constraints on any eight-tick classifier: for each fixed tail and each of its two verdicts, some path of that verdict has at most **one** instruction which can be erased after specializing to that pin.

To justify the four constraints, project each node of the unrolled program to its rows in the chosen restricted tail. On that node one may erase a comparison constant throughout the projection, a new word equal to a single older operand throughout the projection, or a store that changes no projected memory. Substitute the operand or the appropriate branch. The resulting specialized tree agrees on the whole restricted tail, including rows of the opposite verdict. If every path of the specified verdict erased at least two ticks, all those paths would finish within six. Truncating other live paths at six to the opposite terminal would contradict the seven-tick pinned floor. This argument applies independently to each of the four tail/verdict pairs and does not assume a common witness row for different pairs.

The native search starts with 600 distinct next effects after word and comparison substitution. The preceding store-commutation argument makes it sufficient to search the 327 nonstore representatives. The same kind of operation is permitted freely in all later positions. On each control branch the search assigns each of the four requested witnesses to one child that could still contain it, trying all allocations when both children are possible. Nonconstant lines in \(u\) must reveal that actual nibble by tick six. For a line newly read at tick six, its only line-varying operand is the returned nibble. The final two-tick check enumerates all usable comparison or numerical forms on every such complete line simultaneously, and also tests an indirect lookup addressed by the new nibble against the actual memory. If no nonconstant line is still unread, a complete three-tick search on an actual subset of up to 121 rows can refute the proposed continuation. All cases ended in a refutation.

| Third effect | Canonical representatives searched | Unresolved |
| --- | ---: | ---: |
| Numerical operation | 277 | 0 |
| Comparison partition | 47 | 0 |
| Load | 3 | 0 |

The complete run visited 667,192,912 search nodes, made 9,328,753 late-nibble two-tick checks and called the generic three-tick verifier 31,720 times. Its three genuinely tail-sensitive nonstore representatives surviving the elementary alias filter were the word \(z-r\) and the two signed comparisons of \(z\) and \(r\); their full exclusions are included in the table. The implementation uses the same three-tick scalar verifier as the pinned audit. An unsuccessful exhaustive run on a subset is sufficient for a lower bound; reaching a possible subset result is retained as unresolved unless other constraints rule it out. [Full replay](../audits/mixed_tail_eight_tick_exhaustion.cpp)

Build and run in C++17. Optional integers select a residue class of the complete third-effect indices, including the skipped store indices. For example, all residues 0 through 7 with count 8 cover all 327 nonstore cases. The numerical \(z-r\) case has index 540.

```sh
c++ -std=c++17 -O3 -Wno-return-type -Iaudits audits/mixed_tail_eight_tick_exhaustion.cpp -o /tmp/mixed-eight
/tmp/mixed-eight
/tmp/mixed-eight 540 10000
```
