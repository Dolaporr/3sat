# A comparison or numerical instruction can precede the scratch writes in the mixed nine-bit prefix

The nine-bit cycle has writable physical words \(x,y,z\) at addresses 0, 1, 2, two full four-bit words and a bit. All other cells are initially zero. A numerical instruction, native comparison, load, or store each costs one tick. Consider an eight-tick classifier beginning with \(z=\mathrm M[2]\) and \(r=\mathrm M[z]\). Its search can be restricted to a third instruction that compares or computes a word. The earlier pinned-tail theorem excludes all third loads. The argument below moves a comparison or numerical instruction before any initial run of stores or excludes the particular trace. It allows further stores throughout the remaining program. [Seven-tick pinned floors and read deadlines](nine-bit-pinned-tail-from-actual-memory.md)

Let \(j\ge1\) stores immediately follow these two reads. The available operands during the stores are literals, \(z\), and \(r\). Neither fixed address 0 nor fixed address 1 can be written. On one tail this would destroy the unread opposite nibble \(u\) on a full line where the verdict varies with \(u\). If an earlier write already destroyed that line, the program was already incorrect. The other possible addresses are fixed \(k\ge2\), \(z\), and \(r\). A program with only stores in the rest of the path cannot decide the catalog.

If the next instruction compares or computes a word, move it before all \(j\) stores, copying the original stored actions into both branches if necessary. For a subsequent load consider its address.

* At a fixed \(k\ge2\), the returned word is an old operand throughout each side of \(r=k\). Among the stored addresses only a fixed \(k\) or \(r\) can hit that cell. Before any write its value is \(z\) at 2 and zero elsewhere. Move the comparison \(r=k\) before all the original stores. Substitute the corresponding old operand in each specialized continuation.
* For literal 0, literal 1, or address \(z\), choose a tail on which the load addresses the already-read first nibble. Restrict \(r\ge2\). No write through \(r\) then touches that nibble. Its value comes from the last store through \(z\) if any, or from the original \(r\). The result can be substituted throughout this pinned domain. Deleting the first tail load and this redundant load leaves six ticks, beginning with the first nibble, contradicting the restricted pinned lower bound.
* Suppose the subsequent address is \(r\) and \(j\ge2\). Fix \(r=13\) on both tails. On either line, the still-unseen nibble \(u\) affects the verdict, so the first read of its cell must occur by tick six. On either line the load through \(r\) reads scratch at 13. If \(j\ge3\) this already misses the deadline. If \(j=2\), the next instruction, tick six, must load the opposite addresses 1 and 0 on the two tails respectively. The existing operands are literals, \(z\), \(r=13\), and the returned scratch word. Of these only the last could yield \((1,0)\). The stores hitting 13 have the same indices in both traces, since \(r=13\) throughout and \(z\le1\). The last such store provides a literal, the fixed 13, or \(z\); if none hits, the cell is zero. None yields \((1,0)\).
* If \(j=1\) and the preceding store also addresses \(r\), the subsequent load forwards a known operand. If the store addresses \(z\), restrict to \(z=0,r\ge2\). Here \(\mathrm M[r]=0\), since the tail-zero cell or untouched zero scratch is read. Each case contradicts the existing seven-tick floor after two deletions.
* The remaining pair is a fixed write at \(k\ge2\) followed by a load through \(r\). On \(z=0,r\ge2,r\ne k\), that load returns zero. It also returns zero on \(z=1,r\ge3,r\ne k\). For every \(k\) in the native alphabet, one of these two restricted cases still requires seven ticks with its indicated direct nibble read first. The table gives the complete search counts. Thus the same two deletions contradict its six-tick exclusion.

| \(k\) | Pinned tail and first address | Raw-granted four-tick first effects | First-nibble six-tick second effects |
| ---: | ---: | ---: | ---: |
| 2 | 0 | 1,039 | 481 |
| 3 | 0 | 1,048 | 482 |
| 4 | 0 | 1,048 | 487 |
| 5 | 1 | 1,030 | 478 |
| 6 | 1 | 1,030 | 478 |
| 7 | 1 | 1,029 | 477 |
| 8 | 0 | 1,049 | 488 |
| 9 | 0 | 1,049 | 488 |
| 10 | 0 | 1,049 | 488 |
| 11 | 0 | 1,048 | 487 |
| 12 | 0 | 1,049 | 488 |
| 13 | 1 | 1,029 | 477 |
| 14 | 0 | 1,049 | 487 |
| 15 | 0 | 1,048 | 487 |

Each entry reported zero unresolved effects in both tests. To replay a row, set the value-set mask to \((\mathtt{0xfffc}\text{ if }z=0\text{ else }\mathtt{0xfff8})\mathbin{\&}\mathord{\sim}(1\ll k)\). Run the earlier pinned audit twice, first with both raw words granted and the four-tick clock, then from the actual first nibble with the six-tick clock. The filtering and the physical memory state are the same in both runs. The unrestricted search over full eight-tick programs continues. [Finite audit](../audits/pinned_nine_bit_clock_from_memory.cpp)
