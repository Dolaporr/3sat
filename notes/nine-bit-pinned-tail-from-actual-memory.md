# Both pinned tails require seven ticks from physical RAM memory

The nine-bit cyclic selector has two four-bit words \(x,y\) at addresses 0,1 and a single bit \(z\) at address 2. All sixteen memory cells are writable. Immediates, arbitrary register destinations, control flow, and all 24 numerical operations are available. Each load, store, numerical operation and comparison costs one instruction. Terminal labels are free. Write COVER for the absence of adjacent zero selector bits around the physical cycle. Complementing the terminal labels yields the same clocks for SAT.

**At either fixed tail value, the exact decision clock from physical memory is seven.** Either nibble may be required as the first genuine input load. The upper bound loads both nibbles directly and executes the existing five-tick program for that tail. The earlier four-tick exclusion *after both nibbles have been granted* is used below. [Five after raw inputs](five-ticks-after-pinning-the-ninth-cycle-bit.md)

Before either nibble has been read on a fixed tail, all instructions have fixed outcomes. Writing either nibble would merge some opposite verdicts. Normalize the first genuine load of a nibble to the start, preserving prior fixed scratch writes after the load, renaming destinations and inlining constants. The first actual address was fixed and none of those writes could hit it. There are four cases from the two tail values and two first nibbles. Denote the first nibble by \(r\), and the other by \(u\).

## Exact deadlines on a line of sixteen inputs

Pin \(r\) as well and vary \(u\) across all 16 values. Until the first pristine read of \(u\), all instructions on that line follow the same path and have constant operands. On a nonconstant line the solver cannot first overwrite \(u\). Write the set of its accepting \(u\)-values as a hexadecimal 16-bit mask, with \(u=0\) in the lowest bit. There are four possible nonconstant masks across the four choices of first nibble and tail.

| Mask | Number of lines | Two raw comparisons can decide | Single ALU before the last comparison | Minimum scratch changes for an indirect lookup before the last comparison |
| --- | ---: | --- | --- | ---: |
| A800 | 4 | Yes | ROL or ROR | at least 3 |
| A8A0 | 6 | No | none | at least 5 |
| EC00 | 6 | Yes | signed right shift, count reduced modulo four | at least 3 |
| ECE0 | 10 | Yes | none | at least 5 |

None of the four masks is a single raw comparison with unrestricted immediates. In a six-tick computation they consequently force the first read of \(u\) by tick four on **every row** of the corresponding line. A8A0 forces it by tick three. The mask is A8A0 when the missing nibble is \(x\), \(z=0\), \(y\in\{11,13,15\}\), or when the missing nibble is \(y\), \(z=1\), \(x\in\{5,6,7\}\).

To verify the table, after the missing word is revealed the other available values on its line are constants. Enumerate all equality, signed and unsigned order predicates on \(u\) and the sixteen constants, allowing either terminal labeling. Test for a two-comparison tree and test every new column obtained using one of the 24 ALUs. For memory, a read at a fixed address yields a constant or the saved raw initial word on this line. The only effective varying address is \(u\) itself. On the thirteen values \(u\ge3\) all initial cells it selects are zero. A store before the word's first read can change its lookup column on at most one of those thirteen positions because that store's address and value are constant along the line. Compare the target on those positions to every terminal cut on zero, \(u\) and the constants. The least Hamming discrepancies are the last column of the table. If the hidden nibble first appears at tick four, at most two prior stores were possible, since tick one loaded \(r\). Thus a next-to-last LOAD cannot decide any of these lines. A next-to-last STORE cannot affect the final comparison.

For example ECE0 at that deadline forces the penultimate comparison to split \(u<10\) from \(u\ge10\). A800, when implemented by comparisons, must split \(u<13\) from \(u\ge13\). The table computation includes arbitrary previously computed registers that evaluate to those literal values on the line. It does not require the threshold operand to be an immediate.

## The six-tick exclusion

One can grant both \(r,u\) at time zero and delete any instruction appending the correct raw missing value on **all** the rows reaching that node of the unrolled program. Substitute the granted operand at its uses. This also deletes the initial direct load of \(r\). If every positive path of a six-tick classifier visits such a removable site, every positive input now returns within four ticks. Truncate all other live paths then to NO. An authentic negative input cannot become positive because every substitution is valid throughout the node's actual domain. This contradicts the four-tick exclusion with both raw operands granted. A domain consisting solely of NO rows can always be replaced by a free NO leaf.

Starting just after the first nibble load, enumerate every second instruction and every possible third instruction on its branch domains. Identical value columns, comparison partitions and memory writes are identified on the current domain. A freshly produced column on which a current comparison separates two previously available operand aliases can be substituted by that comparison and the respective specialized suffix. An unchanged effect can be bypassed. A write destroying an unread needed word on a nonconstant line cannot occur. These two stages leave at most three native instructions.

If any nonconstant line is still unread, the fourth tick must load its actual missing address on every such line. Enumerate all available address operands. For each feasible read, the only register varying on a newly revealed line is its result at that tick. The table above gives every possible ALU or first comparison for the fifth tick. Intersect these requirements across the newly revealed lines using the **same actual instruction**. Test all native final comparisons on every input in the relevant domain, separately on the two branches if tick five compares. This case uses complete row tables. The controller keeps track of whether some positive path might escape the raw-value substitution above.

If all nonconstant lines have been read, use the published three-tick state search with the actual available registers and writable cells. With three remaining ticks, comparison trees, one new word followed by two comparisons or the reverse order, two consecutive word results and a comparison, and a store followed by a load and a comparison exhaust the effective possibilities. Impossibility on one actual subset refutes the full domain. A possible result on a sampled subset is kept conservatively. The final outcomes left no unresolved second instruction.

| Tail | First nibble | Distinct second effects searched | Unresolved |
| ---: | --- | ---: | ---: |
| 0 | \(x\) | 561 | 0 |
| 0 | \(y\) | 561 | 0 |
| 1 | \(x\) | 561 | 0 |
| 1 | \(y\) | 561 | 0 |

The specialized final two-tick test agreed with the unrestricted native two-tick test on 2,200 complete small domains, including 228 positive and 1,972 negative controls. The adapted three-tick engine also agreed with the previous pinned-tail engine on 320 deterministic tests, including five negative controls. A second, differently organized case split for the two directions containing the A8A0 mask recovered their exclusions. The upper programs are Lean-checked in the previous note. The finite lower bound here uses exhaustive C++ and the raw-four subtheorem.

## More than a first-load normalization on the full catalog

Suppose a full eight-tick program first loads \(z\). Then it can be normalized to load \(x\), load \(y\), load through \(z\), or branch on \(z\) at its second instruction. To prove this, before the next effective non-store only literals and \(z\) are available. A store to address 0 or 1, or a store through \(z\), destroys an unseen essential nibble in at least one of the two tail cases. Every prefix store therefore goes to a fixed address at least 2, depositing a literal or \(z\). Subsequent fixed-address reads from such cells can be inlined, including reads of the original \(z\) cell. Reads of \(x,y\) and reads through \(z\) commute with all these stores. Pure numerical instructions and branches can also precede them. A result depending only on \(z\) has two known values, so dispatching on \(z\) can substitute the correct constant and costs just one tick. A prefix with no effective non-store cannot decide the full catalog.

The seven-tick cofactor bounds exclude the dispatch, which would spend two ticks before the cofactor starts. The two direct reads commute with the initial tail load and are already covered by nibble-first starts. Thus only the genuinely mixed prefix \(r=\mathrm{M}[z]\) needs separate z-first treatment. After that prefix a third literal load of either nibble is redundant on an entire pinned cofactor, and another direct loading of \(z\) or \(\mathrm M[z]\) is redundant. Computing \(1-z\) would cost a tick while giving only a constant on each cofactor. Any such waste would again imply a six-tick cofactor algorithm. A load through \(r\) is the last apparent third load. Restrict the tail-zero cofactor, with first nibble \(r=x\), to \(r\ge2\). On these 224 actual rows a fresh four-tick exclusion with both nibbles supplied tests 1,058 first effects, and the six-tick test from physical memory excludes all 491 second effects. Thus this restricted cofactor still requires seven ticks. At address 2, \(\mathrm M[r]=z=0\); at larger addresses it is zero scratch. The apparent third read therefore returns a constant throughout the restricted case. Deleting it and the initial tail load would again give six ticks. **No third load survives the mixed prefix.** For the tail-one, first-\(y\) restricted case the two corresponding counts are 1,059 and 492, again with no unresolved cases.

This is a finite cofactor result. The full 512-row eight-tick exclusion and all unrestricted asymptotic SAT lower bounds are separate questions.

## Reproduction

From a directory containing the new audit and the checked-out repository, compile in C++17 with the repository's audits directory on the include path. The default runs all four cases. The controls flag checks the independent final-tick enumeration. Optional raw-four runs directly verify the earlier required bound, including for restricted first-word value sets.

```sh
c++ -std=c++17 -O3 -Wno-return-type -I/path/to/3sat/audits pinned_nine_bit_clock_from_memory.cpp -o /tmp/pinned-clock
/tmp/pinned-clock --controls
/tmp/pinned-clock
/tmp/pinned-clock --raw-four 0 0 0xffff 0 1
/tmp/pinned-clock --raw-four 1 1 0xffff 0 1
/tmp/pinned-clock --raw-four 0 0 0xfffc 0 1
/tmp/pinned-clock 0 0 0 1 0xfffc
/tmp/pinned-clock --raw-four 1 1 0xfffc 0 1
/tmp/pinned-clock 1 1 0 1 0xfffc
```
