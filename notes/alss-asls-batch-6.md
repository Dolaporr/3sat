# Unary addition and subtraction: realized orbits and original reads

Upstream pin: `d3800747d2d6b407894cbd0670ba28b7ceb09b1f`. The arithmetic
classifier and runDual implementation match `c6f5984`. The runner
regenerated all 114 upstream open arithmetic keys after the Batch 2
multiplication filter, then reconciled the ten Batch 4–5 exclusions.
There are 104 local open keys, including the 48 screened here. This
batch establishes conditional exclusions and adds zero unrestricted
exclusions.

## From each LOAD to the next

Let Q be the word range and δ the signed arithmetic displacement
(+k or −k modulo Q). If the LOAD reads x at p, the next cursor is x+δ.
Before that next LOAD, the cursor STORE writes its configured payload
at p, and the raw STORE writes its payload at x. The last STORE wins
if p=x. In the ASLS conventions the raw STORE of a cursor value after
the ALU uses x+δ; in the two ALSS conventions it uses p. Exact entry
matters: a partial entry may execute the ALU before its first LOAD and
write value δ or stamp address δ before any read. The engine evaluates
that prefix before grouping equivalent cuts.

| Reply / condition | Actual behavior |
|---|---|
| x=p | Translation by δ from the current cursor |
| x=−δ | Full-word reset to zero |
| x=p−δ | Cursor fixed for this transition |
| Unstamped original word x | Jump to x+δ; on the aligned base the new residue is δ |
| Fixed STORE marker c | Jump to the anchor c+δ |
| Earlier cursor value or self-address | Jump relative to that returned word; the current cursor may be different |

An arithmetic translation segment lasts only as long as the selected
LOADs actually read self-address values, or coincidentally equal
values. Fixed cursor for one transition does not imply fixed memory.
The audit identifies genuine periodic LOAD cuts using equality of
cursor and sparse written memory at the same LOAD site. Incoming x is
overwritten by LOAD and has no effect at that cut. Equality of those
states in the same original memory gives a deterministic infinite
period. The period Q/gcd(Q,δ) describes an ideal translation and is
reported separately from the realized orbit.

## Minimum witnesses and original reads

These minima are exact at widths three and four across aligned initial
memories, all marker and literal pairs up to simultaneous odd-unit
scaling, and all four orders and 16 order/entry pairs. With no earlier
STORE, a LOAD at an address is fresh because every preceding LOAD
caused a write at its own address. It may therefore choose any aligned
word, and the witness reconstruction assigns that word at its fresh
address. The independent interpreter checks that the original memory
produces the exact symbolic trace. At widths five and six the runner
uses seven parameter pairs and a bounded number of states.

| Payload at p / x | x+k minimum | x−k minimum | Original addresses read in width-three witness |
|---|---:|---:|---:|
| c/p | 20 | 20 | 8 |
| p/c | 24 | 24 | 6 |
| p/p | 20 | 20 | 8 |
| p/x | 29 | 29 | 8 |

Both `p/c` witnesses reach every address in the eight-word toy
machine, with two input cells overwritten before an original read.
The evidence also includes width-three controls with marker and
literal both set to one, so coverage does not depend on using
independent constants. Z3 validates each shortest width-three trace's
coverage in a separate last-writer encoding. The exact minima come
from the finite breadth-first search.

### Parametric family and stronger test

For `p/x` on zero memory, start at LOAD in ALSS/PX. Both STOREs write
a cell's own address. Put L=Q/gcd(Q,δ) for nonzero δ. The first
arrival at iδ modulo Q occurs at LOAD 1+i(i+1)/2 for 0≤i<L,
and sees the original zero. To see this, after the first arrival
at iδ, the next address is δ, then the already stamped addresses
δ through iδ are read and each sends the cursor forward by δ.
The next unstamped address is (i+1)δ. The raw STORE during this
process only addresses zero or the current self-address. After
the last first visit, all L points have been stamped and the
continuing orbit is a translation with period L.

Thus an odd displacement hits all eight residues at LOAD 29 but
reads every original address only at LOAD 1+Q(Q−1)/2. This is an
explicit aligned RAM family. The runner checks the formula through
the complete coset at widths 3–7 for ±1 and ±2, and checks prefixes
at width 288 without materializing the address space.

### Native-width SAT/UNSAT experiments

Each of the eight shortest width-three witness configurations was
lifted to width 288 with the same unsigned marker and literal and
run on upstream's virtual j=80 DIMACS base. The runner considers 64
editable words, chooses one without an original read in the prefix,
and regenerates the single-word UNSAT edit. It reports distinct
addresses, LOAD reply provenance, read-before-overwrite counts in
that window, and whether the paired traces reach the same lasso.

In both tested `c/p` configurations the tagged traces agree
indefinitely with period one. The addition configuration first repeats
its LOAD cut at LOAD 80 (period start 79), and subtraction at LOAD 8
(period start 7). The other six paired runs agree for 512 LOADs;
their unbounded trace agreement was not established. These
observations apply to the exact markers, literals, and entry sites
in the artifacts. A lasso for those configurations alone cannot
close an operand key that also permits other literals or entries.

## Conditional Lean theorems and refinement

For any common divisor d of eight, the word range, the arithmetic
literal and the STORE marker, the aligned initial memory and zero
registers stay divisible by d. The cursor reaches at most 8/d residues.
If neither STORE uses a literal, that marker hypothesis is immaterial
because the runDual marker argument can be set to zero. A finite
induction check for an even ALU literal alone produced a countermodel
when the STORE marker was allowed to be odd. Adding the marker
guard passed separate initialization, induction and implication
checks. The countermodels and the sharper shared-parameter controls
are retained in the version-2 records.

When δ is zero, cursor updates just copy canonical LOAD values.
The memory and registers stay inside the original value palette
augmented with zero and the fixed marker. The aligned native DIMACS
base has bounded original value palette, so there are mutable tail
addresses the program never reads. For d>1, choose a missed residue
instead. At either missed address, the upstream same-size edit flips
SAT to UNSAT and the paired executions have identical LOAD replies.
The two Lean theorems check these unbounded invariants against
runDual. The native argument uses upstream's editable-word lemma,
and a partial entry preserves the same value invariants.

## Reproduction

```sh
python3 -m unittest discover -s audits/alss_asls_engine
python3 audits/alss_asls_engine/run_unary.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch6
```

[Lean proofs](../audits/alss_asls_engine/UnaryPalettes.lean) ·
[Versioned evidence index](../audits/alss_asls_engine/batch6-results/evidence.json) ·
[Cluster health](../audits/alss_asls_engine/batch6-results/cluster-health.tsv) ·
[Entry crosswalk](../audits/alss_asls_engine/batch6-results/entry-health.tsv)
