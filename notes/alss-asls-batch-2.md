# ALSS and ASLS arithmetic residual, batch 2

Upstream was pinned at `5224727a56617baf2268d27d8aa1c0cb0b193d59`. The
arithmetic refinement and its executable classifier are byte-identical to
the versions at `d1a2d48`. The upstream v11 ledger retains the earlier 48
coarse open entries (126 after arithmetic refinement). Removing the 12
standard-width entries proved in the preceding batch leaves 114 entries for
this review. No further ledger entry is proposed for exclusion here.

## Partition and selection

Run the classifier over the complete operand support and subtract the 12
multiplication keys. The resulting key set agrees exactly with the 114
selected rows in the previous fixture. The
[full crosswalk](../audits/alss_asls_batch2/results/entry-crosswalk.tsv)
assigns each key to one of 19 [clusters](../audits/alss_asls_batch2/results/cluster-table.tsv).
The two STORE addresses are p and x throughout. The first payload label
always belongs to M[p], and the second to M[x]. Each cell contains ALSS
with both STORE orders and ASLS, with two equivalent operand spellings
per schedule. The grouping only identifies commuted addition and swapped
subtraction with its reverse opcode. It does not exchange the cursor and
the raw register, commute the STOREs, or equate their literal operands.
Rank reflects the plausibility of a small residue proof, not a measured
probability of resolution.

## Counterexample for the selected cluster

Take p ← x−p, M[p] ← a and M[x] ← b. At width four take a=1, b=4,
p=x=0, and all initial memory zero except M[14]=8. Use the cyclic order
LOAD, cursor STORE, raw STORE, ALU, entering at the cursor STORE.
The prefix writes both markers to address zero, with the raw STORE last.
The loaded addresses, in full words, are

    0, 4, 0, 1, 3, 13, 3, 14, 10, 6, 10, 7

All eight address residues occur. The largest visited address in this
trace is 14. This is an exact finite RAM trace with aliased writes and
wraparound. Width four and the initial memory are toy conditions, so
it does not refute a native-width DIMACS exclusion. The independent
markers also do not refute an invariant in a model requiring a=b;
upstream's current `runDual` uses a single c for both literal payloads.

## Exhaustive checks and SMT

The runner checks every three cyclic orders, all four instruction entry
phases, and all marker pairs at widths three and four on zero memory.
At width four it also checks each placement of a single original word
equal to eight. This is 52,992 cases. The first positive width/support
tier is width four with one nonzero word. The minimum trace length in
this finite search is 12 LOADs, by updating the best length and searching
all later cases for shorter traces. The initial horizon is 32 LOADs.
A separate check retains the full 32-LOAD horizon for each of the 3,360
equal-marker cases.

The generated SMT uses bit-vector arrays with exact typed memory writes.
At the witnessed order, entry and width, with one symbolic nonzero word,
Z3 finds no independent-marker witness within 11 LOADs, no equal-marker
witness within 12 LOADs, and validates the recorded witness at 12.
The equal-marker and native-width cases remain open. For the other
clusters, the table distinguishes the contextual proof obstacles from
failures in a palette or context-free relaxation. An odd translation
permuting all residue classes in a relaxation says nothing about whether
a concrete machine can generate those replies.

## Lean and replay

`SixSlotResidues.lean` supplies the common low-bit projection, modular
multiplication projection, and memory write preservation lemma. The
existing mixed-mask, store-stamp and multiplier proofs reuse this layer.
The bridge to upstream's `runDual` recompiles for all four order
conventions. The new `SixSlotMarkerRegression.covers` certifies the
exact toy witness and uses only `propext`. The refactor retains the
existing mixed-mask dependency on `Lean.ofReduceBool`. The
[evidence ledger](../audits/alss_asls_batch2/results/evidence.json)
contains the complete axiom output. The first build of the refactor
failed because Lean inferred a predicate on projected residues rather
than on full memory words at a STORE; making the predicate explicit
resolved that failure. Final compilation uses Lean 4.19.0 with warnings
as errors. There are no custom axioms, `sorry`s, or `admit`s.

```sh
python3 audits/alss_asls_batch2/run.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch2
```

The runner requires libz3 and the exact upstream checkout. It compiles
only the new and shared proof units and the standalone upstream model
they import.
