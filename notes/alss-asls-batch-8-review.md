# Batch 8 review draft

## Proposed PR title

Move the unary six-LOAD erasure boundary to positive markers and audit four native continuations

## Reviewer summary

Batch 7's six-LOAD proof required the chosen marker to be an editable
input word. Its witness placed the editable clause beyond a long DIMACS
header and forcing prefix. Batch 8 uses a short 13-clause header, places
the edited clause at any positive marker word, and moves the padding
between clauses to set the input length independently. It preserves
ordinary aligned ASCII DIMACS and the same-length SAT/UNSAT property.

For a fixed positive marker m and fixed negative displacement −k,
at sufficiently large native width Q the header word H satisfies
0 < m < H−k < H < Q−2k < Q−k. The addresses H−k, Q−k and Q−2k
are exterior. From LOAD entry and raw-last STORE order, the six
LOAD addresses are 0, H−k, Q−k, Q−k, Q−2k, Q−k. The last reply is
m. The raw STORE overwrites the edited original word at m before
it has been read, so the states coalesce. A branch exit before the
overwrite also has the same public state and verdict on the pair.

Lean's new unary_pc_six_load_erasure corollary exposes the numeric
conditions and has no minimum marker of sixteen. The native DIMACS
layout remains a manuscript instantiation. The old numeric prefix
theorem already allowed positive m. Marker zero cannot use this
construction: a pair differing in word zero is distinguished at LOAD
one. A zero arithmetic literal is separate from a zero STORE marker.
For marker zero and even k, the known divisibility proof still applies;
the zero marker with odd k remains uncovered.

## Width-288 boundary audit

The affine interval interpreter partitions all canonical nonzero k,
from 1 through Q−1, for each m from 1 through 15 on its padded DIMACS
pair. It resolves ordinary reads by ordered last-writer equality and
splits on address ranges and modular carries. It preserves original
provenance. Even k with even m are independently covered by the alignment
theorem. Some large literals reached the original edit first; others
were unresolved at six LOADs. For example, k=H−1 with m=1 makes the
second LOAD address equal to one. This does not contradict the
sufficiently-large-width statement for each fixed integer step. The
exact interval counts and replay representatives are included.

The two raw-last LOAD-first orders have identical LOAD-cut recurrences.
The symbolic engine was cross-checked with instruction replays on both
orders and with exhaustive 4-bit testing against a separate simulator.

## Native continuation audit

| Configuration | Result after 8,192 LOADs |
|---|---|
| x−c, p/c | Matched prefix, no repeated complete state detected |
| x−c, p/p | Matched prefix, no repeated complete state detected |
| x−c, p/x | Matched prefix, no repeated complete state detected |
| x+c, p/c | Matched prefix, no repeated complete state detected |

The logs include PC plus cursor residue, cursor word, r0, r1 and
RAM fingerprint for each side at every LOAD. r0 is the cursor and r1
the incoming raw register. Fingerprints are scoped to each fixed
original RAM and updated from canonical sparse writes. A hash match
only nominates a cycle; the verifier replays both checkpoints and
compares all registers and exact sparse memory before certifying.
Lean proves the generic repeat-implies-period lemma. None of these
four runs supplies the premise, so the reported agreement is bounded.

## Ledger and reproduction

The runDual and arithmetic classifier files are byte-identical between
d380074 and a092b7f. Regeneration yields the same 104 open keys.
The conditional column now accepts every fixed positive marker in
the specified negative-step case. Uncovered parameters and entries
remain, so the working count stays at 104.

```sh
python3 audits/alss_asls_engine/run_batch8.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch8
BATCH8_TRACE_DIR=/tmp/alss-batch8 python3 -m unittest discover -v -s audits/alss_asls_engine
```

Lean 4.19.0 compiled the checked modules with no sorry or custom axiom.
All 17 tests passed, including the original 12 and a check of the full
four trajectory streams. This draft is for review and has not been
posted to upstream PR #3.

[Lean corollary](../audits/alss_asls_engine/MarkerBoundary.lean) ·
[Evidence](../audits/alss_asls_engine/batch8-results/evidence.json) ·
[Marker summary](../audits/alss_asls_engine/batch8-results/marker-summary.json)
