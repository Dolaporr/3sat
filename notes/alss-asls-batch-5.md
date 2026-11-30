# Batch 5: Addition and subtraction with ordered STOREs

Upstream pin: `c6f59848871f99b0c9b4e35b912425035d154165`. The v13 master
ledger still reports the same ALSS/ASLS arithmetic frontier. The upstream
classifier and `runDual` sources are unchanged since `1a29cbb`.
Regenerating all 114 arithmetic keys reproduced the Batch 2 crosswalk.
Removing Batch 4's six local exclusions gives the 108-key input ledger.

## Four standard-width exclusions

For the two `p/c` clusters, consider the ALSS order that writes the raw
marker before the cursor self-stamp (upstream `.alssXP)). This excludes
both spellings of `p+x` and both spellings of `p−x` in that order. The
project's standard-width working count becomes 104.

On the upstream modulo-eight base, each cell at address a holds a word
with residue zero, its own address a, or the marker c at an address of
residue zero or c. If a LOAD reply x equals p, the STOREs alias and
the final self-stamp wins. Thus the marker cannot persist at that
otherwise unrestricted address. If x is aligned or a marker, the
raw STORE target x has residue zero or c. These cases preserve the
cell invariant for arbitrary entry and arbitrarily many LOADs.

| Cursor rule | Aligned reply | Self-address reply | Marker reply at residue 0 or c | Closed address palette |
|---|---|---|---|---|
| p+x | Keep p modulo 8 | Double p | Add c | {0,c,2c,4c} |
| p−x | Keep p modulo 8 | Reset to zero | Subtract c | {0,−c} |

If the marker branch in subtraction occurs at residue c while the cursor
is in {0,−c}, then subtracting c gives zero. Doubling 4c in addition
returns zero modulo eight. All arithmetic commutes with residue projection
when eight divides the word range. Initial registers are zero. Any
partial entry before the first LOAD writes only zero or c at address zero,
so the cell invariant already holds.

`AddSubPalettes.lean` verifies the invariant and a fixed unread residue
against upstream `runDual`. The [native DIMACS witness](https://github.com/aeyakovenko/3sat/blob/c6f59848871f99b0c9b4e35b912425035d154165/notes/mod-eight-one-site-trap-and-excluding-pre-store.md)
has arbitrarily long intervals where any one word can be edited to flip
SAT to UNSAT. Choose a word whose address has the fixed missed residue.
The base and edit give identical LOAD replies and thus the same branch
decisions and complete executions up to halting. Aligned initial words,
zero registers and branch tests without implicit memory operands are the
same conditions used in Batch 4. This application of the formal orbit
bound to the DIMACS construction is a manuscript argument.

For all 48 screened keys, if d>1 divides eight and the marker, every
register, LOAD reply and STORE payload stays divisible by d. Lean proves
this for every upstream order through `dual_pred_run`; the address orbit
then has at most 8/d residues. That excludes the aligned-marker
subfamilies at standard width, while odd markers remain admissible for
the non-excluded orders.

## Exact toy coverage tests

The search reconstructs the last STORE at each address. A LOAD with no
prior STORE is fresh, because every prior LOAD stamps its own address.
It may return any original multiple of eight. Odd markers normalize to
one by multiplication by the marker inverse modulo the word range,
which also preserves alignment and permutes the address residues.
Even markers are ruled out for full coverage by the divisibility lemma.

The following minima are exact within widths three and four, over every
aligned original memory and all four orders and 16 order/entry pairs.
The wider width-five and width-six exploration uses a state budget and
does not establish minimum lengths there. Each witness below has shared
marker one and initially zero memory at width three. Full traces and
independent instruction replay results are in the evidence ledger.

| Payload at p / at x | p+x minimum LOADs | p−x minimum LOADs | Short-witness order and entry |
|---|---:|---:|---|
| c/c | 13 | 14 | alssPX, cursor STORE |
| c/p | 14 | 14 | alssXP, raw STORE |
| c/x | 13 | 14 | alssXP, raw STORE |
| p/c | 26 | 254 | alssPX, cursor STORE |

In c/c, the cursor STORE turns previously read cells into marker
sources. In c/p, storing the cursor through the raw address creates
links back to earlier cursor values; the fixed cursor STORE still
supplies markers. In c/x, the raw STORE writes the raw address back to
itself, while the cursor STORE supplies markers. In the short c/c and
c/x traces the next cell can first yield zero and be stamped, and the
following visit reads one and advances by +1 or −1.

For p/c with the raw STORE last, a self-address reply overwrites its own
cell with the marker. Addition first doubles the address, while
subtraction first resets to zero. When subtraction later returns to
that cell, the surviving marker allows another decrement. In the
zero-memory subtraction trace, the first LOADs of cursor residues
0,7,6,5,4,3,2,1 occur at 1,2,6,14,30,62,126,254. The same 254-LOAD
trace shape was replayed through width 288 for ALSS/PX and ASLS/SLSA
with an entry prefix that marks zero. Zero memory at those widths
is an aligned RAM example; the native DIMACS-specific question for
raw-STORE-last machines remains open.

## Batch 4 solver cleanup and CEGIS

Each of the eight stalled Batch 4 queries asks for at least four
distinct LOAD residues. Applying the separately checked Batch 4 Lean
lemma narrows each LOAD to the same fixed palette {0,c,−c}. Dropping the
remaining transition constraints yields a weaker existence formula.
For each query, Z3 returned UNSAT under all eight values of c modulo
eight, so the eight original questions are resolved by this combination
of proof and exhaustive solver splits. The old raw SMT outcomes remain
recorded as UNKNOWN. Retaining the transition equations with the
palette assertion also hit the solver budget in development.

For the new cursor-STORE-last invariants, SMT rejected palette-only
induction and preserved the counterexample. The address-provenance
refinement passed initialization, induction and implication independently
at widths five and six. The word-width-general Lean proof relies on
neither finite sweep. Lean 4.19.0 compiled both modules; the main
theorems report only propext and Quot.sound.

```sh
python3 audits/alss_asls_engine/run_addsub.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch5
```

[Lean proof](../audits/alss_asls_engine/AddSubPalettes.lean) ·
[Evidence ledger](../audits/alss_asls_engine/batch5-results/evidence.json) ·
[Cluster table](../audits/alss_asls_engine/batch5-results/cluster-health.tsv) ·
[108-key crosswalk](../audits/alss_asls_engine/batch5-results/entry-health.tsv)
