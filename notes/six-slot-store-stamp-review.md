# Additive cursors with one self-stamp and one fixed marker

Based on research commit `699a9861a1af01bf5475685d637cda1eaa7e68d3` and
upstream initially at `216048ab17d652975d540012aa21f96c09c6c9bb`. Reconciled against
aeyakovenko/3sat `ad930a1143146fc5b3d5acd822425d61b4aff4d2`. At this later pin
the journal reports 1,008 excluded, zero REDUCES and 11 OPEN at standard width.
The open schedules are AAAL; ALSS, ASLS; ALLS, ALSL, ASLL; AALS, AASL,
ALAS; and the two bicyclic G{LAA}, G{LSA}. ASSL has a separate upstream
[whole-class result](excluding-one-load-two-store-assl-class.md).

## Proposed exclusion in the current upstream residual

Upstream's [arithmetic refinement](https://github.com/aeyakovenko/3sat/blob/ad930a1143146fc5b3d5acd822425d61b4aff4d2/notes/langtons-ant-arith-opcode-refinement.md)
expanded 48 coarse entries into 192 ordered arithmetic entries, of which 66
were excluded. Among the remaining 126, **12** have p ← k·x, one STORE
copying the current cursor and the other writing a single public marker v.
There are three upstream schedule labels, two placements of the cursor
payload, and two operand orders for multiplication. The operands k and v
may be independent fixed words. The two ASLS entry conventions in upstream's
simulator are covered by arbitrary instruction interleaving below.

**Proposition (standard width).** These 12 entries cannot decide all valid
inputs. Reduce words modulo eight. The set {0,v,kv,k²v} contains every
original word residue and both initial register residues. If k is odd,
k² ≡ 1 modulo eight. If k is even, k³ ≡ 0. Thus multiplication by k
maps this set into itself. A LOAD transfers an existing value, a STORE
copies p or writes v, and neither branch changes the invariant. This works
for every STORE address and every entry phase. Even on an unbounded run p
can take at most four residues. The sensitive-word argument below completes
the exclusion. This is an application of upstream's palette-preservation
method; the specific multiplicative palette also permits independent k and v.

The matching against all 192 exact upstream keys is in the companion
`audits/store_orbit_review/residual.tsv`. The proposed standard-width count
is 66 previously excluded + 12 additional + 114 remaining (48 unary, 66
binary). The prior fixed-address results and the ASLS overwrite row below
overlap upstream exclusions and add zero to this delta. The upstream paper
reports its own exclusions for all admissible widths; this proposal uses its
standard-width mod-eight family. The class count is unchanged.

The standalone Lean file `lean/SixSlotSingleMarkerMul.lean` checks the
full-word multiply, LOAD, arbitrary-address STORE and inert branch steps,
and proves a fixed unread residue for every reachable state. The `unread`
theorem reports only `propext`. Its hypotheses are zero initial mutable
registers, initial memory zero modulo eight, and 8 dividing the word range.
The integration proof in `upstream-checks/six-slot-store/SingleMarkerBridge.lean`
also instantiates upstream’s own `dual_pred_run` for all four turn conventions
and independent multiplier and marker; `upstreamTurns` reports only `propext`.
Upstream supplies the existence and SAT semantics of the editable DIMACS
family. Those encoding claims are not formalized here.

## Model and hypotheses

Use [the upstream ISA](five-instruction-loops-on-dimacs-sat.md) and the
[six-slot control census](six-instruction-control-classes-in-the-five-slot-machine.md).
For N encoded **bits**, w = 16 ceil(log2(N+2)/16), Q = 2^w. Arithmetic
wraps modulo Q. Literals are fixed integers reduced at the current width.
Public N and w, if supplied, are fixed on a same-length pair. Mutable p,x
start at zero. The input begins at address zero, packed little-endian with
zero high padding. All other data cells start at zero. Every data cell,
including an input word, is writable. A scratch address is just a data
address. Stored program text and terminal labels are fixed.

The relevant machine has two distinct destinations, x ← M[p] and one
numerical site updating p by p+x, p−x or x−p. In a continuing simple cycle
the four data sites occur once in cyclic order. A branch compares available
words, changes no register and reads no memory. A branch outside the cycle
can choose an initial entry, bypass to a verdict, or select the verdict after
exit. There is no data instruction on those outside paths. Thus every trace
with LOADs is a prefix of a run with one arithmetic instruction between
consecutive LOADs. Before the first LOAD even an executed arithmetic site
maps (0,0) to zero. This derivation permits every legal entry and predicate.
Branch targets do not authorize writes to code.

The hard inputs are upstream's [proper, comment-free ASCII DIMACS
family](mod-eight-one-site-trap-and-excluding-pre-store.md), with allowed
whitespace, three distinct variables per clause, and consecutive sensitive
tail words. The proposition uses its mod-8 native-width lemma, including
existence of arbitrarily large valid files. No claim here extends its width
range. The marker and scratch address may be arbitrary public functions of
length for this argument, a superset of the admissible fixed operands.

## Proposition and proof

One STORE is **M[t] ← t** and the other is **M[c] ← v**, where c and v
are fixed at the given length. The self-stamp address can be p or x. Its
payload is the same full word as its destination address at execution.
Either STORE may come first. This subfamily fails to decide DIMACS at
arbitrary running time in both ALSS and ASLS.

On the satisfiable base all words are zero modulo eight initially. By
induction on writes, a LOAD at address a can return only zero, a, or v
modulo eight; the last possibility as a marker requires a ≡ c (mod 8).
A self-stamp and a marker at the same actual address obey this disjunction
in either order. Allowing the marker at *every* address congruent to c
overapproximates the aliasing in the real machine.

If c is nonzero modulo eight, the native cursor never leaves zero modulo
eight. Otherwise the only possible departure from zero is via the marker.
The invariant sets below include initial zero and are closed for each step.

| Fixed ALU | Cursor residues on the base, c ≡ 0 | Reason away from zero |
|---|---|---|
| p+x | {0,v,2v,4v} | Keep or double; 8v ≡ 0 |
| p−x | {0,−v} | Keep or reset to zero |
| x−p | {0,v,−v} | Negate or reset to zero |

From a sufficiently long consecutive sensitive interval, choose an address
of a missing residue. The upstream single-word edit at that address changes
SAT to UNSAT while preserving length. Equal PCs and registers imply equal
branches and STORE operands. The memories remain equal off the edited word;
a coincident STORE erases the difference. Every base LOAD sees the same word
in both runs. Induction gives identical verdicts if the base halts; divergence
on the satisfiable base already defeats a decider. The argument gives no
whole-class exclusion.

## Attack on the earlier mixed-marker proof

In the [original mixed case](six-slot-store-orbits.md) the raw-address STORE
writes u and the fixed STORE writes v. Replies u from the former require
p in {0,u,v} modulo eight; replies v from the latter require p=c.
Zero remains allowed everywhere. With this provenance preserved the exact
single-trace maxima in the relaxation are 5, 4, 7. If the first cursor may be
arbitrary, they become **5, 5, 7**. For subtraction take (u,v,c)=(1,2,4)
and begin at 4: the abstract trace 4,2,1,0,7 uses five residues. It is a
counterexample to the stronger initialization claim. Native entry excludes it.

The older four-exception example can be made deterministic and shortest.
Set the reply to 7 at addresses 0,1,2,3 and to zero elsewhere. Reverse
subtraction from zero visits **0,7,1,6,2,5,3,4**. Eight LOADs are necessary
to visit eight residues. One nonzero reply value suffices. Three exceptional
negation orbits still cannot work by the first-escape lemma. Four orbits
and placement of the nonzero replies are the decisive relaxation; multiple
marker values and changing replies at one address are unnecessary. This is
an abstract trajectory with pre-existing markers, not a native machine on the
all-zero-residue DIMACS base.

## Disjoint operand partition of the two open schedules

Anchor the cyclic data order at the unique LOAD. Index the STOREs by their
first and second encounters after that LOAD. With two distinct destinations
use roles p, x and F for an operand fixed at this length. With coincident
destinations identify p=x before forming the keys. Each F occurrence retains
its underlying literal, metadata or constant-register parameter; distinct F
positions may evaluate equal and may alias input. Each cell also retains the
exact comparison, branch operand and target, root, numerical opcode, arity
and ordered arguments as parameters. Commuted addition of p and x is included
in the same arithmetic slice. All other numerical instances, including moves,
multiply, Boolean functions, shifts/rotations and comparisons, go in “other”.
This partitions syntactic support, not equivalence on all machine states.

| First matching bucket, over both schedules | Support cells | Disposition |
|---|---:|---|
| Fixed LOAD address | 680 | Single-address edit argument |
| Coincident destinations, indirect LOAD | 32 | Outside this proof |
| Distinct destinations, LOAD through x | 648 | Outside this proof |
| LOAD through p, other numerical instruction | 135 | Outside this proof |
| Three cursor updates, both STORE targets fixed | 54 | Earlier PR proof |
| Both STOREs through x, both payloads fixed | 6 | Earlier PR proof |
| One fixed and one raw target, both payloads fixed | 12 | Earlier PR proof |
| One dynamic self-stamp and one fixed marker | 24 | Proposition above |
| ASLS overwrite before LOAD, assigned after earlier applicable rules | 105 | Upstream overwrite argument |
| All other ordered STORE pairs in the three-update slice | 312 | Unresolved by this partition |
| **Total** | **2,008** | **1,004 per schedule** |

In ASLS, read from L the order is L,S,A,S. If the last STORE writes M[p],
it overwrites the next LOAD address even when scratch aliases input. Only
the first LOAD can reveal an original word. This transfers the upstream
ASLS overwrite rule directly; the Lean lemma afterOverwrite checks replay
once a STORE erases an edit. The support counts use the first matching
implementation rule; the overwrite bucket includes other ALUs for which
the STORE precedes the LOAD.

Fixed LOAD cases can read at most one original address at a fixed length,
so another editable address suffices. “Outside this proof” and “unresolved
by this partition” allow independent upstream reductions. These counts are
support cells, not counts of programs. Sorting the two STOREs would erase
timing. Distinct syntactic operands may coincide modulo Q or on a particular
trace; no disjointness of their *semantics* is claimed. The general self-stamp
lemma also applies when the stamp address is fixed; those intersecting
instances already occupy the earlier fixed-target bucket.

## Verification boundaries and replay

Run from the repository root with Python 3.10+, libz3, and Lean 4.19.0.

```sh
python3 audits/store_orbit_review/partition.py
python3 audits/store_orbit_review/stress.py
python3 audits/store_orbit_review/replay.py
python3 audits/store_orbit_review/symbolic.py
python3 audits/store_orbit_review/barrier.py
python3 audits/store_orbit_review/multiplier.py /path/to/upstream-at-ad930a1
lean lean/SixSlotSingleMarkerMul.lean
sh upstream-checks/six-slot-store/check.sh /path/to/upstream-at-ad930a1
lean lean/SixSlotMixedMask.lean
lean lean/SixSlotStoreStamp.lean
```

- The partition and graph generator distinguish both STORE labels. The graph
  generator finds 720 rooted topologies per schedule, matching the upstream
  census. It covers a six-cycle, a five-cycle with a prologue branch, and a
  five-cycle with an exit branch. Concrete comparisons are samples; the
  prefix argument above handles arbitrary legal predicates.
- The interpreter implements the three-update distinct-register slice,
  signed and unsigned branch comparisons, unified writable data memory,
  both terminal verdicts, exact full-state repetition, and a separate budget
  outcome. A timeout proves only the recorded prefix. The native pair replay
  uses j=80 and w=288 with random access to the exact upstream bytes. It checks
  17,280 self-stamp pairs and 4,320 original mixed-marker pairs. It reads
  selected words and relies on the upstream formula construction for their SAT
  semantics. Separate alias controls exercise read-before-write and overwrite.
- The independent Z3 encoding solves the edge equation for the necessary
  reply, closes the graph under reachability and asks whether k residues can
  all lie on one walk from zero. Reachability from zero and pairwise
  comparability of the selected vertices suffice by ordering their strongly
  connected components. Each reported maximum is satisfiable, and one more
  is unsatisfiable. Achievability refers to the relaxed graph.
- Lean checks the earlier mixed-mask upper bounds for **all finite prefixes**:
  exploration generates candidate state sets, and separate closure and bound
  tests validate them before induction on paths. Its finite certificate uses
  native decision, with `Lean.ofReduceBool` in the printed axioms. The new
  self-stamp invariant uses kernel decision and path induction. Additional
  Lean theorems prove preservation of the last-write disjunction, arithmetic
  projection when 8 divides Q, and same-verdict replay on an edited memory
  given an avoiding execution. The full six-slot ISA-to-event projection
  and unbounded DIMACS family construction remain manuscript steps.
