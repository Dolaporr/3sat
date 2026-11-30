# Original information and complete native executions

The upstream pin is `46f3ec8c42e4d50c97b61e32d0b712bd01e2abbf`.
The upstream arithmetic classifier and runDual definition match
`d380074`. Regenerating the 114 upstream arithmetic keys and applying
the ten local exclusions reproduces the 104-entry working frontier.
This batch adds conditional exclusions. The frontier remains 104.

## STORE provenance and early erasure

Let f(x)=x+δ modulo Q. For unary p/c the four instruction orders
reduce at LOAD cuts as follows.

| Order | After LOAD at p with reply x | If p=x |
|---|---|---|
| ALSS/PX | M[p]←p, M[x]←c, p←f(x) | Marker wins |
| ALSS/XP | M[x]←c, M[p]←p, p←f(x) | Self-stamp wins |
| ASLS/LSAS | M[p]←p, p←f(x), M[x]←c | Marker wins |
| ASLS/SLSA | M[p]←p, p←f(x), next turn's M[x]←c | Marker wins |

The ASLS raw STORE still addresses the previous LOAD's reply.
Entry at an arbitrary instruction is the suffix through the first LOAD.
In that suffix x starts and remains zero, P if present precedes A,
both STORE addresses are zero, and an ALU in the suffix sets p=f(0).
For c/p the same table applies with its two payloads substituted.
In ASLS a raw STORE of p after the ALU writes f(x), while the ALSS
raw STORE of p writes the old cursor.

A p/c STORE before the first original observation of its target can
only target the original word palette H, zero, or c. A cursor STORE
after a LOAD addresses a just-observed cell. A raw STORE's address is
a reply from H, a marker c, a retained self-stamp whose address was
already read, or the initial zero. This characterization uses the
actual last writer and survives coincidences between numerical values.
It rules out a generic argument that an arbitrary editable word can
be forced to be overwritten by this mechanism.

## A parametric six-LOAD DIMACS pair

Use p/c with raw STORE last and LOAD entry. Fix signed displacement
−k for a positive fixed integer k and a fixed positive marker c≥16.
Take the upstream standard-width aligned base at sufficiently large
length. Let H=M₀[0], a=H−k, b=Q−k, and d=Q−2k. The first word's
high byte is ASCII zero, so Q/8 < H < Q/4 for sufficiently large
width. The input occupies at most Q/w words. Thus a, b and d are
exterior, initially zero, and 0<c<a<H<d<b. Address c is an interior
editable tail word. The header has j+O(1) bytes and its size in
words tends to 8/log₂10, so a fixed c≥16 is beyond the prefix and
its full word contains a tail clause at large widths.

The six LOADs, with their replies, are

    (0,H), (a,0), (b,0), (b,b), (d,0), (b,c)

On the fourth LOAD, the read of the self-stamp at b makes the
aliased raw STORE leave c at b. After the excursion to d, the
sixth LOAD obtains c from b and writes c into address c before
there has been any LOAD there. Flip the signs of a complete tail
clause inside original word c. This changes SAT to UNSAT and
only changes that one word. All replies before the erasing STORE
match. If a branch halts earlier, its verdict matches. Otherwise
the common overwrite makes the complete machine states identical,
including the edited location, and the continuation has identical
control, writes, reads, and termination behavior.

Lean checks the parametric six-LOAD prefix against runDual and
the equality of complete observable execution prefixes under a
same-write certificate. The native width inequalities and
editable-word instantiation are the manuscript bridge. The two
raw-last LOAD-first orders have identical runDual transitions
for this payload. Ninety native instances of the construction
replayed across five widths, three markers, three steps and both
orders. A positive-step control at width 288 (marker 33, plus
one, ALSS/PX) erased the same input word on LOAD eight. The
certificate excludes those specified parameter families. It
does not settle other signs of the displacement, negative
markers, or raw-first and different entry cases.

## Complete-state periodicity and longer native runs

For c/p, if a LOAD-first cut has p=f(c), x=c, M[p]=c and M[c]=p,
the complete relevant state is fixed. The LOAD sees c, the cursor
returns to p, and both STOREs write the values already present.
The same fixed-state theorem holds in every runDual order,
including the rotated order with a stale raw register, because
that register is already c. Lean verifies the invariant for
arbitrary f and word width. It characterizes a sufficient
absorbing state rather than claiming it is always reached.

The two Batch 6 c/p configurations reach the fixed state across
the seven sampled file sizes, covering widths 256–384. At width
288 the complete paired runner confirms periods of six executed
instructions (one LOAD), including both branch slots. For
specified literals and LOAD entry, any earlier branch exit on
the paired formulas gives a common verdict; otherwise the fixed
state yields identical observations.

For the other six old examples, the paired run continues until
a common overwrite, a complete repeated state, a distinguishing
LOAD, or the 2,048-LOAD budget. Addition p/p distinguishes the
original chosen pair at LOAD 515 and addition p/x at LOAD 616.
The other four agree through the budget. These negative results
show where the particular Batch 6 edit ceases to be a witness,
without implying the machine decides SAT.

## Conditional coverage and verification

The crosswalk partitions unary cases first by zero literal, then by
common divisor with eight. Binary cases split by the marker's common
divisor with eight. Every eligible odd residual is further split into
the verified erasure/periodic signature and its complement. The
existing cursor-STORE-last unconditional results are retained in the
entry crosswalk. Every open exact key retains an uncovered case.
The reverse subtraction alignment result reuses the formal arithmetic
divisibility theorem with the operand order reversed.

The solver independently proves the six-LOAD array query UNSAT at
width eight. Widths 16 and 288 returned UNKNOWN under the recorded
budget. The all-width Lean argument is independent of those results.
Diagnostics expose propext and Quot.sound and no custom axiom or sorry.
The paired interpreter tracks first LOAD, original read, first STORE,
and conservative dependencies, even when a STORE repeats the original
numeric value. The generic Lean trace theorem records full public-state
transitions and halt verdict, so its conclusion is stronger than
equality of cursor or LOAD-only sequences.

```sh
python3 -m unittest discover -s audits/alss_asls_engine
python3 audits/alss_asls_engine/run_information.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch7
```

[Lean](../audits/alss_asls_engine/Information.lean) ·
[Evidence index](../audits/alss_asls_engine/batch7-results/evidence.json) ·
[Conditional cases](../audits/alss_asls_engine/batch7-results/conditional-coverage.tsv) ·
[Cluster health](../audits/alss_asls_engine/batch7-results/cluster-health.tsv)
