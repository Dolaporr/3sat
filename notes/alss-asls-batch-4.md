# Zero resets exclude the reverse-subtraction p/c cluster at standard width

Upstream pin: `1a29cbb7aa5f5688b2b4f2328f23e698e852712d`. The runner regenerated
all 114 arithmetic keys and matched the Batch 2 crosswalk. The relevant
upstream classifier and runDual implementation match the Batch 3 pin. This
proposal excludes the six ordered keys for x−p with M[p]←p and M[x]←c.
The previous working set would drop to 108 at standard width if both
batches' reductions are applied.

## LOAD-cut semantics

The cursor update is the full-word modular difference of the fresh LOAD
reply x and its address p, so the next cursor is zero exactly when x=p.
This equality can come from any provenance class. An original word can
already be a self-address, and a raw-address marker equals its address at
the cell c. A surviving cursor STORE always returns its own address.
Two equal residues alone give a zero residue and need not give a zero word.

| Upstream order | Actions from one LOAD to the next | Last write if x=p |
|---|---|---|
| alssPX | LOAD, cursor STORE, raw STORE, ALU | raw marker c |
| alssXP | LOAD, raw STORE, cursor STORE, ALU | self-stamp p |
| aslsLSAS | LOAD, cursor STORE, ALU, raw STORE | raw marker c |
| aslsSLSA | LOAD, cursor STORE, ALU, next turn's raw STORE | raw marker c |

The raw STORE after the ALU still uses the preceding LOAD reply as its
address. It can overwrite a self-stamp before a future LOAD. The next
ALU itself always uses the LOAD in its own cycle. Values read into x are
unaffected by subsequent writes to memory. If p=x on a turn, the
arithmetic reset occurs regardless of which STORE wins the alias.
A historical self-stamp may no longer reset the cursor if another STORE
overwrites it with c distinct from that address before the LOAD.

At arbitrary instruction entry, zero initial registers keep the cursor
and raw reply zero until the first LOAD. Any prefix STORE touches only
address zero and writes either zero or c. A branch may terminate early
or choose entry but has no memory operand. Every continuing execution is
therefore a prefix of one of the four cut models above. For SLSA, the
Lean bridge applies the raw STORE to the turn state before evaluating
the LOAD, making the rotated cut explicit.

## Inductive proof

Let Q be the word range, with eight dividing Q, and let c be the canonical
word value of the fixed marker. Use original memory with all values zero
modulo eight. At any LOAD, the numeric cursor residues are in
`{0, c, −c} mod 8`.

One inductive alternative has three clauses:

1. The current cursor residue belongs to that palette.
2. M[0] is either zero or c.
3. At every address a, either the stored value is zero modulo eight,
   it equals a, or it equals c and a has residue zero or c.

The aligned initial memory, including a possible prefix write at zero,
satisfies clause 3. The first LOAD is at zero, and the first completed
turn establishes clause 2 regardless of its reply and STORE order.

An aligned reply negates the cursor residue. A non-self marker reply
comes from a cursor residue of zero or c, so the update c−p preserves
the palette. In both cases the raw STORE address has residue zero or c
and preserves clause 3. A self-address reply resets the full cursor to
zero. Its raw STORE can violate clause 3, so that case enters a different
inductive alternative that retains only M[0] ∈ {0,c} and either p=0 or
p=c with M[c]=c. The Lean proof allows both alternatives even when the
value-based cases overlap.

This second alternative is closed. A zero cursor reads either zero or c.
In the latter case the raw STORE stamps c and the cursor moves to c.
At c the LOAD sees c and the cursor resets again. At zero with a zero
reply, the next cursor stays at zero, and either zero or c survives at
address zero depending on the last STORE. Thus after a reset the LOAD
orbit uses only the full-word addresses zero and c. Earlier output
branches may have observed the loaded word, and old memory remains
present. The proof uses loss of access to that memory after the reset.

The three-residue upper bound is sharp on aligned toy memories. For
example, at width five take c=3, M[0]=M[27]=8, other cells zero, and
enter at LOAD in ALSS/PX. The LOAD addresses begin 0,8,27,13, with
residues 0,0,3,5.

## Standard-width DIMACS exclusion

Use upstream's [mod-8 editable DIMACS base](https://github.com/aeyakovenko/3sat/blob/1a29cbb7aa5f5688b2b4f2328f23e698e852712d/notes/mod-eight-one-site-trap-and-excluding-pre-store.md),
Lemma 1. At sufficiently large standard width, eight consecutive interior
word addresses have edits that each flip SAT to UNSAT by changing that
word alone. One of these addresses lies outside the cursor palette for
the program's marker. The aligned base and that edit have the same size
and therefore the same initial public metadata.

Run the program on the base. If it halts, compare it instruction by
instruction with the edited input. Since the LOADs avoid the edited
address, every loaded value agrees. Given identical program counters
and registers, ALU, branch, and STORE effects agree, and a STORE to the
edited address simply removes the difference. The two runs return the
same verdict. If the base diverges, it already fails the decider
requirement. This is a manuscript application to the upstream DIMACS
witness construction. Lean checks the invariant for arbitrary word
ranges divisible by eight, the reset theorem, and the fixed missing
residue directly against runDual. The DIMACS construction itself is
supplied by upstream.

## CEGIS and finite evidence

The solver represents each LOAD reply by last-writer priority over cursor
and raw STOREs, then a fresh aligned original reply. Once loaded, an
address is always written, so an unmarked LOAD is necessarily the first
at that address and requires no extra consistency constraint. Exact entry
prefixes are grouped by STORE priority and their final zero-cell write.
For c/p the encoder also accounts for whether a STORE of the cursor uses
the value before or after the ALU.

The synthesis grammar starts with the three-residue claim alone. A SAT
inductiveness check produces a reply outside the candidate; adding
address provenance eliminates that counterexample. The next rejected
candidates show x=p resets that can plant c outside the address guard.
The refinement retains M[0] and adds the separate reset alternative.
The ledger records each candidate, all three independent obligations,
and SAT models. Accepted initialization, inductiveness and implication
checks at widths five and six are finite validation. The general Lean
proof is independent of the solver.

The runner checks for a fourth residue at 12, 21 and 24 LOADs at widths
five and six, grouping all 16 order/entry pairs. It preserves UNKNOWN
results and retry outcomes. It also records a positive three-residue
check and empirical maxima, and compares tagged LOAD traces on 96
native-width SAT/UNSAT pairs cut from the upstream virtual witness
family. These concrete pairs are checks on the implementation. The
general exclusion follows from the inductive argument and one-word edit.

```sh
python3 audits/alss_asls_engine/validate_provenance.py "$UPSTREAM" --lean "$LEAN" --output /tmp/alss-batch4
```

[Lean proof](../audits/alss_asls_engine/ZeroReset.lean) ·
[Cluster health](../audits/alss_asls_engine/batch4-results/cluster-health.tsv) ·
[Evidence](../audits/alss_asls_engine/batch4-results/evidence.json)
