# Two STORE sites and the first LOAD outside the written address orbits

Consider the three single-cycle schedules ALSS, ASLS and ASSL of L1S2A1B2.
Take distinct mutable registers p and x, a single LOAD x ← M[p], and a single
arithmetic site updating p by p+x, p−x or x−p modulo the word range. Both
STOREs execute on the cycle. The entry point, branch tests, exit times and
order of the four data sites are arbitrary within these schedules.

**Proposition (standard width, every running time).** No such machine decides
ordinary DIMACS 3-SAT under either of these operand restrictions.

1. Each STORE has an address fixed at the given input length. Its payload is
   arbitrary, including the current cursor.
2. Both STOREs address through x. Their payloads are two marker words fixed
   at the given length. Their full addresses may change at each execution.

**Proof.** Use the satisfiable [mod-8 compulsory-read base, Lemma 1](mod-eight-one-site-trap-and-excluding-pre-store.md).
Initially every memory word is zero modulo eight. A long interval of consecutive
word addresses admits a single-word edit at each address reversing the verdict.
There are five orbits of negation modulo eight, namely {0}, {4}, {1,7},
{2,6} and {3,5}.

Let E contain the address residues at which a STORE may write a word nonzero
modulo eight. In case 1 the two target residues suffice. In case 2 let
E = {0,u,v}, where u and v are the two marker residues. The LOAD destination
starts at zero. Every word ever in memory has residue zero, u or v, since only
those two markers can be written. Thus every STORE through x lands in E, even
when it writes before the first LOAD. E is fixed over the base run.

Write U = E ∪ (−E). Consider the first LOAD outside U. If there is none, the
run only reads inside U. Otherwise the reply has residue zero. Between this
LOAD and the next there is exactly one arithmetic site on a continuing cycle;
the cursor is unchanged or negated modulo eight. Neither STORE modifies x or
p. The next LOAD is consequently in the same exterior orbit and also returns
zero modulo eight. Induction traps every remaining LOAD there. This works at
any initial phase, for finite prefixes, for divergence, and when a branch exits
between the LOAD and arithmetic site. Since E meets at most three of the five
orbits, the trace misses a whole residue orbit even after that last possible
escape.

On a sufficiently long base choose a sensitive word of a missed residue.
Editing that word gives identical branches and LOAD replies, by induction on
executed instructions. A STORE to the edited address before its first read
merely erases the difference. Thus a halting run gives equal verdicts on an
opposite-verdict pair; a divergent base run already fails. This proves the
operand exclusion. Each entire control class still has other operands.

**Exact bound for the abstraction.** For a modulus m dividing the machine
word range, allow any first LOAD residue and any reply in Z/m at a site in E,
and require zero replies elsewhere. For either forward update p±x the maximum
number of different LOAD residues on one trace is min(m, |E|+1). From a site
in E one may choose any next site; the first exterior site is absorbing. For
x−p the exact maximum is |U| plus the largest orbit size outside U (zero when
none remain). To attain it, visit each orbit meeting E in turn. From its member
in E one may visit the negative partner and return, then jump to the next
orbit. Finish in a largest exterior orbit. If E is empty, start in that
largest orbit. This lower construction concerns arbitrary replies in the
abstraction; a concrete machine need not realize them.

**Failed strengthening.** Four exceptional orbits need not leave any residue
unread. For E={0,1,2,3} and reverse subtraction a legal abstract trace is
0,1,7,1,2,6,2,3,5,3,4. A cardinality argument alone therefore cannot extend
the proposition to four independent exceptional orbits. A STORE through x
with the changing cursor as payload also breaks the two-marker palette
argument; the proposition leaves that case open.

**Replay.** Run `python3 audits/six_slot_store_orbits.py` on Python 3.10+.
It explores (cursor, visited set) to a fixed point for all 256 exceptional sets
and three fixed updates modulo eight, checking the sharp formula 768 times.
It also interprets the two-marker machines until complete state repetition at
two toy widths, on a deterministic mod-8 base for each width, varying every
instruction permutation, both markers independently from 0 through 7, and
all three updates (9,216 runs). Unconditional continuation includes every
prefix selected by branch exits. The toy runs check the implementation.
The unbounded DIMACS conclusion follows from the proof and the cited base.
