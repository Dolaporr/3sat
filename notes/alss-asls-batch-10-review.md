# Batch 10 — Zero-marker carry at native DIMACS lengths

Batch 10 starts at `43990e4ecf0dc66781a08aa5d57e2ebf7cb36502`. It pins upstream at
`5fe4f5921663279ebc3fe672994f604444138887` (batch 108). Upstream's dual-store model and arithmetic
classifier are byte-identical to the Batch 9 pin `3e35bf8` and reconcile with the 104-key working
ledger. PR #3 stays at `43b3a9a`.

## Native time bound

The upstream [five-instruction model](https://github.com/aeyakovenko/3sat/blob/5fe4f5921663279ebc3fe672994f604444138887/notes/five-instructions-cannot-decide-dimacs-sat.md)
takes the encoded ASCII DIMACS length **in bits**, including whitespace. Its standard
width is \(w(N)=16\lceil\log_2(N+2)/16\rceil\). Memory starts with little-endian input
words from address zero and is zero-filled outside the input. The
[upstream Lean width lemma](https://github.com/aeyakovenko/3sat/blob/5fe4f5921663279ebc3fe672994f604444138887/lean/PreArithTwoAluExclusion.lean)
uses the corresponding interval \(2^{w-16}<N+2\le 2^w\). The bridge imports upstream's
`ceilLog2` and its bounds from `NativeBandWidthSimulation.lean` and applies the six-slot
rounding rule.

Put \(Q=2^{w(N)}\) and \(n=\lfloor Q/(2k)\rfloor\), for a fixed positive integer
\(k\). Lean proves \(Q\ge N+2\) and \(n\ge\lfloor N/(2k)\rfloor\) for every \(N\).
This gives linear growth in the number of carry bits for fixed \(k\). For the
witness family we take \(w=16(j+16)\) and \(N=2^{w-16}\) for all natural \(j\).
Lean proves that this is exactly the native width at the encoded length.

The inputs share a header word \(H\in[Q/8,Q/4)\) and can differ only at word 1.
If \(Q\ge16k+32\), LOADs 1 and 2 read the common header and the zero-filled word at
\(H-k\). Then the cursor is at \(b_0=Q-k\). The addresses \(b_i=Q-(i+1)k\), for
\(i<n\), initially hold zero. In raw-last `p/c` with a zero marker, a zero
reply self-stamps its address and resets the cursor to \(b_0\). A self reply clears
its cell and advances to \(b_{i+1}\). Lean applies `exteriorHorizon` and
`budgetExact` to prove that the first \(2^{n+1}\) addressed replies are equal on
the pair. Thus the earliest possible distinguishing LOAD is \(2^{n+1}+1\).

An early opposite-verdict pair is impossible for a deterministic controller with
public length and only these LOAD observations. `noFastOppositeVerdicts` uses the
first available verdict and excludes an early correct halt on either input if the
controller is correct on both. Each LOAD costs an instruction. In the formal
controller model, for any polynomial clock \(CN^d\), set \(A=2k(d+1)\).
`polynomialBelowBudget` proves \(CN^d<2^{n+1}\) whenever
\(N\ge A(CA^d+1)\). The final theorem quantifies over all coefficients,
degrees and eventual thresholds. It covers linear, quadratic and cubic clocks.

## What the Lean result assumes

- `NativeCarryBridge.lean` proves the native width, packing-zero, carry and
  polynomial-clock lemmas, and reasons about a deterministic controller on
  addressed LOAD histories. The LOAD-prefix equality is directly against
  upstream `runDual`.
- `NativeCarryWitness.lean` defines the concrete padded byte strings at unbounded
  native lengths, proves their header bounds and equality outside word 1, and
  derives identical replies on the explicit pair. Lean also proves satisfiability
  and unsatisfiability of the corresponding thirteen-clause Boolean cores.
- `PaddedDIMACSSemantics` asks the intended DIMACS parser to accept the concrete
  strings and interpret them as those cores. The formal proof has no general
  ASCII parser theorem for this transfer. By inspection the header declares
  808 variables and 13 clauses, all clauses have three distinct in-range
  variables, and all padding consists of spaces between clauses or before the
  first clause. The twelve shared clauses force variables 8, 80 and 88 to true
  by covering all four assignments to 800 and 808 for each forced variable.
  The changed clause switches from all positive to all negative literals.
  An independent audit parses the finite core and checks the labels over the
  five used variables, with exact virtual padding at widths 256, 288 and 320.
- The controller theorem requires that termination depend only on the public
  initial state and LOAD history. Stores, ALU operations and branches of the
  specified deterministic schedule can be replayed from that history. The
  bridge does not formalize an extraction of every labeled six-instruction
  graph into this controller interface. Its conclusion is a runtime bound for
  the stated parameter family, leaving the all-time limit and other operand
  cases open.

## Scope checks

Lean transfers the equal-reply theorem to `aslsLSAS` at LOAD entry. Its
raw STORE moves across the ALU, but the marker payload is independent of the
updated cursor. The replay tested all four instruction entries, all four turn
encodings, three widths and \(k\in\{1,3,7\}\), for 144 paired runs of 8,192 LOADs.

| Schedule | Result after reaching the first exterior address |
|---|---|
| `alssPX`, `aslsLSAS`, `aslsSLSA` | Carry recurrence held through the tested bound for every sampled entry. Other-entry initialization and asymptotic transfer remain open. |
| `alssXP` | All 36 tested runs broke the recurrence on its fourth exterior LOAD. Lean verifies that the cursor-last STORE preserves a self-stamp at an alias. |

All sampled pairs kept equal replies through LOAD 8,192, including the
cursor-last cases where the carry invariant failed. These are bounded observations.
The four Batch 9 survivor pairs are outside the exact theorem's hypotheses. The
two `p/c` survivors have a nonzero marker, while the other two have a different
raw STORE payload. Their previous 16,384-LOAD results remain bounded evidence.

## Reproduce

```sh
python3 audits/alss_asls_engine/run_batch10.py "$UPSTREAM" --lake "$LAKE" --output /tmp/alss-batch10
BATCH9_TRACE_DIR="$BATCH9_OUTPUT" python3 -m unittest discover -v -s audits/alss_asls_engine
```

The runner executes a clean `lake build` for the new modules and their dependencies
with warnings treated as errors. Lean 4.19.0 reports zero `sorry`s and zero custom
axioms. Its dependency report lists only `propext`, `Quot.sound` and
`Classical.choice`. The arithmetic ledger stays at 104 open.

[Evidence ledger](../audits/alss_asls_engine/batch10-results/evidence.json) ·
[Lean build log](../audits/alss_asls_engine/batch10-results/lean-build.log) ·
[Regression output](../audits/alss_asls_engine/batch10-results/tests.log)
