# Batch 11 — End-to-end native DIMACS runtime lower bound

Batch 11 starts at `f9e96439aae8bf5116674c6cbaf53fa799f912c2`. The live
upstream HEAD matched the Batch 10 pin, `5fe4f5921663279ebc3fe672994f604444138887`.
The read-only arithmetic reconciliation found the same 104 working open entries.

## Final theorem

```lean
theorem noPolynomialNativeDIMACS (g : Program) (k C degree threshold : Nat)
    (hk : 0 < k) : ¬ PolynomialRAMCorrect g k C degree threshold
```

For every covered fixed program and every fixed positive step magnitude
\(k\), no polynomial native-instruction clock \(CN^d\) suffices to decide
proper ASCII DIMACS 3-CNF on every valid input beyond any length threshold.
Here \(N\) is the actual encoded bit length and
\(w(N)=16\lceil\log_2(N+2)/16\rceil\). For sufficiently large lengths in the
explicit padded witness sequence, both correctly terminating executions
take more than \(2^{\lfloor 2^{w(N)}/(2k)\rfloor+1}\) native steps, which is
at least \(2^{\lfloor N/(2k)\rfloor+1}\).

The schedules start at LOAD with zero cursor and raw registers. A cursor
STORE writes \(M[p]\gets p\). The last STORE writes \(M[x]\gets0\).
The ALU writes \(p\gets(x-k)\bmod 2^{w(N)}\). Both branches lie on
the simple six-vertex cycle, each with a continuing edge and a direct
terminal edge. Their tests may depend on the public length and two
registers. The modeled tests therefore include native register and word
comparisons, including public word-width information derived from length.

| Ledger key in `(order,vp,vx,u,v,opcode)` order | Covered representative |
|---|---|
| `(alssPX,p,c,x,c,sub)` | `alssPX`, LOAD entry |
| `(alssPX,p,c,c,x,rsub)` | `alssPX`, LOAD entry |
| `(asls,p,c,x,c,sub)` | `aslsLSAS`, LOAD entry |
| `(asls,p,c,c,x,rsub)` | `aslsLSAS`, LOAD entry |

The `c` classifier role denotes a literal. In this subfamily the raw
STORE literal is zero and the ALU literal encodes \(k\). The reverse
subtraction key uses the same ALU function. The `asls` ledger rows have
other representatives outside this theorem. No result is claimed for
arbitrary entries, other STORE orders, other control graphs,
length-dependent \(k\), or unrestricted 3-SAT RAM programs. Eventual
correctness at unbounded time remains open for this subfamily.

## What Lean checks

- **Bytes to DIMACS.** Upstream formalizes packing examples, length bounds,
  and execution refinements. It does not supply a general Lean DIMACS parser
  for this witness. `NativeDIMACS.lean` implements the required comment-free
  proper 3-CNF fragment with byte-level ASCII tokenization, decimal
  variable/clause counts, signed nonzero in-range literals, distinct
  variables within each clause, and zero clause terminators. It checks the
  exact parsed clause lists for every padded witness length. A symbolic
  whitespace lemma handles padding of arbitrary length at a token
  boundary without expanding the huge file. Lean proves the two strings
  have the exact native bit length, differ at exactly word 1 when packed,
  and have opposite SAT semantics. `paddedSemantics` constructs the
  former `PaddedDIMACSSemantics` hypothesis from these proofs.
- **RAM to observation controller.** The upstream `runDual` model
  specifies continuing data turns. `NativeCarryRAM.lean` adds the two
  on-cycle branch sites and assigns one instruction to each LOAD,
  STORE, ALU operation, or branch. A terminal label itself is free.
  Continuing turns are proved equal to upstream `stepDual` for both
  schedules. An addressed LOAD reply reconstructs the loaded register,
  each ordered write, the updated cursor, and each branch decision
  until an exit or the next LOAD. `nativePairObservations` proves equality
  of the full observable prefixes through the horizon, including
  early exits when present. `extractController` proves that each stopping
  run yields its first verdict from the common LOAD-history model and
  uses no more LOADs than executed steps.
- **Asymptotic composition.** `nativePairStepBound` proves the lower bound
  for both correctly terminating runs. `noPolynomialNativeDIMACS`
  combines the parsed, unbounded family with Batch 10's verified
  native-width, carry, and polynomial domination theorems.

## Verification and evidence

A clean Lean 4.19.0 Lake build used warnings as errors. The final theorem reports

```text
'SixSlotNativeCarry.NativeRAM.noPolynomialNativeDIMACS' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are zero `sorry`s and zero custom axioms. All 28 engine tests pass,
with all four Batch 9 stream hashes independently reproduced. A separate
instruction replay checked 12 continuing pairs through 2,048 LOADs and
80 timed early-exit pairs, covering the two branch sites and every gap
placement at widths 256 and 288. The two width-dependent fixtures
with \(k=H-1\) still distinguish at LOAD 2. These are bounded checks.

The evidence ledger marks the four scoped rows `runtime_excluded`
and leaves `correctness_excluded` false. The unrestricted-correctness
ledger stays at 104. PR #3 stays frozen at `43b3a9a`.

See the [standalone proposed PR](alss-asls-batch-11-upstream-pr.md),
[Lean build log](../audits/alss_asls_engine/batch11-results/lean-build.log),
[test log](../audits/alss_asls_engine/batch11-results/tests.log), and
[evidence ledger](../audits/alss_asls_engine/batch11-results/evidence.json).
