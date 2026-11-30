# Prove an exponential native DIMACS runtime bound for two zero-marker STORE schedules

This draft builds on Anatoly Yakovenko's six-instruction RAM model and
`LangtonsAntArithRefinement.runDual`, pinned at
`aeyakovenko/3sat@5fe4f5921663279ebc3fe672994f604444138887`.

## Result

```lean
theorem noPolynomialNativeDIMACS (g : Program) (k C degree threshold : Nat)
    (hk : 0 < k) : ¬ PolynomialRAMCorrect g k C degree threshold
```

The theorem quantifies over every coefficient, degree, and eventual
threshold. For the concrete paired DIMACS files, both correctly
terminating runs require more than
\(2^{\lfloor 2^{w(N)}/(2k)\rfloor+1}\) native instructions once
\(2^{w(N)}\ge16k+32\). The encoded bit length is \(N\) and upstream's
native width is \(w(N)=16\lceil\log_2(N+2)/16\rceil\).

The proof parses the exact padded ASCII byte strings into proper 3-CNF,
proves their opposite SAT semantics and single packed-word edit, checks
that each continuing timed turn agrees with upstream `stepDual`, and
extracts the first verdict from the addressed LOAD history. The
binary-carry argument prevents a differing reply through the certified
horizon. The parser and execution refinements are proved in Lean.

## Scope

LOAD entry, zero cursor and raw registers, simple six-vertex cycle with
two on-cycle branch sites and direct terminal edges, cursor self-STORE,
raw STORE of zero, and fixed \(p\gets(x-k)\bmod 2^{w(N)}\) for \(k>0\).

| Operand key | Schedule |
|---|---|
| `(alssPX,p,c,x,c,sub)` | `alssPX` |
| `(alssPX,p,c,c,x,rsub)` | `alssPX` |
| `(asls,p,c,x,c,sub)` | `aslsLSAS` |
| `(asls,p,c,c,x,rsub)` | `aslsLSAS` |

The `asls` keys are covered only for the displayed representative.
The bound concerns runtime. Unrestricted correctness and the other
entries, schedules, and parameter values remain open. The working
unrestricted-correctness ledger stays at 104.

## Verification

```text
Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
'SixSlotNativeCarry.NativeRAM.noPolynomialNativeDIMACS' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
Batch 11 build passed: 0 sorrys, 0 custom axioms
Ran 28 tests
OK
```

The independent replay covered 12 continuing pairs and 80 timed
branch-exit pairs, preserved the width-dependent LOAD-2 counterexamples,
and reproduced all four Batch 9 stream hashes.

## Reproduce

From the Batch 11 research checkout, set `UPSTREAM` to a local checkout
of the pinned upstream revision and `LAKE` to Lean 4.19.0's actual Lake
binary. Run

```sh
python3 audits/alss_asls_engine/run_batch11.py "$UPSTREAM" --lake "$LAKE" --output /tmp/alss-batch11
python3 -m unittest discover -v -s audits/alss_asls_engine
```

To exercise the Batch 9 trace checks as in the published test run,
regenerate those traces and set `BATCH9_TRACE_DIR` before running the tests.

```sh
mkdir -p /tmp/alss-batch9-traces
PYTHONPATH=audits/alss_asls_engine python3 -c 'from pathlib import Path; from run_batch9 import continuations; continuations(Path("/tmp/alss-batch9-traces"))'
BATCH9_TRACE_DIR=/tmp/alss-batch9-traces python3 -m unittest discover -v -s audits/alss_asls_engine
```

[Full Lean build log](../audits/alss_asls_engine/batch11-results/lean-build.log) ·
[Regression output](../audits/alss_asls_engine/batch11-results/tests.log) ·
[Evidence ledger](../audits/alss_asls_engine/batch11-results/evidence.json)
