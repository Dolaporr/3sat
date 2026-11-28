# SAT Lab — Verifying Financial Invariants

**Result.** A ledger can preserve its total and protect the other market while settling the wrong amount. A deliberately faulty rule passes both properties on every one of 65,536 inputs. The exact-payment oracle finds a mismatch with one unit of collateral. Separately, the pinned Percolator TypeScript funding packer agrees with the round-4 manifest vector and the four unsigned 16-bit lanes used by the Lean funding function.

Open [the offline lab](index.html) in a browser. The browser enumerates inputs locally. [Ten-second demo](demo.gif) · [solver output](results.json) · [upstream regression patch](upstream.patch) · [integration notes and issue draft](UPSTREAM.md).

## Two experiments and their evidence

| Experiment | Question | Result |
|---|---|---|
| Synthetic single funding tick | Can one transition violate conservation, isolation or exact settlement? | 15 SMT queries across five implementations. Six satisfiable, nine unsatisfiable. Independent Python enumeration agrees on each result and each least witness. |
| Actual client ABI | Is the funding word preserved through packing and CreateMarket serialization? | 541 valid calls and eight guard rejections in the pinned-body runner. Four full instruction fixtures in the patch cover reward/no-reward layouts. The 71 local upstream unit tests including the new test passed. |
| Fixed-width ABI expression | Could one symbolic input lane be recovered incorrectly? | Z3 returned UNSAT over four unconstrained 16-bit fields. The encoding translates the pinned packer's final expression and checks Lean source patterns. This covers the transport layout, including values the client legitimately rejects. |
| Local execution | Will an actual token transfer produce the reference balances? | Six synthetic LiteSVM cases. Four executed SPL transfers, including zero, and two host-rejected ticks. The harness reads back all three token balances. The host supplies funding and guards. Percolator bytecode is outside this test. |

## Mathematical note

Let the ordered input be $(p,r,s,q,f)$ with payer, receiver and protected reserve in $[0,15]$, and quantity and mock rate numerator in $[0,3]$. One tick owes $d=\lfloor q f/4\rfloor$. When $p\ge d$ and $r+d\le15$, the specification returns $(p-d,r+d,s)$. Otherwise it returns $(p,r,s)$. The reference implementation uses a four-bit unsigned product, sufficient because $3\times3=9$. The specification and observed balance sums use mathematical integers. A modular sum could hide a wrap.

For each candidate transition to $(p',r',s')$, Z3 looks for a witness to the negation of each property.

| Property | Predicate | Incorrect implementation that exposes it |
|---|---|---|
| Conservation | $p'+r'+s'=p+r+s$ | Debit the payer and omit the credit. |
| Isolation | $s'=s$ | Flip the reserve’s low bit on a positive payment. |
| Exact settlement | The first two output balances equal the specified balances. | Divide before multiplying or truncate the product to three bits. |

The early-division control yields $\lfloor q/4\rfloor f=0$ everywhere in this domain. Its least exact-settlement witness is $(1,0,0,2,2)$. The expected balances are $(0,1,0)$ and the observed balances are $(1,0,0)$. The narrow product control first differs at $(2,0,0,3,3)$, where $9\bmod8=1$. This makes the two controls distinguishable despite identical pass/fail patterns. “Least” uses lexicographic order on the five input coordinates. Repeated SAT queries minimize each coordinate. Python separately walks the product space in order and checks the entire witness and each resulting balance. These are planted faults in this model.

## Lean and SMT answer different questions

At the release revision, Percolator's Spec.lean defines stockExact as the sum of capital, insurance, residual, surplus and rewards equalling the vault. Its mulDivDown specifies a natural-number floor with a zero-divisor convention. Its Refinement.lean theorem computeBuiltInFunding_bounds_and_deadband quantifies over successful calls and states bounds including funding no greater than the remaining budget and zero magnitude at zero elapsed time. Its ThreatModel.lean includes a cross-margin non-contagion theorem. INVARIANTS.md maps named statements to their model and handler coverage. These are source-level theorem statements inspected in this sprint. We did not recompile the proof corpus.

The toy reserve is one scalar. Percolator's actual isolation uses portfolio legs, maintenance-margin locks and market accounting. Its funding engine uses elapsed slots, a premium, a deadband and a budget. The toy omits signed funding, multiple steps, prices, open interest, insurance, fees and account authorization. Observing final balances cannot distinguish a rejected operation from an accepted zero payment. A single fixed finite domain does not cover larger widths or different transition systems.

Lean checks a supplied derivation under its definitions and hypotheses. Here Z3 decides satisfiability of an explicitly encoded violation; the browser and Python check the finite model by enumeration. The bit-vector ABI query is exhaustive for its fixed wire widths. It does not model TypeScript compilation, Lean execution, fees or admissibility of a market configuration. Solver complexity can grow rapidly with the number of positions and ticks. None of these experiments establish a worst-case SAT lower bound.

## Reproduce

Use Python 3, a discoverable Z3 shared library (tested 4.13.3.0), Git and Node 24. Run in this directory. Use fresh sibling dependency clones at locations of your choice.

```sh
python verify.py > /tmp/financial-results.json
diff -u results.json /tmp/financial-results.json
git clone https://github.com/aeyakovenko/percolator-cli /tmp/percolator-cli-lab
git clone https://github.com/aeyakovenko/percolator-lean /tmp/percolator-lean-lab
node abi.mjs /tmp/percolator-cli-lab /tmp/percolator-lean-lab /tmp/lanes.smt2
diff -u lanes.smt2 /tmp/lanes.smt2
python -c "from verify import query; from pathlib import Path; print(query(Path('/tmp/lanes.smt2').read_text()))"
python -m pip install solders==0.27.1
python litesvm_check.py
python -m pip install playwright
python -m playwright install chromium
python browser_check.py
```

A different Z3 build can change the version string. Keep Python assertions enabled. See [the patch instructions](UPSTREAM.md) for the actual client unit suite. Browser checks compare all 15 results and least witnesses with the recorded SMT output and exercise the controls at 375px width. Run the SMT check first to detect a stale fixture. The page has no runtime dependencies or network requirement.

## Source provenance · 28 November 2026

| Repository | Observed default HEAD |
|---|---|
| aeyakovenko/percolator-cli | 08e3422f3997997aa226cfdd92c923bdacc3b39f |
| aeyakovenko/percolator-lean | 8774e8634dacbe7cb249f9b82d300284abe8fd96 |
| aeyakovenko/lean-svm | 41f10c64dc09dc9c7a1dda64bfa3e123c1f10cb5 |
| aeyakovenko/3sat | a4f03878e82002a5b72a80af44e218eafc02f6e1 |
| Dolaporr/3sat | 541b705d293ff95f193253f6046f1228b1075b6f |

The CLI README and round-specific manifest identify round 4 with source 887ba025a0f3c5429dba128756ff2f5364449c03. The generic lean-mainnet.json names bb54ac6 and older addresses. Read-only, finalized RPC returned all four round-4 executable accounts, their upgradeable-loader ProgramData, upgrade slots and ELF payloads. [chain.json](chain.json) records allocated-payload hashes including padding. The queries span several slots. No round-4 reference binary or matching compiler revision was established. An address, slot and payload digest do not attribute the executable to a Git commit. The build uses Lean 4.36.0 and a sibling lean-svm path dependency. Compile determinism for fixed inputs does not identify which compiler was used. Kernel statements, the compiler’s modeled semantics, Agave runtime behavior, SPL execution and oracle truth have different evidence requirements.

Lean HEAD is one commit beyond the reported build. The diff spans 20 files, including Spec, Program, Refinement, new OracleAmmMatcher, and the LiteSVM tests. HEAD theorem coverage cannot be assumed for the deployed build. The README records earlier fixes for account reuse and cross-market loss, and retirement of the previous ABI. The published bounty pays captured mainnet funds only, with no separate report or local-test award. This sprint ran no live transaction. The published table includes a fourth AMM allocation despite the older headline amount; we did not measure prize balances.

The production 3sat.live page inspected here is a static reader using index.html, js/lab.js, js/sat.js and generated data scripts. The default branch and pre-existing public branches of the supplied fork have no matching site entry point. This branch provides a standalone, dependency-free page in the reader's teal, pink and monospace style. The production domain was not deployed.

## Prioritization

| Rank | Candidate | Mathematical significance / reproducibility / incremental coverage / effort |
|---|---|---|
| 1 | Funding ABI round trip | Narrow, exact and reproducible. Existing client guards check a raw word at offset 28; the added fixture starts at named fields and covers both instruction layouts. Small upstream patch. |
| 2 | Synthetic exact settlement versus conservation | Demonstrates independence of properties, gives minimal witnesses and clean positive controls. Small bounded domain and modest implementation effort. |
| 3 | Full funding update refinement in LiteSVM | More protocol coverage, but credible results need an independent full specification, pinned binaries and runtime fixtures. No coverage claimed. |
| 4 | Whole-portfolio conservation and isolation | High significance; existing formal coverage and historical patches make new coverage expensive to establish. The scalar teaching model does not discharge those obligations. |
