# How fast can a deterministic RAM decide SAT?

## Status & How Close We Are (30 November 2026 — Wave 20 / Master Ledger v22)

**The core question remains open:** nothing in this repository proves an unconditional superlinear time lower bound (`Ω(n^{1+ε})` or `ω(n)`) for explicit `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace. Proving that for unrestricted RAMs would be a breakthrough beyond current complexity theory (stronger than existing non-relativizing / non-algebrizing / non-naturalizing lower bounds; see [research-steering.md](research-steering.md#what-counts-as-progress-on-the-lower-bound) and [what-any-proof-of-superlinear-sat-time-must-get-past.md](notes/what-any-proof-of-superlinear-sat-time-must-get-past.md)).

### Concrete Distance-to-Goal Dashboard (Verified in Pure Lean 4.19.0 Core)

Across **20 completed waves (`135 / 135` standalone pure Lean 4.19.0 proofs, `92,593` cumulative pure Lean 4 lines — zero imports, zero Mathlib, zero `sorry`/`admit`/`axiom`, zero warnings)**, here is how close each active attack vector is to its target:

| Track | Current Verified Frontier | What Remains to Close / Reach the Moonshot | Latest Ledger / Proof |
| --- | --- | --- | --- |
| **Six-Instruction RAM Control Map** (Concrete small-program `3-SAT` impossibility & superlinear `D < 1.801` exclusion) | **Expanded binary-ISA:** **`321,468 / 331,066` (`97.10%`**, open `9,598`)<br>**Primary 6-family:** **`111,210 / 115,066` (`96.65%`**, open `3,856`)<br>**`L1S0A3B2` & `G{LAA}`:** **`100.00%`** (`0` open)<br>**`L2S1A1B2` fine:** **`99.975%`** (`196,558 / 196,608`, **`50`** open)<br>**`L1S2A1B2` fine:** **`99.84%`** (`69,870 / 69,984`, `114` open)<br>**`G{LSA}` fine:** **`99.50%`** (`104,448 / 104,976`, `528` open)<br>**`L1S1A2B2` 7-op fine:** **`95.82%`** (`676,138 / 705,600`, `29,462` open) | **Close the remaining ~`2.9%` (`9,598` binary-ISA / `50` `L2S1A1B2` fine / `29,462` `L1S1A2B2` 7-op fine)** — almost all remaining open classes are genuine **adaptive writable-memory counters** (`p := p + c` with writable `M[aS] := vS` feeding back into `aL`). Closing those requires an unconditional time-space / crossing-sequence lower bound for 6-instruction writable RAMs with an unbounded counter. | [Master Ledger v22](notes/moonshot-campaign-master-ledger-v22.md) · [Zero-Slice & Orbit Lockout 95.82%](notes/l1s1a2-zero-slice-and-orbit-lockout-9582.md) |
| **Moonshot #1 — Structural & Circuit Complexity Barriers / Machinery** | Formalized constructive **Williams `NTIME → Circuit` bridge**, **Barrington `NC¹ ⊆ BP₅`**, **Kannan `Σ₂ᵖ ⊄ SIZE(nᵏ)`**, **Adleman `BPP ⊆ P/poly` & Shannon `Ω(2ⁿ/n)`**, **Fortune & Mahaney sparse-set collapse**, **Ladner NP-Intermediate (`P ≠ NP ⇒ ∃ L ∈ NP \ (P ∪ NPC)`)**, plus **Relativization / Natural Proofs / Algebrization** barriers. | Reaching an unconditional superlinear `3-SAT` RAM lower bound via the Williams / algorithmic-method route requires an **explicit `o(2ⁿ)`-time non-trivial Circuit-SAT / RAM-trace satisfiability algorithm** for a class rich enough to capture linear-time RAMs, or a new non-relativizing diagonalization with `O(n log n)`-bit snapshots. | [Ladner's Theorem](notes/ladner-theorem-np-intermediate.md) · [Barrington `NC¹ ⊆ BP₅`](notes/barrington-width5-branching-program.md) · [Kannan `Σ₂ᵖ`](notes/kannan-sigma2-fixed-poly-circuit-bound.md) |
| **Moonshot #2 — PRGs, Circuit Lower Bounds & Derandomization** | Formalized constructive pure-`Int` **Nisan–Wigderson PRG & Polynomial `(q², q, a)`-Designs**, **Håstad Switching Lemma**, **Razborov–Smolensky `AC⁰[p]`**, **Razborov Monotone Clique**, **Khrapchenko `Ω(n²)` formula bound**, and **Valiant rigidity / superconcentrator** obstructions. | Extending restricted-class lower bounds (`AC⁰`, `AC⁰[p]`, monotone, formulas, depth-2/3) to **unrestricted fan-in-2 general circuits** (`Ω(n^{1+ε})` or even `5n`) or **unrestricted RAMs** remains the central open barrier in complexity theory. | [Nisan–Wigderson PRG & Designs](notes/nisan-wigderson-prg-and-designs.md) |
| **Moonshot #3 — Proof Complexity, Communication Complexity & Space Bounds** | Formalized constructive **Atserias–Dalmau Resolution Clause-Space Bound (`Space ≥ Width - w₀`)** & unconditional `Ω(n)` **`Space(PHPₙ^{n+1}) ≥ n + 1`**, **Tree-Like (`DPLL`, `≥ 2^{n-1}`) vs DAG (`CDCL`, `O(n³)`) exponential separation via `GTₙ`**, **Lindsey's Lemma & Chor–Goldreich `R_{1/3}^{pub}(IP₂) ≥ n - 3`**, **Ben-Sasson–Wigderson width-size**, and **Karchmer–Wigderson** games. | Proof complexity bounds (`Resolution`, `Cutting Planes`, `PC`, `AC⁰-Frege`) unconditionally lower-bound **CDCL/DPLL SAT solvers**, and communication bounds lower-bound **partitioned/bounded-space RAMs**; bridging to unrestricted RAM time requires proving lower bounds for **Extended Frege** or non-oblivious RAM traces with `Θ(n log n)` writable bits. | [Atserias–Dalmau Resolution Space](notes/atserias-dalmau-resolution-space-bound.md) · [Lindsey & Randomized `IP₂`](notes/lindsey-lemma-and-randomized-ip2-cc-bound.md) |

> **Honest bottom line:** We are **very close (`97.10%`–`99.975%`)** to completely closing the **six-instruction concrete RAM control map**, and we have built a **92,593-line kernel-verified Lean 4 library** covering the major unconditional lower bounds for restricted models (`Resolution` size/width/space, `AC⁰`/`AC⁰[p]`/monotone circuits, randomized communication complexity, width-5 branching programs, `Σ₂ᵖ` circuits, NW PRGs). We are **not yet** at an unconditional superlinear lower bound for **unrestricted** `3-SAT` RAMs — the remaining gap is the genuine adaptive writable-memory counter barrier (for 6-instruction RAMs) and the non-relativizing `Θ(n log n)`-snapshot barrier (for arbitrary-size RAMs).

---

### Earlier Baseline & Established Scope (29 November 2026)

Every lower bound recorded in the initial baseline below is likewise for a restricted model, conditional, finite, or of the same order as one packed scan of the input.

The one-error encoding cost of a **single output bit** has a sharp ceiling. Among all Boolean functions of \(a\ge2\) input bits, the largest number of affine-literal clauses needed to verify a proposed output, allowing at most one even-parity clause on some satisfying witness per valid input, is exactly \(2^{a-1}\). The test “is the input zero?” attains that maximum at every width. One-variable DIMACS files of \(\Theta(a)\) bits realize this extremum on their free sign bits. Their optimal worst-case RAM clock is one packed scan. Thus even the largest possible value of this measure cannot by itself force expensive computation of the SAT verdict. [Proof and matching construction for every truth table](notes/one-parity-defect-for-a-random-access-lookup.md) · [Ordinary SAT files and matching RAM time](notes/what-one-word-and-costs-in-a-low-defect-sat-template.md#an-ordinary-sat-family-with-maximum-scalar-encoding-cost)

There is an exact size induction for encoding the relation \(z=x\mathbin{\&}y\) on \(s\) bits. Allow every literal to be an affine Boolean function of the data and arbitrary auxiliary bits. If each valid input must have a satisfying assignment with at most one even-parity clause, the optimal clause counts are \(2,8,32,128,\ldots\), quadrupling at every width. With two allowed errors the optimum is \(2^s\) at every positive even width. The corresponding ordinary three-variable SAT files have a matching \(\Theta(N/\log N)\) native clock. Appending an arbitrary disjoint 3-SAT core preserves the encoding lower bound on each satisfiable core, and processing the extension costs one scan plus at most one invocation of the core solver. [One-error proof, native solver and general tradeoff](notes/what-one-word-and-costs-in-a-low-defect-sat-template.md) · [Two-error proof](notes/two-parity-defects-for-independent-and-gates.md)

On a random proper wiring of \(m\) literal occurrences, an exact SAT program can repair up to \(c\sqrt{m\log m}\) adversarial clause-parity errors for a sufficiently small constant \(c>0\) in expected \(O(m)\) word steps, maximizing over the promised positive signings after the wiring is drawn. For every fixed \(\epsilon>0\), a polynomial expected bound covering even just the positive signings with \(m^{1/2+\epsilon}\) errors would imply \(\mathrm{NP}=\mathrm{RP}\). An error counts a satisfied clause containing exactly two true literals under the chosen witness. [Repair algorithm and weighted search](notes/weighted-repair-of-adversarial-parity-witnesses.md) · [Uniform reduction](notes/the-parity-defect-exponent-on-proper-sat-wirings.md)

Every proper 3-SAT core can now be encoded by two signed matchings of its literal occurrences. Each matching alone is uniform and reveals only the public occurrence count. Replacing one clause by eight copies adds three certified equality bits on the same variables and preserves the previous obstruction. Every satisfiable presentation requires a probe at each of its $2m$ sign pins, where $N=\Theta(m\log m)$. A globally correct solver attains $O(N/\log N)$ expected native time on uniform product permutations, even for signs chosen after seeing the wiring. Masking an arbitrary fixed core keeps that wiring fixed. [Algebraic extension and its ceiling](notes/hiding-a-growing-sat-core-in-two-signed-matchings.md) · [Expected clock and its scope](notes/random-signs-on-the-two-matching-sat-files.md)

On an ordinary SAT family carrying an arbitrary core, I obtained a sharp limit on the proposed arithmetic-compression argument. The input has two separately chosen $m$-bit portions with $m=\Theta(N)$. Even if each of two decoders knows a different entire portion, their average code length for the execution plus the logarithmic cost of the events combining the portions must reach $m/2-o(m)$ with probability tending to one. A linear-time computation of the added clauses attains $m/2+o(m)$ with the core verdict fixed. In the same family each algebraic block extension raises the number of parity constraints certifying the verdict on every input. For every fixed core, a globally correct solver checks the entire canonical family in $O(N/w)$ native instructions, including the file syntax. [Coding theorem, matching lookup and verification](notes/what-a-compressed-sat-trace-must-account-for.md) · [Exact certificate and induction](notes/affine-certificates-for-a-dense-sat-verdict.md)

On ordinary files whose verdict depends on an arbitrary embedded 3-SAT formula, a linear-time deterministic RAM must incur $\Omega(N/\log\log N)$ incorrect predictions of register bits transferred across a fixed memory division, even for a receiver that knows its full private input. On the same run it must make $\Omega(N/w^2)$ loads in addition to loading every record word. A one-bit opposite file has both properties as well. Checking the added clauses takes $O(N)$ work plus at most one call on the embedded core or its simplified encoding. [Theorem, program model, and verification](notes/forced-transfers-on-a-core-sensitive-sat-run.md)

| Result | Scope | Note |
| --- | --- | --- |
| Every bounded-fan-in Boolean circuit for 3-SAT has $\Omega(n(\log n)^\sigma)$ gates for some $\sigma>0$. | Circuit size, not RAM time. Rests on the list-distinctness theorem of the 24 November 2026 OpenAI preprint. A RAM decides the same hard files in $\Theta(n/\log n)$ steps. | [Proof and encoding](notes/checking-the-sat-circuit-bound.md) · [RAM clock on those files](notes/scan-time-on-the-dense-list-projection.md) |
| Proper ASCII 3-SAT needs $\Omega(N^3/(\log^2N\log\log N))$ De Morgan formula leaves and $\Omega(N^2/\log^2N)$ branching-program nodes. | Formula and branching-program size. The formula bound was already recorded by Williams. | [Bounds and credits](notes/formula-and-branching-program-size-of-sat.md) |
| Weak ETH implies $\Omega(n\sqrt{\log n})$ multitape time for 2-SAT. If some characteristic lacks ports, nondeterministic linear tape time is not closed under complement. | Multitape Turing machines, conditional. | [2-SAT on tapes](notes/checking-a-word-transpose-with-two-clauses-per-cell.md) · [Complement](notes/tape-time-under-complement.md) |
| SAT is not in time $O(n^{1.082})$ on a machine with one unlimited planar tape and $T^{1/4+o(1)}$ random-access scratch words. | Restricted memory geometry. | [Mixed-tape schedule](notes/mixed-tape-williams-schedule.md) |
| Linear time together with $O(n/\log^{6.155}n)$ auxiliary bits is impossible. | Time–space band. A linear-time RAM may use $\Theta(n\log n)$ bits, so this leaves the unrestricted case untouched. | [Band](notes/sat-time-space-band.md) · [Mixed profiles](notes/mixed-checkpoint-profiles.md) |
| A linear-time solver would have to retrieve nonzero data from more than $Cn/\log^{11}n$ distinct work addresses on files of each verdict. | A property of every hypothetical linear-time solver. A linear-time computation can have this property. | [Theorem](notes/fast-sat-must-retrieve-nonzero-work-words.md) |
| On one positive DIMACS file per length, every program executes at least $(2-O(1/\log w))N/w$ instructions, and every fixed program at least $(5/2-o(1))N/w$ on a second family. | Constant factors above one load per word. Programs taking $2N/w+O(1)$ and $(3+o(1))N/w$ exist on the same files. | [Two per word](notes/two-instructions-per-homogeneous-dimacs-word.md) · [Five halves](notes/generating-fresh-addresses-on-one-native-sat-file.md) |
| The exact worst-case clock of the 16-bit sign-plane SAT catalog on the four-bit RAM is nine executed instructions. Both 21-bit variants and the 20-bit predecessor also have exact clock nine. A fixed suite of 67 satisfiable negative-unit files witnesses the 21-bit lower bound. | Finite. No growth at the first extension. | [Exact nine](notes/exact-nine-step-clock-for-four-sat-words.md) · [Twenty bits](notes/nine-steps-at-twenty-tightly-packed-selector-bits.md) · [Fifth-word lower bound and nine-step program](notes/nine-steps-for-the-twenty-first-negative-unit-selector.md) |
| The hardest individual proper DIMACS file at length $N$ has point clock $2\lceil N/w\rceil+O(1)$. At infinitely many next-byte transitions this maximum falls by $\Theta(N/\log^2N)$ steps. Even a list of $2^{\Theta(N/\log^2N)}$ successors can be too small to preserve the old clock. | The minimizing correct program may specialize to the file or suite. The RAM width convention and instruction set are fixed. | [Ordinary SAT, weighted-median recognizer and exact quantifiers](notes/ordinary-sat-witness-suites-across-a-word-width-change.md) |
| A single affine one-bit extension carries a satisfiable selector file from at most eight instructions at 21 bits to exactly nine at 22, ten at 23–25 and eleven at 26–29. Its 64-bit descendant requires at least nineteen; its 65-bit descendant takes at most eighteen. | Minimum on one file over programs correct on its whole catalog. The same orbit costs at least $(5/3)N/w-O(1)$ at all large lengths and has a uniform $O(N/w)$ scanner. | [Extension and word-width drop](notes/point-clocks-along-one-affine-selector-orbit.md) · [Exact clock at 26 bits](notes/eleven-steps-on-a-single-twenty-six-bit-selector-file.md) |
| A linear-length family containing arbitrary proper 3-SAT cores forces $m$ original reads and $m-O(C+1)$ further instructions producing their addresses on both verdicts, where $m\sim N/(18w)$ and the program has $C$ stored instructions. | Exact edit degree rises by one or two at each link over every field. A fixed wrapper processes the links in constant amortized time and makes one call on the core. | [Construction, single-bit edits and native costs](notes/pivotal-address-generation-around-an-np-complete-core.md) |
| Cube-cycle clause banks: at most five omitted labels per bank is linear-time; one fixed six-omission pattern encodes arbitrary 3-SAT. | A sharp tractability threshold, not a time lower bound. | [Threshold](notes/shuffled-four-cube-cycle-banks-in-ordinary-sat.md) |
| One physical bit switches a proper 3-CNF file from accepting the entire radius-two ball on its data variables to deciding an arbitrary 3-SAT instance. Requiring radius three in the same guard construction gives a linear-time algorithm for the edited file. | Linear-time, linear-length reductions on ordinary files. | [Sharp radius and affine insertion](notes/affine-insertion-at-a-clause-of-an-ordinary-3cnf.md) |
| For $r=1,2,3,4$, an edit of $r$ variable names preserves satisfiability above normalized density $r(4/7)^4$. At equality, applying all $r$ bit flips can encode arbitrary 3-SAT while every proper subset leaves an easy model. | Ordinary ternary DIMACS, linear-length reductions, arbitrary workspace. The result describes which verdicts edits can produce. | [Sharp joint threshold](notes/joint-edits-at-the-sharp-model-density-threshold.md) · [One-bit encoding](notes/a-sharp-density-threshold-for-one-physical-sat-edit.md) |
| From five edits onward, a globally correct RAM solver takes linear time near the same normalized-density threshold even when given only the edited file. The three largest normalized densities of proper 3-CNF are exactly $1,46/49,13/14$. | A running-time upper bound on this family. Every fixed edit count is covered. | [Density spectrum and five-edit proof](notes/the-first-three-normalized-densities-of-ternary-sat.md) · [Solver for edits without a common pin](notes/a-gap-below-the-joint-edit-threshold.md) |
| On the modular SAT files at $q=5$, the largest possible numbers of unread selectors on an accepting path are **16, 26, 36 and 38** with zero, one, two and three adaptive XOR queries respectively. | Two coordinate residues are supplied for free. The bounds are exact over all admissible weights and sufficiently long files. | [One query](notes/one-adaptive-parity-on-modular-sat-files.md) · [Two queries](notes/two-adaptive-parities-on-modular-sat-files.md) · [Three queries](notes/three-adaptive-parities-on-modular-sat-files.md) |
| With two banks of $M$ unit selectors at $q=5$, a single Boolean polynomial query over $\mathbb F_5$ has exact minimum degree 40 given the two low residues. The smallest expanded certificate at zero has $\Theta(M^{40})$ terms. | Restricted algebraic query model. A RAM can evaluate the test in one pass using two counters. | [Proof, formal scope and field dependence](notes/polynomial-queries-after-the-two-low-residues.md) |
| Checking $m$ checksum verdicts separately can cost $\Omega(m^2)$ in total Boolean polynomial degree even with all preceding exact checksums supplied. The same SAT files have $O(m)$ shared gates and an $O(N)$ deterministic RAM solver on the family. | An obstruction to adding separate verification costs. The field may vary between verdicts. | [Fourier-distance proof and SAT encoding](notes/quadratic-conditional-degree-with-linear-shared-circuits.md) |
| On ordinary checksum SAT files, retaining only $r-1$ bits of an $r$-bit syndrome after preprocessing forces $\Omega(\sqrt N/\log N)$ fresh data-word probes on at least $1/2-o(1)$ of matching files. | One exact SAT decision after arbitrary nonlinear preprocessing. $N$ counts encoded bits. With unrestricted memory a fixed RAM evaluates the same family in $O(N)$ time. | [Proof, advice model and layout](notes/one-missing-syndrome-bit-after-arbitrary-preprocessing.md) · [Actual writable RAM cuts](notes/one-sat-verdict-with-arbitrary-cache-reads.md) |

### The finite-exhaustion approach and its ceiling

The working approach since 25 November has been to exhaust the smallest RAM on small SAT catalogs, find the exact clock, and look for a transformation to the next size under which the deficit survives. Its measured outcome:

- For every one of the 256 fixed binary nearest-neighbor insertion relations, the complete descendant language of a finite seed admits a packed scan. One fixed program also recovers a shortest eligible seed in the same time. Adding one global parity bit to a ternary insertion system makes history recognition NP-complete via alternating shuffle. The smallest legal step that takes an unreachable word to a reachable word has a five-symbol parent. [All binary relations](notes/every-binary-neighbor-insertion-orbit-is-regular.md) · [Shortest seeds](notes/a-shortest-seed-for-every-binary-insertion-history.md) · [Parity-controlled histories](notes/one-global-parity-bit-in-a-sat-witness-history.md)
- At a clause boundary, exactly four common continuations suffice to distinguish a matching of positive triples from every shorter proper ternary prefix, for sufficiently large matchings. With unrestricted access to the whole file a program can inspect the continuation first. [One-byte test and sharpness](notes/one-more-clause-against-frozen-prefix-recodings.md)
- Three explicit quadratic insertions cover the complete next cyclic selector catalog at every length from four bits onward. Three verdict-preserving injections are necessary. At eight to nine bits, every one of the three images admits eight executed instructions, and a common program for the full nine-bit catalog takes at most nine. [All-length cover and native clock comparison](notes/three-quadratic-images-cover-the-next-cycle.md)
- For $k$ new bits and $n\ge4k+2$, exactly $2^k+1$ verdict-preserving maps suffice to cover the complete $(n+k)$-bit cyclic catalog. They may recode the interior of a bounded window. At nine bits, the two exact continuation clocks after the first two raw words are supplied and the last bit is fixed are both five. Loading all three words and branching on the tail consequently takes at least nine instructions. [Optimal covers](notes/optimal-covers-for-several-new-cycle-bits.md) · [Native cofactor exhaustion](notes/five-ticks-after-pinning-the-ninth-cycle-bit.md)
- At the eight-to-nine-bit transition, all 16 verdict-preserving insertions depending only on the two adjacent bits have programs of at most eight instructions on their images. At the wraparound gap one seven-instruction program works for every context-dependent choice. [Clock table and executable programs](notes/local-insertions-at-the-four-bit-word-boundary.md)
- The complete cyclic selector catalogs at two through eight input bits have exact clocks **3, 4, 4, 6, 6, 7, 8**. [Full eight-bit exclusion](notes/eight-instructions-for-the-complete-eight-bit-cycle.md) · [An algebraic seven-to-eight transfer on the actual images](notes/a-degree-five-block-rule-raises-the-complete-seven-bit-clock.md) On the same sixteen original four-bit inputs, three global quadratic injections attain **4, 6, 6, 7**. One six-bit suite reaches seven with an adjacent XOR. A second requires a nonlinear map to reach seven and an adjacent OR suffices. Its images under every one of the 84 globally affine maps admit six instructions. [Verified finite clocks](notes/a-strict-clock-increase-under-one-bit-cycle-subdivision.md) · [All-length insertion rules](notes/polynomial-rules-for-subdividing-a-vertex-cover-edge.md)
- Inserting the XOR of the first two bits gives a strict algebraic clock increase on the complete seven-bit source. Its 128 actual eight-bit images have exact clock **eight**, up from **seven**. At the next insertion the 256 images of the eight-bit source have a program of at most eight instructions at the new four-bit word width. [Exact transfer, complete native lower test and next-size upper](notes/the-xor-insertion-raises-the-seven-bit-native-clock-and-stops-at-nine.md)
- On the historical sixteen seven-bit descendants of clock seven, every fixed-gap insertion that retains the old bits and preserves the verdict has eight-bit clock at most six, regardless of its algebraic degree. The sharp maximum by gap is 5, 5, 5, 6, 6, 6, 6. A cubic map retaining the original sixteen verdicts keeps the clock at seven. Across all 256 eight-bit masks arbitrary native programs need eight instructions in the worst case, and direct loads and comparisons alone need nine. [All-rule theorem and full-catalog program](notes/a-strict-clock-increase-under-one-bit-cycle-subdivision.md#every-fixed-gap-insertion-lowers-the-clock-on-the-historical-seven-bit-suite)
- The tightly packed negative-unit extension $20\to21$ preserves the exact nine-step clock. In the aligned $k$-bank version, exactly $k+1$ satisfiable examples are necessary and sufficient to force all $2k+1$ input words to be read on one of them. [Clock, hard suite and optimality](notes/nine-steps-for-the-twenty-first-negative-unit-selector.md)
- On the 16-bit cube-cycle catalog, every correct native RAM program needs at least nine executed instructions on a satisfiable mask and on an unsatisfiable mask in the same 89-mask suite. Fourteen steps suffice on the entire catalog. The lower bound survives six one-bit extensions, including 24→25 at ten steps and 59→60 at fifteen. At all six adjacent pairs a hard suite transfers unchanged in memory. Inserting the XOR of neighboring bits preserves SAT at every length. A uniform program decides this particular selector predicate in a constant number of steps per packed word. [Nine-step obstruction and one-bit extensions](notes/a-shared-nine-step-obstruction-and-the-next-native-width.md)
- With unbounded code, **every** predicate on $N$ bits is decided in at most $N+\lceil N/w\rceil$ executed instructions: one load per word and one comparison per bit. So the finite census with unbounded code measures a quantity that is $O(N)$ for every language. It can at best separate a packed scan ($N/w$) from a bit scan ($N$); it cannot show superlinear time. The measured SAT clock of nine at 16 input bits is below the clock of a typical 16-bit predicate, which is at least twelve. [Asymptotic form, 25 November](notes/worst-labelling-clock-with-unbounded-program-text.md) · [Explicit bounds at the census sizes](notes/the-ceiling-of-the-unbounded-code-clock.md)
- Concatenating independent sign-plane records does not add their clocks once a word holds several records. [Packed records](notes/which-four-word-sat-targets-finish-in-seven-steps.md)
- A superlinear bound therefore has to limit the program text: one finite program at every length, or a budget on its size. Exhaustion over program size is complete only through five stored instructions, where no program decides DIMACS SAT at any speed; every correct solver is larger. [Five instructions](notes/five-instructions-cannot-decide-dimacs-sat.md)

The steering file names the open step: to force processing beyond a scan of the packed words on a run of an arbitrary correct solver. For the per-word execution bounds and the exact clocks above, programs that meet the bound on the same files, exactly or up to a constant factor, are recorded next to them.

### What would suffice

- A speedup of deterministic RAM time by a constant number of alternations that remains valid when one memory snapshot is as long as the run, about $n\log n$ bits. [Where the hierarchy proof stops](research-steering.md#where-the-hierarchy-proof-stops)
- Or a locally bit-indexed reduction of unary-clock nondeterministic RAM acceptance to $o(t\log t)$ bits of DIMACS. [Compiler criterion](notes/compact-compilers-and-linear-sat-time.md)
- An argument that also holds relative to the oracle of [relativized-clock.md](notes/relativized-clock.md) cannot work, since linear-time SAT holds there.
- Every recorded barrier, stated with its exact hypotheses, and the two combinations of techniques that pass all of them on paper: [What any proof must get past](notes/what-any-proof-of-superlinear-sat-time-must-get-past.md)

## Layout

Start with [RESULTS.md](RESULTS.md), the index of results. [JOURNAL.md](JOURNAL.md) has the earlier research and conditional tests, the research journal, the literature checks and a list of the notes that no other file links to. [research-steering.md](research-steering.md) is the steering log of the project.

| Path | Files | Contents |
| --- | ---: | --- |
| [notes/](notes) | 990 | One Markdown note per result or attempt. Notes link to each other and to the files that check them. |
| [lean/](lean) | 692 | Lean 4 files, each run on its own as `lean File.lean`. |
| [audits/](audits) | 733 | 697 Python audits and experiments, 26 C++ programs with 3 headers, 1 shell replay script, 4 gzip-compressed JSON data files and 2 patch files. They share one directory because they import, include and open one another by bare file name. |
| [upstream-checks/](upstream-checks) | 13 | Lean files that import Mathlib, which the pinned toolchain alone does not provide. |
| [tools/](tools) | 3 | [check.py](tools/check.py), its baseline [known-failures.json](tools/known-failures.json), and [migrate_layout.py](tools/migrate_layout.py), which produced this layout from the earlier flat one. |

`lean-toolchain` and `.gitignore` stay at the root. The file counts are those of the commit that introduced this layout.

`python3 tools/migrate_layout.py` is idempotent. Run it again when a file lands at the root or when a branch made before the move is merged: it moves the new files, rewrites flat-layout links, and regenerates the list of unlinked notes in `JOURNAL.md`.

## Checking

Run the checker from the repository root:

```sh
python3 tools/check.py
```

It checks three things and prints a short summary.

1. Layout. No tracked file at the root belongs in `notes/`, `lean/` or `audits/`.
2. Links. Every relative link in every tracked Markdown file resolves to a tracked file or directory, and every `#anchor` on a Markdown target is a heading of that file.
3. Run. Every tracked Lean file is run as `lean File.lean` and every Python file in `audits/` as `python3 -B file.py`, each from its own directory, in parallel and under a time limit.

The results are compared with [tools/known-failures.json](tools/known-failures.json). The exit status is 0 when nothing regressed. It is 1 when a file that is not listed there fails, when a listed file fails without the output recorded for its category, when a link that is not listed there is broken, or when the layout check fails. Listed failures that now pass are reported and do not change the exit status.

| Option | Effect |
| --- | --- |
| `--skip-run` | Check the layout and the links only. This takes about a second. |
| `--only-links` | Check the links only. |
| `--jobs N` | Run `N` files at once. The default is 20, or the number of processors if that is smaller. |
| `--lean PATH` | Use this Lean binary. The default is `$LEAN`, then the elan toolchain named in `lean-toolchain`, then `lean` on `PATH`. |
| `--lean-timeout S`, `--py-timeout S` | Time limit for one file in seconds. The default is 300. |
| `FILE ...` | Run only the named Lean or Python files, for example `python3 tools/check.py lean/Adaptive.lean`. |

### Tool versions

Use Lean 4.19.0 with its bundled Std library and Python 3.10 or later. The finite permanent-grid and matching experiments use SymPy. The independent singleton optimization check uses NumPy and SciPy.

The rank-two modular results use a separate pinned Mathlib checkout and Lean 4.33.1. Run `bash upstream-checks/lumina-rank-two/check.sh /path/to/pinned/mathlib` to rebuild the upstream theorem and every local consequence in dependency order. The script checks the Mathlib revision and the upstream file hash. [Pinned build script](upstream-checks/lumina-rank-two/check.sh)

The baseline in `tools/known-failures.json` was recorded on 2026-11-27 with Lean 4.19.0, Python 3.10.12, NumPy 1.21.5, SciPy 1.8.0, SymPy 1.12 and g++ 11.4.0 installed as `c++`, which five audits use to compile C++20 sources.

The Lean files state the parts checked by the kernel. The asymptotic constructions, reductions, and complexity estimates are manuscript arguments.

### Known failures

Of the 1402 files that are run, 1310 pass and 92 fail for a recorded reason.

| Category | Files | Reason |
| --- | ---: | --- |
| `lean-mathlib` | 33 | Imports Mathlib, directly or through another file of `lean/`. This covers all 13 files of `upstream-checks/`, one of which also imports `OAI`. Running `lean File.lean` with the pinned toolchain provides neither library. |
| `lean-sibling-import` | 3 | Imports another file of `lean/` that needs only the bundled libraries. Running `lean File.lean` does not compile imports. |
| `python-pycosat` | 45 | Imports the `pycosat` package, which was not installed when the baseline was recorded. |
| `python-usage` | 11 | Exits with a usage error when run without arguments. These scripts need a solver path, a compiled binary, a state or output directory, an instance or a mode option. |

To record another known failure, add a line `"path": "category"` to the `failures` object of that file.

A file of the category `lean-sibling-import` checks once its import is compiled, for example from `lean/`:

```sh
lean -o /tmp/NestedClauseCycle.olean NestedClauseCycle.lean
LEAN_PATH=/tmp lean EightTerminalCycle.lean
```

The same baseline lists 6 relative link targets that do not resolve.

| Reason | Links |
| --- | ---: |
| Mathematical notation in which a parenthesis follows a closing bracket; not a link. | 5 |
| Link to a note that is not committed. | 1 |

### Commands quoted in notes

Notes quote commands with bare file names, such as `python3 some_audit.py` or `lean SomeFile.lean`. Run Python, C++ and shell commands from `audits/` and Lean commands from `lean/`.
