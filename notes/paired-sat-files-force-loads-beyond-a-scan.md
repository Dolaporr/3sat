# A one-bit SAT pair that forces extra loads after charging a whole input scan

Fix a nonempty finite roster of $r$ correct deterministic SAT programs with unrestricted writable memory on the aligned, single-load RAM below. At arbitrarily large lengths $N$, there are two ordinary proper DIMACS files differing in one bit, with opposite verdicts, on **each** of which every roster member executes
\[
          \#\mathrm{LOAD}\ \ge\ N/w+\Omega(N/w^2).
\]
Write $D=N/w-1$. On the same pair, each program makes at least $\lfloor(D-1)/r\rfloor$ distinct original record loads before its first observation of the changed bit. For one program the change is in the **last** newly read record. The extra loads in the inequality are actual rereads of original words or retrieves of stores from an earlier part of the execution. They may occur before or after the runs diverge. Under the separate-operation ISA, the same inputs also require $2N/w+\Omega(N/w^2)$ executed instructions for each fixed roster member.

A single globally correct RAM solves the entire displayed family in $O(N)$ steps. Thus one pair can force more loads than physically present words, including a common long prefix before its verdict-determining edit. The overhead proved here can coexist with linear running time in encoded bits. The earlier three-phase theorem supplied the full-baseline load count only on positive files. [Three-phase revisit theorem and its discrepancy calculation](three-phase-revisits-on-ordinary-sat-files.md)

## One parity switch in every occupied record

Use $n$ vertices, $3\mid n$, and $a=4096$ lanes. Each vertex has an arbitrary $a$-bit symbol. In lane $l$ partition the vertices into triples and AND their lane-$l$ bits within each triple. Let $G$ be the XOR over the resulting $an/3$ triple products. As in the three-phase theorem, choose partitions so every balanced division of the vertices into three groups has at least $48n$ triples meeting all three groups. The cited martingale and union bound prove such partitions exist for every sufficiently large $n$; the first successful tuple in finite enumeration suffices.

Reserve the first physical word for the header and the seven proper clauses which force three distinct anchor variables $f_1,f_2,f_3$ false. Each remaining physical word is a record. There are initially the following records.

* For every vertex $v$, one private record pins the flag for its symbol $s_v$ using $(F_{v,s_v},f_1,f_2)$.
* For every $v$, every possible symbol $s$, and every lane $l$, one public record gives the implication from $F_{v,s}$ to the appropriate literal on the lane variable $X_{v,l}$. Pad this binary clause with $f_1$. The selected flag forces every lane to its designated bit.
* For every triple, one public record implements its two binary AND gates and a running XOR. Standard gate equivalences use respectively three, three and four proper clauses, using $f_1$ for padding binaries and a false anchor as the initial parity. Let $G$ also denote the final parity wire.

Hence the number of records is $D=n(1+a2^a)+an/3=bn$ with fixed $b=1+a2^a+a/3$. Give each record $j=1,\ldots,D$ a separate switch $e_j\in\{0,1\}$. Use fresh variables $U_j^0,U_j^1$ with identifiers $10j+2,10j+3$. All other identifiers can end in digit 1 by relabeling. Within the record add
\[
 (U_j^{e_j},f_1,f_2),\quad
 (U_j^0,U_j^1,f_1),\quad
 (\neg U_j^0,\neg U_j^1,f_1).
\]
These three clauses force $U_j^1=e_j$. Add the four clauses for $p_j=p_{j-1}\oplus U_j^1$ with $p_0=f_2$. In the last record require $p_D\ne G$ with two binary clauses padded by $f_1$. Each clause contains three distinct variables. On every assignment to the input fields, the SAT verdict is exactly
\[
                       G(s)\ \oplus\ e_1\ \oplus\cdots\oplus\ e_D .
\]
For existence when this bit is one, take the selected flags true, the unused flags false and the gate values from their circuits. Conversely every satisfying assignment obeys all the displayed forced values. Flipping any $e_j$ changes a single ASCII digit, from 2 to 3 or back, in its selection clause. That is **one bit** of one physical word. The two complementary literals elsewhere in the same word keep their fixed spellings. Changing one $s_v$ at fixed switches affects just the original private word for $v$.

Use $w=512\lceil\log_2(N+2)\rceil$ bits on all files and a constant number of registers per fixed program. To make $N$ consistent choose the least integer $h\ge1$ with $512h(D+1)+2\le2^h$, put $N=512h(D+1)$ and $w=512h$. Minimality at $h-1$ gives $2^{h-1}<N+2$. Each slot therefore has $64h$ bytes. The largest variable number is $O(D)$ and each decimal token costs at most $(\log_{10}2)h+O(1)$ digits. At most nineteen ternary clauses share a slot. Their 57 variable occurrences, signs, terminators and newlines fit in $64h$ bytes for all sufficiently large $h$. Pad each slot with trailing ASCII spaces. The header and seven anchor clauses also fit one slot and have fixed text at each scale. This is a conventional logarithmic word width with a fixed, deliberately generous coefficient.

## A common set of input words and actual cross-interval retrieves

Fix all $e_j$ publicly and vary the $n$ private symbols independently and uniformly. A solver must read the original contents of **every one of the $D$ records**, since a one-bit edit there reverses its answer. An unseen original overwritten before being read could never distinguish that edit. This includes the circuit records and both SAT verdicts.

Cut after discovery of the first $n/3$ and $2n/3$ distinct original private symbol words. Let $I$ count private words whose original contents are loaded in at least two intervals. Let $K$ count distinct addresses where a load retrieves a word last stored in a strictly earlier interval. This includes stores of zero. Let $H_P$ bound the number of controllers of a fixed program $P$ at this word width, including its registers and code location. For the roster define
\[
 B(n)=2(n+1)\sum_P H_P^2\,
          \left(\frac{1594323}{4194304}\right)^n .
\]
The probability that any $P$ has $aI+(3w+3)K\le n$ is at most $B(n)$ for every fixed switch setting.

Here are the ingredients of the transfer. Each private word is computable from one symbol and the public switches. Every other word is public. For fixed discovery groups, handoff controllers and sign, a certificate supplies a repeated-input mask and the symbols for $I$ repeated inputs. Its carried-address slots list the relevant addresses and the last store or absence of a store in each of the first two intervals. Each interval can replay its own group, authenticate its listed inputs and stores, and check its endpoint. For every earlier/later interval pair, ensure the earlier writes avoid unlisted later loads that claimed to read the initialized value before a local write. This last check depends only on the two groups. It ensures no unreported writable-memory interaction spoils the replay. Thus each passing certificate is monochromatic on an intersection of three pairwise tests. The fixed switch parity changes the claimed sign by a public constant. Conditional on all bits outside the crossing triples, the verdict remains generalized inner product of at least $48n$ disjoint triples up to that sign. Its monochromatic mass is at most $(3/4)^{12n}$. The $3^n$ group choices, $2^n$ masks, at most $2^n$ remaining field choices under the cheap inequality, the split choices, sign and controllers give $B(n)$, exactly as in the earlier theorem. No assumption on runtime, scratch usage, read order or gate evaluation order enters. [Replay details](three-phase-revisits-on-ordinary-sat-files.md) · [Babai, Nisan and Szegedy on multiparty discrepancy](https://doi.org/10.1016/0022-0000(92)90047-M)

On a run outside this event the $I$ extra original loads and the $K$ store-sourced loads are distinct from the $D$ compulsory first loads. For large $n$, $3w+3\ge a$, so
\[
        \#\mathrm{LOAD}\ge D+I+K>D+n/(3w+3).
\]
Since $D=bn$, $N=w(D+1)$ and $b$ is fixed, this gives the claimed excess over $N/w$.

In the repository's separate-operation ISA with fixed-label branches, a program with $C$ stored instructions can supply just $O(C+1)$ input addresses from its immediates and metadata. Input words are ASCII throughout, including on either side of the single edit. Their most significant byte is at least 10 in either endianness, so none can be a small record address in $[1,D]$. Zero scratch supplies none of these positive addresses. A load or store copies an available word, and a numerical instruction creates at most one new numerical value. The first appearances of the other $D-O(C+1)$ mandatory small addresses therefore require distinct numerical steps. These are disjoint from the LOADs, and $K$ stores are also necessary. Adding costs gives the executed-instruction claim for fixed programs. [Address production and ISA conventions](address-production-and-a-program-size-lift.md)

## Simultaneous opposite files and a late common edit

Fix any subset of $n$ marked records in advance and any switch setting on all other records. Let the $n$ chosen switches range over their entire cube, and include all single-switch neighbors of these settings, including changes outside the chosen subset. There are at most $(D+1)2^n$ settings. Union-bounding $B(n)$ over them works for one common symbol vector with probability tending to one exponentially in $n$. Indeed $D=bn$, all fixed $H_P$ are polynomial in $n$ and $2(1594323/4194304)<1$. Every resulting file pays the excess, and adjacent cube vertices have opposite verdicts. This gives a dimension growing linearly with the number of symbol words. The constants in the physical length are exceptionally large.

Pick any cube vertex for the base file. The first $q=\lfloor(D-1)/r\rfloor$ distinct original record loads by each of the $r$ programs mark at most $rq<D$ records in total. Flip the switch of a remaining record. The base and the single common neighbor are among the good settings, so their complete runs meet the LOAD bound for every $P$. For each $P$ the executions are identical until its first original load at the edited record, which follows at least $q$ distinct original record loads. This gives $q=D-1$ for one solver. It places no release-order constraint on what a solver can read.

For the running-time control, one globally correct RAM checks the seven anchor clauses and uses their implied false values. It applies ordinary queue-based unit propagation with occurrence lists, reporting a definitive contradiction or a satisfied clause list when either occurs. It falls back to a complete solver otherwise. On all files above the selected flags are pinned, all their lane bits are forced, every other original flag is either forced false by a differing lane or its implications are satisfied, and the gates and all switches are determined. Thus propagation settles the verdict. Scanning ASCII digits, building the occurrence lists and performing propagation use $O(N)$ native steps because the declared name ceiling and the occurrence count here are $O(D)$. One can fall back on other inputs where indexing a name would exceed the fast path's allocation. This evaluator can take an ordinary polynomial-time predicate as its fast path and remains globally correct on SAT. The forced revisits charge information retained or fetched on a single execution. They can be paid by an actual linear-time algorithm on these files.

There is a separate limitation on making this switch operation global. If every ordinary formula reduced in polynomial time to a member of a verdict-preserving family and a polynomial-time rule always named a valid opposite edit on its image, composing the two maps would reduce UNSAT to SAT. That would imply NP equals coNP. The present efficient opposite edit is guaranteed on the displayed family; it gives no reduction of that kind from arbitrary SAT.

The finite audit uses one and two lanes and parses the emitted DIMACS bytes back into proper ternary clauses. Generic DPLL and propagation from the verified anchor values agree on 16 base files and all 285 tested single-row switches. It also changes private symbols, verifies isolation to their own words, and exhausts the common-late-index count for short discovery rosters. A separate two-list disjunction fixture parsed 32 base files. All 120 single-row switches on equal lists reversed the verdict and all 360 switches on unequal lists preserved SAT. The $a=4096$ spreading inequality and general RAM replay are mathematical arguments. Historical priority of this paired extension is undetermined. [Audit script](../audits/paired_pivotal_revisit.py)
