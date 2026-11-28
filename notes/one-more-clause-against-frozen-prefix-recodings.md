# A one-byte increase that verdict-preserving prefix maps cannot cover

Consider an ordinary proper ternary DIMACS file split between clauses. A prefix map may rewrite the entire prefix, change its variables and update the header. It appends the original continuation verbatim. To preserve the verdict it must work for every allowed continuation. This is the map property used to extend the cyclic selector catalog with an unchanged exterior. On ordinary SAT an obstruction already occurs between two consecutive, nonempty byte lengths. [Local maps for cycles](optimal-covers-for-several-new-cycle-bits.md)

## One byte and seven test clauses

Let the target prefix consist of $m$ disjoint positive triples using the names $1,\dots,3m$ once each. Spell a body row as `i j k 0` followed by a newline. Its minimal total byte length is
$$
B=\sum_{i=1}^{3m}\operatorname{digits}(i)+5m .
$$
Any proper ternary prefix of at most $B-1$ bytes omits at least one of these names. Containing all of them would require at least their total number of digits, at least $m$ clauses, and at least three literal separators, one terminator and one following separator per clause. Negative signs and extra occurrences can only increase this length. The cut includes the separator before the unchanged continuation.

Let $v$ be an omitted variable and $T$ its target triple. Form two suffixes on the three names of $T$. The first pins all three false. The second changes just $v$ to true. To pin an assignment, use the seven proper signed clauses forbidding the other seven assignments on these names. The target with the first suffix is unsatisfiable. With the second it is satisfiable, because the other positive clauses have disjoint variables. A source missing $v$ gives the same verdict for both suffixes. A satisfying assignment can switch $v$ to meet the other pin without changing the source. This applies even with private existential auxiliary variables in the source and with no time or program-size bound on the maps. Taking the zero pin and each of the three single flips per triple gives a universal suite of $4m$ suffixes.

In particular no collection of source-prefix maps with the stated preservation property can cover this target prefix. If any map sends a smaller prefix to it on one continuation, its prefix output is the same on the two distinguishing continuations. This remains true when an outside dispatcher may inspect the entire file to choose among those globally preserving maps.

The two byte lengths can use the same header. For $m\ge4$ take the target triples $(1,2,3),(4,5,6),\ldots$. Replacing 10 by 9 in $(10,11,12)$ gives a legal source with $m$ clauses and precisely $B-1$ body bytes. The declared largest name and the total clause count may be identical in both catalogs. At $m=4$, name 12 still occurs in the altered row. The seven suffix clauses can be padded to one fixed byte length using legal whitespace, so the two levels are also consecutive in total encoded byte length. Alternatively fix the same variable bound $3m$ and allow a source to choose its own number of clauses. Any source that mentions all $3m$ required names has at least $m$ clauses and cannot have a shorter header than the minimal target header with the seven suffix clauses. This gives the same total-length obstruction. The exact-length claim uses ordinary DIMACS, in which an identifier below the declared bound may be unused.

The seven-clause fact that differing proper prefix functions admit short distinguishing continuations was already proved in the journal. Here the same two suffixes work against every candidate missing a specified name, and the byte count forces such an omission on every smaller candidate. The bare matching has a known model. The class with an unrestricted continuation contains an NP-complete decision problem, since an arbitrary proper 3-CNF on fresh names can be appended to a satisfiable matching without changing its verdict. These particular seven-clause test inputs have a direct decision procedure. [Earlier exact seven-clause residual bound](exhaustive-prefix-states-for-small-3cnf.md)

## Letting the inverse choose a different shorter prefix for each test

Fix a target $F=C_1\land\cdots\land C_m$ of variable-disjoint proper triples with arbitrary signs. Prepare a finite list of candidate CNFs $G$ with at most $c<m$ clauses each. Require each usable candidate to preserve the positive result on the empty continuation. Equivalently each candidate must be satisfiable. At a subset $S\subseteq[m]$ the dispatcher may choose any candidate in the list, with complete knowledge of $S$ and at no computation cost. Use a continuation $Q_S$ expressing that at least one $C_i$ with $i\in S$ is false.

The continuation has $O(|S|)$ proper clauses and helper names fresh for the matching and for the entire finite candidate list. Choose one witness bit $z_i$ per $i\in S$, assert $\bigvee_{i\in S}z_i$, and impose $z_i\Rightarrow\neg\ell$ for every literal $\ell$ of $C_i$. A chain of binary OR equivalences realizes the wide disjunction. A clause shorter than three expands to all signs of fresh padding variables. The resulting formula has a satisfying helper assignment for precisely the wanted assignments of the original names. A reserved test namespace suffices. Equivalently the candidates are frozen before the tester chooses a fresh renaming. This freshness is essential for this version. A candidate allowed to pin a known test gate could affect the continuation directly. The empty positive test may use an unconstraining disjoint satisfiable filler.

Write $E(G)=\{i:G\models C_i\}$. Then $|E(G)|\le c$. Choose a satisfying assignment of $G$ and one true literal per clause. Fix the variables of those selected literals as in the assignment. Every extension satisfies $G$. For each entailed $C_i$, at least one selected variable must fix one of its literals true. Otherwise set all its still-flexible literals false to falsify that clause while retaining the selected true literals. The $C_i$ have pairwise disjoint variable sets, so the selected variables can account for at most $c$ entailed clauses. This argument also covers candidates with wider clauses and fresh private variables.

For nonempty $S$, the target always rejects $Q_S$. The source $G$ rejects $Q_S$ exactly when $S\subseteq E(G)$. It follows that the minimum number of candidates that can reproduce the required verdicts on every $k$-element test equals the classical covering number $C(m,c,k)$ for $1\le k\le c$. Indeed each $E(G)$ can be extended to a $c$-subset, and a covering design is attained by using the actual subprefix $G_B=\bigwedge_{i\in B} C_i$ for each block $B$. When $k>c$ there is no suitable list. [Gordon, Kuperberg and Patashnik on covering designs](https://arxiv.org/abs/math/9502238)

For a single clause of growth, $c=m-1$, the optimum is exactly **$k+1$** for $1\le k<m$. From any at most $k$ candidates select one omitted index per candidate and extend these choices to a $k$-set. This test defeats the entire list. Conversely choose $k+1$ distinct omitted indices and prepare the corresponding one-deletion subprefixes. Every $k$-set misses one of the chosen indices, so its test is handled by that subprefix. For $k=m$, the **single** common continuation $Q_{[m]}$ defeats all shorter satisfiable candidates simultaneously. If candidates were allowed to use an identically unsatisfiable prefix for the negative tests and a satisfiable one for the positive anchor, two constant choices could give both verdicts. The shared positive-anchor requirement is what prevents that shortcut.

The last bound measures candidates available for a semantic recoding at a clause cut. It does not force even one additional native instruction on the full file. In particular a solver may use the original target clause and the continuation jointly, store arbitrary data, or read either side first. These operations are all allowed by the unrestricted RAM goal.

## Exactly four common tests at the byte boundary

For the positive matching on consecutive names, the minimum size of a single common suite that rules out **every** smaller clause prefix is four, for all sufficiently large $m$. Here a candidate may choose its own number of clauses. The resource is minimally spelled body bytes, and public file headers reflect the actual counts. Once a smaller body exists it can also be padded to precisely $B-1$ bytes. The earlier seven-row witnesses impose constant size on each individual continuation. Here we allow longer continuations and minimize how many are needed.

For $j=1,2,3$, take a positive suffix that pins all triples so that exactly the $j$th literal of each is true. Use seven proper pin clauses per triple. Take the fourth, negative suffix to be $Q_{[m]}$ from above. A smaller $G$ omits some variable $v$ in position $j$. If it matches the three positive answers, take its model on positive test $j$ and flip only $v$. This retains $G$ and now falsifies the entire triple containing $v$. It extends to a model of the fourth suffix with $G$, whereas the target with that suffix is unsatisfiable. This proves sufficiency simultaneously. With a reserved helper namespace the suffixes have $O(m)$ clauses and $O(m\log m)$ bytes. Even when candidates may use any identifier that they can spell, a single physical suite exists. Choose distinct helper identifiers each having more than $B$ decimal digits. No candidate within the body budget can mention one. In this version the longest suffix has $O(mB)$ bytes. The common header may declare the same large variable bound, including on the three positive tests. Filler whitespace and repeated clauses can equalize the suffix lengths and clause counts across the four tests when desired.

For necessity let at most three arbitrary proper suffixes be given. If all answers are positive, a single proper clause is sufficient. On names $1,2,3$ choose a sign pattern whose unique falsifying tuple differs from a target witness for each positive test, then all its witnesses survive. Otherwise there are at most two positive tests. Fix one target satisfying assignment for each of them. Write $x,y$ for their restrictions to the target variables, duplicating a lone witness and using any target model if there are no positives. We construct a shorter proper $G$ implying $F$ and accepting both particular assignments. Every negative target test then remains negative and the two retained assignments can be joined with their original suffix witnesses. The construction uses only original names, so this direction allows the given suffixes to mention arbitrary names.

* If name 1 or 2 has the same value in $x$ and $y$, force that value with four proper rows by padding its unit literal with both signs on the other two names among $1,2,3$. Let $h$ be the now-false literal on the forced name. Keep the first target row. In every remaining triple select two distinct members $u_i,v_i$ such that $u_i\vee v_i$ holds on both $x,y$. This is possible by choosing a true member from each assignment and extending a singleton if they coincide. Use the single row $(u_i\vee v_i\vee h)$.
* Otherwise orient one literal $s$ on name 1 and another $t$ on name 2 so that both are true on $x$ and false on $y$. Force $s\leftrightarrow t$ with two implications, each padded to two proper clauses using name 3. Keep the first target row. In every other triple choose $u_i$ true on $x$ and $v_i$ true on $y$, possibly the same member. Use $(\neg s\vee\neg t\vee u_i)$ and $(s\vee t\vee v_i)$. With $s=t$, one of these two rows forces a true member of that target triple.

Both constructions accept $x,y$ and imply every target clause. They use at most two long-name occurrences per triple, plus $O(1)$ bytes per triple. The three names in each original consecutive triple have decimal widths differing by at most one. Hence the total body length is at most $2B/3+O(m)$, even when a name appears in both constructed rows. Since $B=\Theta(m\log m)$, this is less than $B-1$ for all sufficiently large $m$. Recomputing a minimal DIMACS header changes the clause-count field by $O(1)$ bytes, uniformly in the number of suffix rows, and uses the same declared variable bound. Thus the saving persists on complete files. If suffix clause counts are fixed across a suite, a frozen amount of body padding can synchronize the full candidate files to precisely the preceding byte length for that suite. The count of clauses of the shorter representative need not equal the target's count.

This sharp suite size concerns an actual SAT-verdict test against every shorter prefix. It makes no assumption on how that prefix is chosen. A RAM acting on the complete file is free to branch on which test it received, so the conclusion does not bound its time.

## Finite replay

From this directory run the Python block with Python 3.10 or later. It constructs the actual seven-clause suffixes, checks the one-byte pair on all twelve variables, and exhausts every signed proper CNF with at most two distinct clauses on nine variables. It compares the entailed-clause sets against the truth tables of all seven nonempty subset tests for a three-clause matching. Duplicate clauses do not change these truth tables. A separate loop checks the two-witness construction on every ordered pair of satisfying assignments of two disjoint triples.

```python
from itertools import combinations, product

def masks(count):
    full = (1 << (1 << count)) - 1
    variables = [sum(1 << x for x in range(1 << count) if x >> i & 1)
                 for i in range(count)]
    def clause(literals):
        hit = 0
        for literal in literals:
            value = variables[abs(literal)-1]
            hit |= value if literal > 0 else full ^ value
        return hit
    return full, clause

def body(clauses):
    return ''.join(' '.join(map(str, row)) + ' 0\n' for row in clauses)

full, clause = masks(12)
target = [(1,2,3), (4,5,6), (7,8,9), (10,11,12)]
source = target[:-1] + [(9,11,12)]
assert len(body(target)) == len(body(source)) + 1
def models(rows):
    answer = full
    for row in rows:
        answer &= clause(row)
    return answer
def pin(triple, wanted):
    return [tuple(-v if bit else v for v, bit in zip(triple, bits))
            for bits in product(range(2), repeat=3) if bits != wanted]
for wanted in [(0,0,0), (1,0,0)]:
    suffix = pin(target[-1], wanted)
    assert bool(models(target + suffix)) == bool(wanted[0])
    assert models(source + suffix)

full, clause = masks(9)
ts = [clause((i,i+1,i+2)) for i in (1,4,7)]
rows = [clause(tuple(v*s for v,s in zip(vs,signs)))
        for vs in combinations(range(1,10),3) for signs in product((-1,1), repeat=3)]
tests = []
for s in range(1,8):
    wrong = 0
    for i, t in enumerate(ts):
        if s >> i & 1:
            wrong |= full ^ t
    tests.append((s, wrong))
signatures = set()
counts = []
for size in range(3):
    n = 0
    for group in combinations(rows,size):
        truth = full
        for row in group:
            truth &= row
        assert truth
        entailed = sum(1 << i for i,t in enumerate(ts) if not truth & (full ^ t))
        assert entailed.bit_count() <= size
        assert all(bool(truth & wrong) == bool(s & ~entailed) for s,wrong in tests)
        signatures.add(entailed)
        n += 1
    counts.append(n)
assert counts == [1,672,225456]
for k in (1,2):
    wanted = [s for s,_ in tests if s.bit_count() == k]
    def covers(chosen):
        return all(any(not (s & ~e) for e in chosen) for s in wanted)
    assert not any(covers(c) for c in combinations(signatures,k))
    assert any(covers(c) for c in combinations(signatures,k+1))
assert 7 not in signatures
full, clause = masks(6)
first, last = (1,2,3), (4,5,6)
expected = models([first,last])
pool = [x for x in range(64) if expected >> x & 1]
def positive(x, v):
    return bool(x >> (v-1) & 1)
for x,y in product(pool, repeat=2):
    u = next(v for v in last if positive(x,v))
    v = next(v for v in last if positive(y,v))
    same = [j for j in (1,2) if positive(x,j) == positive(y,j)]
    if same:
        j = same[0]
        lit = j if positive(x,j) else -j
        a,b = sorted(set(first) - {j})
        units = [(lit, sa*a, sb*b) for sa,sb in product((-1,1),repeat=2)]
        if u == v:
            v = next(i for i in last if i != u)
        rows = [first, *units, (u,v,-lit)]
    else:
        a,b = [j if positive(x,j) else -j for j in (1,2)]
        tie = [(l,r,s*3) for l,r in [(-a,b),(a,-b)] for s in (-1,1)]
        rows = [first, *tie, (-a,-b,u), (a,b,v)]
    assert all(len(set(map(abs,row))) == 3 for row in rows)
    g = models(rows)
    assert g >> x & 1 and g >> y & 1 and not g & (full ^ expected)
assert len(pool)**2 == 2401
print(counts, "prefixes checked; minimum menu sizes 2, 3, impossible; 2401 witness pairs")
```
