"""Check critical overlaps, a negative fork, and arbitrary-anchor path decompositions."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def clause(*lits):
    assert len({abs(x) for x in lits}) == 3
    return tuple(sorted(lits))


def nodes(rows):
    return {abs(x) for row in rows for x in row}


def pairs(rows):
    return Counter(pair for row in rows for pair in combinations(row, 2))


def active(rows):
    occ = pairs(rows)
    return [row for row in rows if any(occ[p] >= 2 for p in combinations(row, 2))]


def excess(rows):
    return sum(n - 1 for n in pairs(rows).values())


def gadget(p, q, a, b, z):
    return (clause(p, q, z), clause(p, -z, a), clause(p, -z, b))


def parents(p, q, a, b):
    return (clause(p, q, a), clause(p, q, b))


def replace(rows, old, new):
    chosen = list(rows)
    for row in old:
        chosen.remove(row)
    return tuple(sorted(chosen + list(new)))


def reductions(rows):
    for var in sorted(nodes(rows)):
        incident = [r for r in rows if any(abs(x) == var for x in r)]
        if len(incident) != 3:
            continue
        for z in (var, -var):
            centers = [r for r in incident if z in r]
            if len(centers) != 1:
                continue
            c, = centers
            sides = [r for r in incident if -z in r]
            for p in set(c).intersection(*sides):
                q, = set(c) - {p, z}
                a, b = [next(x for x in r if x not in (p, -z)) for r in sides]
                if abs(q) in (abs(a), abs(b)):
                    continue
                yield var, replace(rows, incident, parents(p, q, a, b))


def critical_pairs():
    alphabet = tuple(x for j in range(1, 8) for x in (j, -j))
    counts = Counter()
    for b in (5, -4):
        left = gadget(2, 3, 4, b, 1)
        for var in nodes(left) - {1}:
            for z in (var, -var):
                for p in alphabet:
                    if abs(p) == var:
                        continue
                    for q in alphabet:
                        if abs(q) in (var, abs(p)):
                            continue
                        free = [x for x in alphabet if abs(x) not in (var, abs(p), abs(q))]
                        for a, d in combinations(free, 2):
                            right = gadget(p, q, a, d, z)
                            shared = set(left) & set(right)
                            if not shared:
                                continue
                            union = set(left + right)
                            if {r for r in union if 1 in r or -1 in r} != set(left):
                                continue
                            if {r for r in union if var in r or -var in r} != set(right):
                                continue
                            assert len(shared) == 1 and p == 2
                            common, = shared
                            lrole = "C" if common == left[0] else "S"
                            rrole = "C" if common == right[0] else "S"
                            key = lrole + rrole
                            steps = dict(reductions(tuple(union)))
                            lnext, rnext = steps[1], steps[var]
                            if key == "CC":
                                # Map the surviving signed y port of the common row to -x.
                                mapped = tuple(sorted(clause(*[(-1 if x == z else 1) if abs(x) == var else x
                                                              for x in row]) for row in lnext))
                                assert mapped == rnext
                            if key == "SS":
                                if abs(q) != 3:
                                    assert dict(reductions(lnext))[var] == dict(reductions(rnext))[1]
                                    key += "-commuting"
                                else:
                                    assert var not in dict(reductions(lnext))
                                    assert 1 not in dict(reductions(rnext))
                                    key += "-improper"
                            counts[key] += 1
    return counts


def check_negative_fork():
    # IDs p=1, x=2, y=3, a=4, b=5, c=6, e=7.
    rows = tuple(clause(*r) for r in ((1,2,3),(1,-2,4),(1,-2,5),(1,-3,6),(1,3,7)))
    context = (clause(-4,-5,-7),) + tuple(
        clause(lit, s * u, t * v)
        for lit, u, v in ((-1,8,9),(-6,10,11))
        for s, t in product((1,-1), repeat=2)
    )
    formula = rows + context
    red = dict(reductions(formula))
    short = dict(reductions(red[3]))[2]
    long = red[2]
    assert (len(short), len(long)) == (12, 13)
    assert not list(reductions(short)) and not list(reductions(long))
    for f in (formula, short, long):
        private = set()
        for assignment in range(1 << max(nodes(f))):
            failed = [j for j, r in enumerate(f) if not any(
                ((assignment >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in r)]
            assert failed
            if len(failed) == 1:
                private.add(failed[0])
        assert len(private) == len(f)


def check_history(rng, seed, depth):
    rows = tuple(seed)
    names = max(nodes(rows))
    bags = [nodes(rows)]
    e0 = excess(rows)
    for _ in range(depth):
        choices = defaultdict(list)
        for row in rows:
            for pair in combinations(row, 2):
                choices[pair].append(row)
        candidates = [pair for pair, group in choices.items() if len(group) >= 2]
        if not candidates:
            break
        pair = rng.choice(candidates)
        p, q = pair if rng.randrange(2) else pair[::-1]
        r, s = rng.sample(choices[pair], 2)
        a, = set(r) - set(pair)
        b, = set(s) - set(pair)
        front = nodes(active(rows))
        bags.append(front | {names + 1})
        before = pairs(rows)
        e = excess(rows)
        rows = replace(rows, (r, s), gadget(p, q, a, b, names + 1))
        names += 1
        after = pairs(rows)
        assert all(after[pair] <= n for pair, n in before.items())
        assert excess(rows) <= e
        assert nodes(active(rows)) <= bags[-1]
        assert len(front) <= 4 * e0
    for r in rows:
        assert any(nodes([r]) <= bag for bag in bags)
    for v in nodes(rows):
        hits = [i for i, bag in enumerate(bags) if v in bag]
        assert hits and len(hits) == hits[-1] - hits[0] + 1
    return len(bags) - 1


if __name__ == "__main__":
    print("critical pairs:", dict(sorted(critical_pairs().items())))
    check_negative_fork()
    print("negative fork and both irreducible negative kernels have private models")
    rng = Random(62463)
    seed = [clause(*c) for c in product((1,-1),(2,-2),(3,-3))]
    moves = sum(check_history(rng, seed + (seed[:2] if repeat else []), 25)
                for repeat in (False, True) for _ in range(50))
    print(f"{moves} moving-anchor expansions checked, including duplicate parents")
