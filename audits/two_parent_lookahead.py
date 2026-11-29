"""Enumerate productive 2-to-3 gadgets and test the lookahead on mixed histories."""
from collections import defaultdict
from itertools import combinations, product
from random import Random

from double_parent_pair_frontier import clause, excess, nodes, replace


def mask(row, variables):
    return sum(1 << u for u in range(1 << variables)
               if any(((u >> (abs(x) - 1)) & 1) == (x > 0) for x in row))


def project(table, k):
    result = 0
    for assignment in range(1 << k):
        result |= table >> (16 * assignment)
    return result & 65535


def catalogue():
    src_a = clause(1, 2, 3)
    goals = [clause(*b) for b in ((1,2,4),(-1,2,4),(-1,-2,4))]
    found = {b: set() for b in goals}
    for k in range(3):
        variables = 4 + k
        rows = [clause(*(v * s for v, s in zip(names, signs, strict=True)))
                for names in combinations(range(1, variables + 1), 3)
                for signs in product((1, -1), repeat=3)]
        tables = {r: mask(r, variables) for r in rows}
        for src_b in goals:
            target = mask(src_a, 4) & mask(src_b, 4)
            eligible = [r for r in rows if r not in (src_a, src_b)
                        and target & ~project(tables[r], k) == 0]
            pair_table = {(i, j): tables[r] & tables[s]
                          for i, r in enumerate(eligible) for j, s in enumerate(eligible[:i])}
            for i, j, l in combinations(range(len(eligible)), 3):
                u, v, w = pair_table[j,i], pair_table[l,i], pair_table[l,j]
                if (project(u & tables[eligible[l]], k) != target or
                        any(project(pair, k) == target for pair in (u, v, w))):
                    continue
                gadget = tuple(sorted((eligible[i], eligible[j], eligible[l])))
                if all(any(t in row for row in gadget) and any(-t in row for row in gadget)
                       for t in range(5, variables + 1)):
                    found[src_b].add(gadget)
    expected = {tuple(sorted((clause(1,2,z),clause(-z,tail_a,3),clause(-z,tail_b,4))))
                for z in (5,-5) for tail_a in (1,2,-4) for tail_b in (1,2,-3)
                if not (tail_a == -4 and tail_b == -3)}
    assert found[goals[0]] == expected and len(expected) == 16
    assert not found[goals[1]] and not found[goals[2]]
    return [len(found[b]) for b in goals]


def groups(rows):
    out = defaultdict(list)
    for j, r in enumerate(rows):
        for pair in combinations(r, 2):
            out[pair].append((j, next(x for x in r if x not in pair)))
    return {pair: entries for pair, entries in out.items() if len(entries) >= 2}


def watch(rows):
    active = set()
    tail_pairs = set()
    for entries in groups(rows).values():
        active.update(j for j, _ in entries)
        for (_, a), (_, b) in combinations(entries, 2):
            if abs(a) != abs(b):
                tail_pairs.add(frozenset((abs(a), abs(b))))
    watched = active | {j for j, r in enumerate(rows)
                        if any(pair <= nodes([r]) for pair in tail_pairs)}
    return active, watched


def check_histories():
    rng = Random(67231)
    kinds = defaultdict(int)
    for _ in range(70):
        rows = tuple(clause(*r) for r in product((1,-1),(2,-2),(3,-3)))
        # These seven rows include a direct anti-tail recruitment possibility.
        rows += tuple(clause(*r) for r in ((4,5,6),(4,5,7),(6,-7,8),(5,8,9),
                                           (5,8,10),(8,-9,11),(9,-10,12)))
        for z in range(13, 48):
            old_active, old_watch = watch(rows)
            old_w = nodes([rows[j] for j in old_watch])
            repeated = groups(rows)
            if not repeated or rng.randrange(5) == 0:
                j = rng.randrange(len(rows))
                a, p, b = rng.sample(rows[j], 3)
                gone = (rows[j],)
                new = (clause(a,p,z), clause(-z,p,b))
                kind = "single"
            else:
                pair = rng.choice(list(repeated))
                p, q = rng.sample(pair, 2)
                (i,a), (j,b) = rng.sample(repeated[pair], 2)
                gone = (rows[i], rows[j])
                types = ("anchored", "crossed", "anti") if abs(a) != abs(b) else ("anchored",)
                kind = rng.choice(types)
                if kind == "anchored":
                    new = (clause(p,q,z), clause(-z,p,a), clause(-z,p,b))
                elif kind == "crossed":
                    new = (clause(p,q,z), clause(-z,p,a), clause(-z,q,b))
                else:
                    new = (clause(p,q,z), clause(-z,a,-b), clause(-z,p,b))
            kinds[kind] += 1
            after = replace(rows, gone, new)
            a_after, watched_after = watch(after)
            post = nodes([after[j] for j in watched_after])
            assert excess(after) <= excess(rows)
            assert post <= old_w | {z}
            old_marked_rows = {rows[j] for j in old_watch}
            assert all(after[j] in old_marked_rows or z in map(abs, after[j])
                       for j in watched_after)
            e = excess(after)
            assert len(post) <= 4 * e + (2 * e + 3) * e * (e + 1)
            rows = after
    return dict(sorted(kinds.items()))


def recruitment():
    rows = (clause(1,2,3), clause(1,2,4), clause(3,-4,5))
    new = (clause(1,2,6), clause(-6,3,-4), clause(-6,1,4))
    after = replace(rows, rows[:2], new)
    a, w = watch(rows)
    assert 2 not in a and 2 in w
    assert after.index(rows[2]) in watch(after)[0]


if __name__ == "__main__":
    print(f"productive gadgets by common-sign profile: {catalogue()}")
    recruitment()
    print(f"lookahead checks by move: {check_histories()}")
