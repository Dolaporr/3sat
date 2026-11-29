"""Check the signed-pair inventory and its failure across the crossed joint move."""
from itertools import combinations, product
from random import Random

from double_parent_pair_frontier import clause, excess, nodes, pairs, replace
from two_parent_lookahead import groups


def inventory(rows):
    counts = pairs(rows)
    for entries in groups(rows).values():
        for (_, a), (_, b) in combinations(entries, 2):
            counts[tuple(sorted((a,-b)))] += 1
            counts[tuple(sorted((-a,b)))] += 1
    return counts


def potential(counts):
    return sum(n - 1 for n in counts.values())


def complete(positive):
    """Minimal UNSAT context asserting that at least one positive row is false."""
    next_name = max(nodes(positive)) + 1
    selectors = list(range(next_name, next_name + len(positive)))
    next_name += len(positive)
    result = list(positive)
    for select, row in zip(selectors, positive, strict=True):
        for literal in row:
            result.extend((clause(-select,-literal,next_name),
                           clause(-select,-literal,-next_name)))
            next_name += 1
    tail = selectors[:]
    while len(tail) > 3:
        result.append(clause(tail[0],tail[1],next_name))
        tail = [-next_name] + tail[2:]
        next_name += 1
    result.append(clause(*tail))
    return tuple(result)


def is_sat(formula):
    while formula:
        if any(not row for row in formula):
            return False
        unit = next((r[0] for r in formula if len(r) == 1), None)
        if unit is None:
            break
        formula = [tuple(t for t in r if t != -unit) for r in formula if unit not in r]
    if not formula:
        return True
    pivot = min(formula, key=len)[0]
    return any(is_sat(list(formula) + [(s,)]) for s in (pivot, -pivot))


def minimal(formula):
    assert not is_sat(formula)
    assert all(is_sat(formula[:i] + formula[i+1:]) for i in range(len(formula)))


def crossed_gap():
    for k in range(1, 9):
        a, b = clause(1,2,3), clause(1,2,4)
        positive = (a,b) + tuple(row for e in range(5,k+5)
                                 for row in (clause(1,3,e),clause(2,4,e)))
        formula = complete(positive)
        z = 1 + max(nodes(formula))
        fresh = (clause(1,2,z),clause(-z,1,3),clause(-z,2,4))
        after = replace(formula, (a,b), fresh)
        assert potential(inventory(after)) - potential(inventory(formula)) == 2*k-1
        initial = formula
        if k <= 2:
            minimal(formula)
            minimal(after)
        # The two anchored groups still contain their common tail -z.
        for i, e in enumerate(range(5, k + 5)):
            for offset, anchor in enumerate(((1,3),(2,4))):
                u = z + 2*i + 1 + offset
                held = clause(*anchor,-z)
                assert held in after
                after = replace(after, (clause(*anchor,e),),
                                (clause(*anchor,u),clause(-u,e,z)))
        assert excess(after) - excess(initial) == k - 1
        if k <= 2:
            minimal(after)
        # The selector OR-chain was emitted in source order.
        first_selector = k + 5
        first_dummy = first_selector + len(positive)
        first_chain = first_dummy + 3*len(positive)
        chain_rows = [r for r in formula if min(abs(x) for x in r) >= first_selector
                      and any(abs(x) >= first_chain for x in r)]
        path = []
        for i in range(k+1):
            selectors = {first_selector+2*i, first_selector+2*i+1}
            bag = {1,2,3,4,z} | selectors
            if i:
                bag.update((4+i, z+2*i-1,z+2*i))
            for r in chain_rows:
                if selectors & nodes((r,)):
                    bag.update(nodes((r,)))
            for d in range(first_dummy + 6*i,first_dummy+6*i+6):
                path.append(bag | {d})
        assert max(map(len,path)) <= 14
        for r in after:
            assert any(nodes((r,)) <= bag for bag in path)
        for name in nodes(after):
            times = [i for i, bag in enumerate(path) if name in bag]
            assert len(times) == times[-1]-times[0]+1


def mixed_histories():
    positive = (clause(1,2,3),clause(1,2,4),clause(2,3,5),clause(2,3,6))
    seed = complete(positive)
    rng = Random(82711)
    moves = [0, 0, 0]
    for _ in range(24):
        rows = seed
        for z in range(max(nodes(seed))+1, max(nodes(seed))+25):
            weighted = [(pair,g) for pair,g in groups(rows).items()
                        if len(set(abs(tail) for _, tail in g)) >= 2]
            if not weighted or rng.random() < .3:
                old = rng.choice(rows)
                a, p, b = rng.sample(old, 3)
                after = replace(rows, (old,), (clause(a,p,z),clause(-z,p,b)))
                moves[0] += 1
            else:
                pair, entries = rng.choice(weighted)
                choices = [(a,b) for (i,a) in entries for (j,b) in entries if abs(a) != abs(b)]
                a, b = rng.choice(choices)
                p, q = pair
                if rng.randrange(2):
                    after = replace(rows, (clause(p,q,b),), (clause(p,q,z),clause(-z,b,-a)))
                    moves[1] += 1
                else:
                    after = replace(rows, (clause(p,q,a),clause(p,q,b)),
                                    (clause(p,q,z),clause(-z,p,a),clause(-z,p,b)))
                    moves[2] += 1
            before, now = inventory(rows), inventory(after)
            assert all(n <= before[pair] for pair, n in now.items() if z not in map(abs, pair))
            assert potential(now) <= potential(before)
            rows = after
    return moves


if __name__ == "__main__":
    crossed_gap()
    print("crossed J increases 2k−1 for k=1..8; final E gains k−1, pathwidth ≤13; six full formulas checked for minimal UNSAT")
    print("verified fresh inventories across single, retained and anchored steps:", mixed_histories())
