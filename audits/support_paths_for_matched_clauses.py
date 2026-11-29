"""Brute-force comparison for the path/dominator algorithm on almost-matched CNFs.

The reference computes dominators by intersecting predecessor sets. The
manuscript uses published linear-time dominator construction for its clock.
"""
from itertools import combinations, product
import random


def flip_formula(rows, variables, rng):
    # A maximum matching with independently shuffled traversal order.
    indices = list(range(len(rows)))
    rng.shuffle(indices)
    owner = {}
    def augment(row, seen):
        for lit in rows[row]:
            name = abs(lit)
            if name in seen:
                continue
            seen.add(name)
            if name not in owner or augment(owner[name], seen):
                owner[name] = row
                return True
        return False
    for row in indices:
        augment(row, set())
    base = {i: rng.choice([False, True]) for i in range(1, variables+1)}
    for name, idx in owner.items():
        base[name] = next(lit > 0 for lit in rows[idx] if abs(lit) == name)
    def flip(lit):
        return -abs(lit) if base[abs(lit)] == (lit > 0) else abs(lit)
    extra = [tuple(map(flip, rows[idx])) for idx in range(len(rows)) if idx not in owner.values()]
    support = {name: tuple(flip(lit) for lit in rows[idx] if abs(lit) != name)
               for name, idx in owner.items()}
    return support, extra


def maximal_supported(all_vars, support, blocked):
    active = all_vars - blocked
    while True:
        next_set = {i for i in active if i not in support or
                    any((t > 0 and t in active) or (t < 0 and -t in blocked)
                        for t in support[i])}
        if next_set == active:
            return active
        active = next_set


def dominators(vertices, arcs, start):
    edges = {i: set() for i in vertices}
    preds = {i: set() for i in vertices}
    for a, b in arcs:
        if a in vertices and b in vertices:
            edges[a].add(b)
            preds[b].add(a)
    if start not in vertices:
        return {}
    todo, seen = [start], {start}
    while todo:
        for b in edges[todo.pop()] - seen:
            seen.add(b)
            todo.append(b)
    dom = {v: {start} if v == start else seen.copy() for v in seen}
    while True:
        update = {v: ({v} | set.intersection(*(dom[u] for u in preds[v] & seen)))
                  if v != start else {start} for v in seen}
        if update == dom:
            return dom
        dom = update


def search(support, extra, variables):
    all_vars = set(range(1, variables+1))
    k = len(extra)
    if not k:
        return 'matched'
    forward = [(i, t) for i in support for t in support[i] if t > 0]
    negative = [(i, -t) for i in support for t in support[i] if t < 0]
    for selected in product(*extra):
        required = [t for t in selected if t > 0]
        protected = {-t for t in selected if t < 0}
        if protected.intersection(required):
            continue
        for size in range(min(len(required), k-1)+1):
            for more in combinations(sorted(all_vars-protected), size):
                active = maximal_supported(all_vars, support, protected.union(more))
                if all(s in active for s in required):
                    return 'fixed'
        if len(required) != k:
            continue
        for earlier in product(all_vars, repeat=k-1):
            blocked = set(earlier)
            available = all_vars - blocked
            if not set(required) <= available:
                continue
            candidates = available.copy()
            for root, endpoint in zip(required[:-1], earlier, strict=True):
                sink = variables+1
                arcs = forward + [(j, sink) for j, b in negative if b == endpoint]
                dom = dominators(available | {sink}, arcs, root)
                if sink not in dom:
                    candidates.clear()
                    break
                candidates -= dom[sink]
            if candidates:
                dom = dominators(available, forward, required[-1])
                if any(b in candidates and j in dom and b not in dom[j] for j, b in negative):
                    return 'wildcard'
    return 'no'


def brute(rows, n):
    return any(all(any(bool(a & (1 << (abs(lit)-1))) == (lit > 0)
                       for lit in row) for row in rows) for a in range(1 << n))


def tree_clauses(identify):
    rows = []
    for path in product((0, 1), repeat=3):
        node = 1
        row = []
        for branch in path:
            name = identify.get(node, node)
            row.append(-name if branch else name)
            node = 2*node + branch
        rows.append(tuple(row))
    return rows


def main():
    rng = random.Random(291106)
    verified = {}
    def check(rows, n):
        support, extra = flip_formula(rows, n, rng)
        found = search(support, extra, n)
        assert (found != 'no') == brute(rows, n), (rows, support, extra, found)
        key = (len(extra), found)
        verified[key] = verified.get(key, 0) + 1
    for n in (2, 3, 4):
        clauses = [tuple(s*x for s,x in zip(signs, xs))
                   for k in (1, 2, 3) for xs in combinations(range(1,n+1), k)
                   for signs in product((1,-1), repeat=k)]
        for _ in range(1200):
            check(rng.choices(clauses, k=rng.randrange(1, n+3)), n)
    for identify, n in [({}, 7), ({7:4}, 6)]:
        rows = tree_clauses(identify)
        assert not brute(rows, n)
        for mask in range(256):
            changed = [tuple(-lit if j == 2 and mask & (1 << i) else lit
                             for j,lit in enumerate(row)) for i,row in enumerate(rows)]
            check(changed, n)
    assert search({1: (-3,), 2: (-4,)}, [(1,), (2,)], 4) == 'wildcard'
    assert search({1: (-2,), 2: (-1,)}, [(1,), (2,)], 2) == 'no'
    print('CNFs checked:', sum(verified.values()), 'outcomes by unmatched rows:', sorted(verified.items()))
    print('Both positive roots require different protected endpoints in the explicit wildcard control.')


if __name__ == '__main__':
    main()
