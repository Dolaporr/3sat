"""Check two-stage parity recovery with row errors and repeated edges."""

from collections import Counter, defaultdict
from itertools import combinations, product


def measured_edges(rows, rhs):
    # An endpoint is the third name in physical row order within its ordered key.
    pending = {}
    edges = []
    for row, parity in zip(rows, rhs):
        a, b, x = row
        key = a, b
        if key not in pending:
            pending[key] = x, parity
            continue
        y, prev = pending.pop(key)
        if x != y:
            edges.append((y, x, prev ^ parity))
    return edges


def relative_votes(anchor, first, second, h, distinct=True):
    guess = {anchor: 0}
    for x, y, label in first:
        if x == anchor:
            guess.setdefault(y, label)
        if y == anchor:
            guess.setdefault(x, label)
    seen = set()
    tally = defaultdict(list)
    for v, u, label in second:
        for x, y in ((v, u), (u, v)):
            if x == anchor or y not in guess or (distinct and (x, y) in seen):
                continue
            seen.add((x, y))
            tally[x].append(guess[y] ^ label)
    fixes = {x: int(2 * sum(votes) > len(votes))
             for x, votes in tally.items() if len(votes) > 2 * h}
    fixes[anchor] = 0
    return fixes


def to_rows(edges, offset):
    # Disjoint key variables ensure that each designed edge is paired.
    rows = []
    for i, (x, y) in enumerate(edges):
        a = offset + 2 * i
        rows.extend([(a, a + 1, x), (a, a + 1, y)])
    return rows


def run():
    anchor, target = 0, 1
    first = to_rows([(anchor, y) for y in range(2, 8)] +
                    [(anchor, 6)] * 8, 10)
    second = to_rows([(target, 2)] * 7 +
                     [(target, y) for y in range(3, 8)], 60)
    rows = first + second
    assert Counter(x for row in rows for x in row).most_common(1)[0][0] == anchor
    trials = 0
    naive_failure = False
    for bits in product(range(2), repeat=5):
        def value(name):
            return bits[name] if name < len(bits) else (name % 2)
        correct = [value(a) ^ value(b) ^ value(x) for a, b, x in rows]
        for h in range(3):
            for errors in combinations(range(len(rows)), h):
                rhs = correct.copy()
                for i in errors:
                    rhs[i] ^= 1
                # Any such RHS can be realized by one-/two-true literal patterns.
                bank1 = measured_edges(first, rhs[:len(first)])
                bank2 = measured_edges(second, rhs[len(first):])
                fixed = relative_votes(anchor, bank1, bank2, h)
                assert target in fixed
                assert all(v == value(x) ^ value(anchor) for x, v in fixed.items())
                if h == 1:
                    naive = relative_votes(anchor, bank1, bank2, h, distinct=False)
                    naive_failure |= naive[target] != value(target) ^ value(anchor)
                trials += 1
    assert naive_failure
    print(f"{trials} orientation/error patterns passed; repeated-edge voting failed as expected")


if __name__ == "__main__":
    run()
