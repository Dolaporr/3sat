"""Finite checks for the dense proper-wiring link refutation."""

from collections import defaultdict
from itertools import product
from random import Random


def satisfies(clauses, values):
    return all(any(values[abs(lit)] == (lit > 0) for lit in row) for row in clauses)


def has_model(clauses):
    names = sorted({abs(lit) for row in clauses for lit in row})
    return any(
        satisfies(clauses, dict(zip(names, bits)))
        for bits in product((False, True), repeat=len(names))
    )


def unsat_link(binary):
    """Independent small-input implementation using implication reachability."""
    arcs = defaultdict(list)
    for a, b in binary:
        arcs[-a].append(b)
        arcs[-b].append(a)

    def reaches_opposite(start):
        stack = [start]
        seen = {start}
        while stack:
            for nxt in arcs.get(stack.pop(), ()):
                if nxt == -start:
                    return True
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return False

    return any(reaches_opposite(x) and reaches_opposite(-x) for x in arcs)


def failed_branches(rows):
    branches = defaultdict(list)
    for row in rows:
        assert len(row) == len({abs(lit) for lit in row}) == 3
        for i, hub in enumerate(row):
            branches[abs(hub), hub < 0].append(row[:i] + row[i + 1 :])
    return {key for key, binary in branches.items() if unsat_link(binary)}


def refutes(rows):
    failed = failed_branches(rows)
    return any((hub, not value) in failed for hub, value in failed)


def barbell(start):
    a, b, c, d, e, f, g = range(start, start + 7)
    return [(a, b), (-b, c), (-c, a), (-d, e), (-e, f), (-f, -d),
            (-a, g), (-g, d)]


def check_paired_cycles():
    left, right = barbell(2), barbell(9)
    for pair in (left, right):
        assert unsat_link(pair) and not has_model(pair)
        assert all(has_model(pair[:i] + pair[i + 1 :]) for i in range(len(pair)))
    rows = [(1, *edge) for edge in left] + [(-1, *edge) for edge in right]
    assert (1, False) in failed_branches(rows) and (1, True) in failed_branches(rows)
    assert not has_model(rows)
    for i in range(len(rows)):
        shorter = rows[:i] + rows[i + 1 :]
        assert has_model(shorter) and not refutes(shorter)
    rng = Random(20261129)
    for _ in range(250):
        flip = {i: rng.choice((-1, 1)) for i in range(1, 16)}
        gauged = [tuple(lit * flip[abs(lit)] for lit in row) for row in rows]
        assert refutes(gauged)
        expected = {(hub, value ^ (flip[hub] < 0)) for hub, value in failed_branches(rows)}
        assert failed_branches(gauged) == expected


def check_accumulated_masks():
    """Each mask denotes every row forbidding one assignment on a fixed scope."""
    scope = (1, 2, 3)
    for present in range(256):
        rows = []
        for pattern in range(8):
            if present & (1 << pattern):
                row = tuple(-x if pattern & (1 << i) else x for i, x in enumerate(scope))
                rows.extend([row, tuple(reversed(row)), row])
        assert refutes(rows) == (present == 255)
        assert has_model(rows) == (present != 255)


def check_small_general_inputs():
    rng = Random(93)
    for _ in range(1000):
        count = rng.randint(3, 7)
        rows = [
            tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, count + 1), 3))
            for _ in range(rng.randint(0, 50))
        ]
        if refutes(rows):
            assert not has_model(rows)


if __name__ == "__main__":
    check_paired_cycles()
    check_accumulated_masks()
    check_small_general_inputs()
    print("Paired cycles, all 256 accumulated masks, 250 gauges, and 1000 soundness samples passed.")
