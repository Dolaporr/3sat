"""Check the sign-edit source, free completions, and the row-parity charge."""

from itertools import combinations, product
from math import comb


def sources(length):
    guards = (length + 1, length + 2, length + 3)
    true_guards = [
        tuple(-v if bit else v for v, bit in zip(guards, assignment))
        for assignment in product((0, 1), repeat=3)
        if not all(assignment)
    ]
    cycle = [(-i, i % length + 1, -guards[0]) for i in range(1, length + 1)]
    return [true_guards + cycle + [(lit, -guards[0], -guards[1])] for lit in (1, -1)]


def truth_mask(assignment, rows):
    defective = 0
    for index, row in enumerate(rows):
        count = sum(((assignment >> (abs(lit) - 1)) & 1) ^ (lit < 0) for lit in row)
        if count == 0:
            return None
        if count == 2:
            defective |= 1 << index
    return defective


def check_source(length):
    left, right = sources(length)
    assert sum(x != y for row0, row1 in zip(left, right) for x, y in zip(row0, row1)) == 1
    assert all(len(set(map(abs, row))) == 3 for row in left + right)
    for rows, expected in ((left, (8 << length) - 1), (right, 7 << length)):
        assert [a for a in range(1 << (length + 3)) if truth_mask(a, rows) is not None] == [expected]

    # Every dense row has two opposite-signed chain literals. Both unique
    # source models therefore admit all four assignments on the added bits.
    chain = list(range(1, length + 1))
    free = [length + 4, length + 5]
    dense = []
    for i, row in enumerate(combinations(chain + free, 3)):
        if row[1] <= length:
            dense.append((row[0], -row[1], row[2] if i % 2 else -row[2]))
    extended = [rows + dense for rows in (left, right)]
    completions = []
    for rows in extended:
        models = [(a, errors) for a in range(1 << (length + 5))
                  if (errors := truth_mask(a, rows)) is not None]
        assert len(models) == 4
        completions.append(models)
    for a, e0 in completions[0]:
        for b, e1 in completions[1]:
            incidence = sum((sum(((a ^ b) >> (abs(lit) - 1)) & 1 for lit in row) % 2) << i
                            for i, row in enumerate(extended[0]))
            assert incidence == e0 ^ e1 ^ (1 << (len(left) - 1))
            assert incidence.bit_count() >= comb(length, 3)
    defect = sum(min(mask.bit_count() for _, mask in group) for group in completions)
    assert defect + 1 >= comb(length, 3)


def check_implication_routes():
    for length in range(2, 16):
        # Source and endpoint use names 1 and 2, interiors start at 3.
        inside = list(range(3, 3 + length))
        route = [(-1, 2, inside[0])]
        route.extend((-1, -a, b) for a, b in zip(inside, inside[1:]))
        route.append((-1, -inside[-1], 2))
        assert truth_mask((1 << (length + 2)) - 1, route) == 1


def check_switched_objective():
    # The first three variables belong to H, then selector z, three true
    # guards, and one independent splitting variable per gated clause.
    z = 4
    guards = (5, 6, 7)
    true_guards = [tuple(-x if b else x for x, b in zip(guards, bits))
                   for bits in product((0, 1), repeat=3) if not all(bits)]
    all_clauses = [tuple(-x if b else x for x, b in zip((1, 2, 3), bits))
                   for bits in product((0, 1), repeat=3)]
    for skip in range(9):
        original = [c for i, c in enumerate(all_clauses) if i != skip]
        rows = true_guards + [(z, guards[0], guards[1])] * 64
        for j, (a, b, c) in enumerate(original, 8):
            rows.extend([(-z, a, j), (-j, b, c)])
        default = 7 << 4
        variable_count = 7 + len(original)
        flip = ((1 << variable_count) - 1) ^ default
        relabeled = [tuple(-v if flip & (1 << (abs(v) - 1)) else v for v in row)
                     for row in rows]
        assert truth_mask(default, rows) == truth_mask((1 << variable_count) - 1, relabeled)
        assert truth_mask(default, rows) is not None
        # Minimize over every original assignment, selector and splitting bit,
        # using the independence of the split variables after fixing the rest.
        best = None
        for orig in range(8):
            for selector in (0, 1):
                assignment = orig | (selector << 3) | default
                prefix = truth_mask(assignment, rows[:71])
                assert prefix is not None
                cost = prefix.bit_count()
                for j in range(len(original)):
                    local = rows[71 + 2*j:73 + 2*j]
                    values = [truth_mask(assignment | (y << (j + 7)), local) for y in (0, 1)]
                    feasible = [mask.bit_count() for mask in values if mask is not None]
                    if not feasible:
                        break
                    cost += min(feasible)
                else:
                    best = cost if best is None else min(best, cost)
        assert best is not None and (best < 64) == (skip < 8)


def check_odd_cuts():
    for n in range(3, 11):
        rows = [sum(1 << i for i in row) for row in combinations(range(n), 3)]
        for cut in range(1 << n):
            b = cut.bit_count()
            observed = sum((row & cut).bit_count() % 2 for row in rows)
            expected = b * comb(n - b, 2) + comb(b, 3)
            assert observed == expected


if __name__ == "__main__":
    for size in range(2, 9):
        check_source(size)
    check_odd_cuts()
    check_implication_routes()
    check_switched_objective()
    print("Nine switched model-optimization examples and fourteen route checks passed.")
    print("Seven pairs of unique-model sources, all 112 completion pairs, and 2,040 odd cuts passed.")
