"""Check the fixed global edits and per-row sign edits using ordinary signed clauses."""
from collections import Counter
from itertools import combinations, product
from random import Random

from pivotal_sign_distance import as_rows, seed


def clause_sat(rows, assignment=()):
    """An independent DPLL decision on literal tuples. No promise information is used."""
    rows = tuple(frozenset(r) for r in rows) + tuple(frozenset([x]) for x in assignment)
    while rows:
        if any(not row for row in rows):
            return False
        unit = next((next(iter(row)) for row in rows if len(row) == 1), None)
        if unit is None:
            lit = next(iter(min(rows, key=len)))
            return clause_sat(rows, [lit]) or clause_sat(rows, [-lit])
        rows = tuple(row - {-unit} for row in rows if unit not in row)
    return True


def direct_models(rows, number):
    return [bits for bits in range(1 << number)
            if all(any(bool(bits & (1 << (abs(lit) - 1))) == (lit > 0) for lit in row)
                   for row in rows)]


def seed_parts(d):
    n, rules = seed(d)
    target_pair, spare_pair = (1, 4), (1, 5)
    pins = [pair for pair in combinations(range(1, n + 1), 2)
            if pair not in [target_pair, spare_pair]][:d]
    assert len(pins) == d
    rows = as_rows(rules)
    target, spare = ([k for k, row in enumerate(rows) if row[:2] == pair]
                     for pair in [target_pair, spare_pair])
    assert len(target) == len(spare) == d
    return n, rows, target, spare, pins


def switch(rows, mask):
    changed = list(rows)
    for i in mask:
        a, b, c = changed[i]
        changed[i] = (a, b, -c)
    return changed


def validate(center, actual, spare, full=False):
    assert len(center) == len(actual)
    for rows in [center, actual]:
        assert all(len({abs(x) for x in row}) == 3 for row in rows)
        assert len(set(map(frozenset, rows))) == len(rows)
    for old, new in zip(center, actual):
        assert tuple(map(abs, old)) == tuple(map(abs, new))
        assert sum(x != y for x, y in zip(old, new)) <= 1
    assert clause_sat(center)
    assert clause_sat(switch(center, spare))
    if full:
        for i, row in enumerate(center):
            for j in range(3):
                modified = list(center)
                modified[i] = tuple(-x if k == j else x for k, x in enumerate(row))
                assert clause_sat(modified) == (i < 2 or row[j] > 0)


def circuit_formula(d, inputs, gates):
    seed_n, rows, target, spare, pins = seed_parts(d)
    data = list(range(seed_n + 1, seed_n + len(inputs) + len(gates) + 1))
    rows.extend((a, b, -x) for x in data for a, b in pins)
    rows.extend((1, 4, -x) for x, value in zip(data, inputs) if value)
    values = list(inputs)
    for i, (op, j, k) in enumerate(gates):
        g, u, v = data[i + len(inputs)], data[j], data[k]
        if u == v:
            rows.append((1, u, -g))
        elif op == 'and':
            rows.append((u, v, -g))
        else:
            rows.extend([(1, u, -g), (1, v, -g)])
        values.append(values[j] and values[k] if op == 'and' else values[j] or values[k])
    rows.append((1, data[-1], -2))
    return rows, switch(rows, target), spare, not values[-1]


def occurrence_formula(d, source):
    seed_n, rows, target, spare, pins = seed_parts(d)
    groups = {}
    for row in source:
        ordered = tuple(sorted(row, key=abs))
        support = tuple(map(abs, ordered))
        assert len(set(support)) == 3
        groups.setdefault(support, []).append(tuple(x > 0 for x in ordered))
    source_names = sorted({x for support in groups for x in support})
    names = {old: seed_n + i + 1 for i, old in enumerate(source_names)}
    next_name = seed_n + len(names) + 1
    reference, variant = [], []
    for support, patterns in sorted(groups.items()):
        selected = sorted(set(patterns))
        selected += [selected[0]] * (min(8, len(patterns)) - len(selected))
        for signs in selected:
            local = []
            for old, positive in zip(support, signs):
                x, y = names[old], next_name
                next_name += 1
                local.append(y)
                reference.extend([(-y, x, 1), (y, -x, 1)])
                chosen = x if positive else -x
                variant.extend([(-y, chosen, 1), (y, -chosen, 1)])
            u, v, w = local
            reference.append((u, v, -w))
            variant.append((u, v, w))
    rows.extend((a, b, -x) for x in range(seed_n + 1, next_name) for a, b in pins)
    return rows + reference, switch(rows, target) + variant, spare


def test_releases():
    count = 0
    for d in range(2, 11):
        n, rows, target, spare, _ = seed_parts(d)
        for mask, zeros in [(target, 1 | 8), (spare, 1 | 16)]:
            assert direct_models(switch(rows, mask), n) == [((1 << n) - 1) ^ zeros]
            count += 1
    return count


def test_circuits():
    counts = Counter()
    for inputs in product([False, True], repeat=2):
        for first in product(['and', 'or'], range(2), range(2)):
            for second in product(['and', 'or'], range(3), range(3)):
                d = 2 + sum(counts.values()) % 3
                center, actual, spare, answer = circuit_formula(d, inputs, [first, second])
                validate(center, actual, spare, full=(sum(counts.values()) % 101 == 0))
                assert clause_sat(actual) == answer
                assert sum(c != a for c, a in zip(center, actual)) == d
                counts[answer] += 1
    return counts


def test_occurrences():
    counts = Counter()
    signed = list(product([1, -1], [2, -2], [3, -3]))
    common = None
    for mask in range(256):
        source = [row for i, row in enumerate(signed) if mask & (1 << i)]
        if source:
            source += [source[-1]] * (13 - len(source))
        center, actual, spare = occurrence_formula(2, source)
        if source:
            if common is None:
                common = center
            assert common == center
        validate(center, actual, spare, full=(mask in [0, 1, 255]))
        expected = bool(direct_models(source, 3))
        assert clause_sat(actual) == expected
        counts[expected] += 1
    rng = Random(20261129)
    for trial in range(36):
        source = [tuple(i * rng.choice([1, -1]) for i in rng.sample(range(1, 6), 3))
                  for _ in range(14)]
        if trial % 3 == 0:
            source += signed
        d = 2 + trial % 4
        center, actual, spare = occurrence_formula(d, source)
        validate(center, actual, spare)
        expected = bool(direct_models(source, 5))
        assert clause_sat(actual) == expected
        counts[expected] += 1
    return counts


if __name__ == '__main__':
    print("Unique selected and spare releases:", test_releases())
    print("Two-gate circuit instances, by SAT verdict:", sorted(test_circuits().items()))
    print("Occurrence instances, by SAT verdict:", sorted(test_occurrences().items()))
