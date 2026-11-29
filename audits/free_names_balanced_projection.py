"""Exhaust boundary-fixed matching autarkies and sign extensions on small incidence graphs."""
from itertools import combinations, product


def matching(rows, columns):
    partner = {}

    def visit(x, seen):
        for i, row in enumerate(rows):
            if x not in row or i in seen:
                continue
            seen.add(i)
            if i not in partner or visit(partner[i], seen):
                partner[i] = x
                return True
        return False

    for x in sorted(columns):
        visit(x, set())
    return partner


def free_rows(rows, columns):
    pairs = matching(rows, columns)
    reached = columns - set(pairs.values())
    pending = list(reached)
    visited_rows = set()
    while pending:
        x = pending.pop()
        for i, row in enumerate(rows):
            if x in row and i not in visited_rows:
                visited_rows.add(i)
                y = pairs[i]
                if y not in reached:
                    reached.add(y)
                    pending.append(y)
    return pairs, reached, visited_rows


def main():
    names = set(range(3))
    row_options = [frozenset(c) for r in range(1, 4) for c in combinations(names, r)]
    checks = assignments = 0
    for rows in product(row_options, repeat=2):
        rank = len(matching(rows, names))
        for flags in product((False, True), repeat=3):
            seed = {x for x in names if flags[x]}
            pairs, w, neighbors = free_rows(rows, names - seed)
            free = w - {pairs[i] for i in neighbors}
            assert neighbors == {i for i, r in enumerate(rows) if r & w}
            assert len(free) == len(w) - len(neighbors)
            assert len(free) >= len(names) - len(seed) - rank
            checks += 1
            slots = [(i, x) for i, row in enumerate(rows) for x in sorted(row)]
            for signs in product((False, True), repeat=len(slots)):
                truth = dict(zip(slots, signs))
                # Enumerate outside values AND arbitrary choices of every declared free bit.
                masters = sorted((names - w) | free)
                for values in product((False, True), repeat=len(masters)):
                    a = dict(zip(masters, values))
                    if any(not any(a[x] == truth[i, x] for x in row)
                           for i, row in enumerate(rows) if i not in neighbors):
                        continue
                    a.update((pairs[i], truth[i, pairs[i]]) for i in neighbors)
                    assert all(any(a[x] == truth[i, x] for x in row)
                               for i, row in enumerate(rows))
                    assignments += 1
    print(f"{checks} incidence and boundary choices, {assignments} signed extensions verified")


if __name__ == "__main__":
    main()
