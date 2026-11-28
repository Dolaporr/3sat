#!/usr/bin/env python3
"""Exact clock on the complete eight-bit cycle for direct loads and comparisons."""

from functools import cache
from itertools import product


def main():
    rows = range(256)
    full = (1 << 256) - 1
    cover = sum(1 << row for row in rows if all(
        row & (1 << i | 1 << ((i+1) % 8)) for i in range(8)))
    # Register indices 0..2 hold direct input words. The other indices are immediates.
    values = [tuple((row >> (3 * i)) & 7 for row in rows) for i in range(3)]
    values += [(k,) * 256 for k in range(8)]
    guard_tables = []
    for loaded in range(8):
        guards = set()
        available = [i for i in range(11) if i >= 3 or loaded & (1 << i)]
        for a, b in product(available, repeat=2):
            columns = list(zip(values[a], values[b]))
            for predicate in (lambda x, y: x == y, lambda x, y: x < y,
                              lambda x, y: (x ^ 4) < (y ^ 4)):
                mask = sum(1 << i for i, (x, y) in enumerate(columns) if predicate(x, y))
                if mask not in (0, full):
                    guards.add(min(mask, full ^ mask))
        guard_tables.append(sorted(guards))

    @cache
    def fits(domain, loaded, ticks):
        if not domain & cover or not domain & (full ^ cover):
            return True
        if ticks == 0:
            return False
        for guard in guard_tables[loaded]:
            left = domain & guard
            if left and left != domain:
                if fits(left, loaded, ticks - 1) and fits(domain ^ left, loaded, ticks - 1):
                    return True
        if ticks >= 2:
            for i in range(3):
                if not loaded & (1 << i) and fits(domain, loaded | (1 << i), ticks - 1):
                    return True
        return False

    assert not fits(full, 0, 8)
    assert fits(full, 0, 9)
    print("All 256 rows: adaptive direct loads and comparisons require exactly nine instructions.")


if __name__ == "__main__":
    main()
