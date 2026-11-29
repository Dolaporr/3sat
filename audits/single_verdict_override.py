"""Check the exact cost of a one-bit override on small Boolean cores.

Compute parity-tree depth by minimax over all parity questions. Separately
enumerate all four-bit functions realizable with at most one AND and check
the two-AND upper-bound witnesses for the remaining two-bit cores.
"""

from functools import cache
from itertools import combinations_with_replacement, product


@cache
def affine_tables(n):
    return {
        sum((bias ^ ((mask & x).bit_count() & 1)) << x for x in range(1 << n))
        for mask in range(1 << n)
        for bias in (0, 1)
    }


@cache
def parity_splits(n):
    """Each parity hyperplane is indexed by its n-1 nonpivot coordinates."""
    splits = []
    for mask in range(1, 1 << n):
        pivot = mask & -mask
        low, high = [], []
        for y in range(1 << (n - 1)):
            x = (y % pivot) + 2 * (y - y % pivot)
            zero = x ^ (pivot if (x & mask).bit_count() & 1 else 0)
            low.append(zero)
            high.append(zero ^ pivot)
        splits.append((low, high))
    return splits


def restricted(table, points):
    return sum(((table >> x) & 1) << i for i, x in enumerate(points))


@cache
def parity_depth(n, table, affine_leaves):
    full = (1 << (1 << n)) - 1
    if table in (affine_tables(n) if affine_leaves else {0, full}):
        return 0
    best = n
    for low, high in parity_splits(n):
        left = parity_depth(n - 1, restricted(table, low), affine_leaves)
        if left + 1 < best:
            right = parity_depth(n - 1, restricted(table, high), affine_leaves)
            best = min(best, 1 + max(left, right))
    return best


def override(n, core):
    """Index points by their core bits followed by data and selector bits."""
    size = 1 << n
    return core | (core << size) | (((1 << size) - 1) << (3 * size))


def check_trees():
    cores = 0
    for n in (1, 2, 3):
        for core in range(1 << (1 << n)):
            for affine_leaves in (False, True):
                base = parity_depth(n, core, affine_leaves)
                expected = 1 + max(base, int(not affine_leaves))
                assert parity_depth(n + 2, override(n, core), affine_leaves) == expected
            cores += 1
    return cores


def check_ands():
    affine = affine_tables(4)
    one_and = {
        (left & right) ^ label
        for left, right in combinations_with_replacement(affine, 2)
        for label in affine
    }
    data = sum(1 << x for x in range(16) if x & 4)
    selector = sum(1 << x for x in range(16) if x & 8)
    for core in range(16):
        lifted = override(2, core)
        base_affine = core in affine_tables(2)
        assert lifted not in affine
        assert (lifted in one_and) == base_affine
        # Every two-variable polynomial is an affine label plus c*x0*x1.
        quadr = 0 if base_affine else 8
        assert (core ^ quadr) in affine_tables(2)
        core_wire = sum(core << (4 * block) for block in range(4))
        assert core_wire ^ (selector & (data ^ core_wire)) == lifted


def check_sat():
    for a, b, c, d in product((False, True), repeat=4):
        assert any((a or b or t) and (not t or c or d) for t in (False, True)) == any((a, b, c, d))
    for core, data, selector in product((False, True), repeat=3):
        accepts = False
        for z, y in product((False, True), repeat=2):
            clauses = (
                (not z or core),
                (not selector or not data or y),
                (not selector or data or not y),
                (selector or not z or y),
                (selector or z or not y),
                y,
            )
            accepts |= all(clauses)
        assert accepts == (data if selector else core)


if __name__ == "__main__":
    cores = check_trees()
    check_ands()
    check_sat()
    print(f"Checked both parity-tree models on {cores} cores, AND counts on 16 cores, and the CNF gadget.")
