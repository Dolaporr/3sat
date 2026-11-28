"""Finite rectangle and fingerprint checks for hidden pins on a public permutation."""
from itertools import permutations, product
from math import factorial


def permute(bits, permutation):
    return sum(((bits >> source) & 1) << target
               for target, source in enumerate(permutation))


def formula_accepts(permutation, first, second):
    m = len(permutation)
    clauses = []
    for source, value in [*enumerate(first), *zip(permutation, second)]:
        for left, right in product(range(2), repeat=2):
            clauses.append(((source, value), (m, left), (m+1, right)))
    for word in range(1 << (m+2)):
        if all(any(word >> p & 1 == sign for p, sign in row) for row in clauses):
            return True
    return False


def check_files():
    m = 3
    tested = 0
    for p in permutations(range(m)):
        for x, y in product(range(1 << m), repeat=2):
            f, s = ([(raw >> i) & 1 for i in range(m)] for raw in (x, y))
            assert formula_accepts(p, f, s) == (permute(x, p) == y)
            tested += 1
    return tested


def check_rectangles():
    m = 4
    fixed_masks = [sum(1 << x for x in range(1 << m) if x == permute(x, p))
                   for p in permutations(range(m))]
    maxima = {}
    # Relabel any member of the rectangle's public side to the identity.
    # The hidden side is now a subset of the 16 pairs (x,x).
    for rows in range(1, 1 << (1 << m)):
        columns = sum(rows & ~fixed == 0 for fixed in fixed_masks)
        row_count = rows.bit_count()
        orbits_needed = (row_count-1).bit_length()
        cap = factorial(min(m, m-orbits_needed+1))
        assert columns <= cap
        maxima[row_count] = max(maxima.get(row_count, 0), columns)
    assert all(maxima[1 << d] == factorial(m-d+1) for d in range(1, m+1))
    return (1 << (1 << m))-1


def check_random_queries():
    m = 4
    tested = 0
    for p in permutations(range(m)):
        masks = [(r, permute(r, p)) for r in range(1 << m)]
        for x, y in product(range(1 << m), repeat=2):
            accepted = sum(((r & x).bit_count() + (s & y).bit_count()) % 2 == 0
                           for r, s in masks)
            assert accepted == (1 << (m if permute(x, p) == y else m-1))
            tested += 1
    return tested


if __name__ == '__main__':
    print(check_files(), 'three-position pin files;')
    print(check_rectangles(), 'four-position hidden row sets;')
    print(check_random_queries(), 'file and permutation pairs with exact mask counts.')
