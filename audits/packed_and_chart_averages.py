"""Enumerate affine charts on packed AND and check the trace example at two bits."""

from fractions import Fraction
from itertools import combinations


def subspaces(n):
    """Unique reduced bases, with the leading positions ordered low to high."""
    for rank in range(n + 1):
        for pivots in combinations(range(n), rank):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, n) if j not in pivots]
            for config in range(1 << len(free)):
                basis = [1 << p for p in pivots]
                for pos, (i, j) in enumerate(free):
                    if (config >> pos) & 1:
                        basis[i] |= 1 << j
                points = [0]
                for v in basis:
                    points += [x ^ v for x in points]
                yield points


def exact_gap(h):
    r = min(h, 3)
    return Fraction(r, 2*h) * Fraction(3, 4)**(r-1)


def all_flats(h):
    n = 3*h
    yes, no = 0, 0
    for x in range(1 << h):
        for y in range(1 << h):
            correct = x | (y << h) | ((x & y) << (2*h))
            yes |= 1 << correct
            for i in range(h):
                no |= 1 << (correct ^ (1 << (2*h+i)))
    gap, largest_sound, flats = 0, 0, 0
    for subspace in subspaces(n):
        seen = set()
        for origin in range(1 << n):
            if origin in seen:
                continue
            coset = [origin ^ v for v in subspace]
            seen.update(coset)
            mask = sum(1 << v for v in coset)
            good = (mask & yes).bit_count()
            bad = (mask & no).bit_count()
            if good == len(coset):
                largest_sound = max(good, largest_sound)
            gap = max(gap, abs(h*good-bad))
            flats += 1
    value = Fraction(gap, h*4**h)
    assert value == exact_gap(h)
    assert largest_sound == 2**h
    return flats, value, largest_sound


def projected_spectral_bound(h):
    best = Fraction()
    for code in subspaces(h):
        # Common denominator for the factors 2^(-weight).
        total = sum(v.bit_count() * (1 << (h-v.bit_count())) for v in code)
        best = max(best, Fraction(2*total, h*(1 << h)*len(code)))
    assert best == exact_gap(h)
    return best


def trace_check():
    def mul(a, b):
        product = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return product ^ (7 if product & 4 else 0)

    inputs = range(64)
    def trace_bit(x):
        v = mul(mul(x & 3, (x >> 2) & 3), x >> 4)
        return v ^ mul(v, v)

    assert all(trace_bit(x) in (0, 1) for x in inputs)
    current = sum(trace_bit(x) << x for x in inputs)
    terms = [sum(1 << x for x in inputs if (x >> i) & 1) for i in range(6)]
    terms.extend(a & b for a, b in combinations(terms.copy(), 2))
    # A constant changes only the sign of a correlation.
    best = abs(64-2*current.bit_count())
    for i in range(1, 1 << len(terms)):
        pos = (i & -i).bit_length()-1
        current ^= terms[pos]
        best = max(best, abs(64-2*current.bit_count()))
    assert Fraction(best, 64) == Fraction(7, 16)
    return 2**(len(terms)+1), Fraction(best, 64)


if __name__ == '__main__':
    for lanes in (1, 2):
        print('lanes, nonempty affine flats, gap, max sound size:', lanes, *all_flats(lanes))
    print('projected spectral maxima for h=3..6:', [str(projected_spectral_bound(h)) for h in range(3, 7)])
    print('quadratic phases accounted for at q=4, max correlation:', *trace_check())
