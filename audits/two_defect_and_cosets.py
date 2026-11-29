"""Exhaust the visible XOR kernels in one and two AND coordinates."""

from collections import Counter
from fractions import Fraction
from itertools import product


LOCAL_GRAPH = (0, 1, 2, 7)


def graph(width):
    return {
        sum(value << (3 * i) for i, value in enumerate(values))
        for values in product(LOCAL_GRAPH, repeat=width)
    }


def subspaces(bits):
    """Add one vector to each existing span and deduplicate equal spans."""
    layer = {frozenset({0})}
    while layer:
        yield from layer
        next_layer = set()
        for space in layer:
            used = set(space)
            for vector in range(1, 1 << bits):
                if vector in used:
                    continue
                coset = {vector ^ point for point in space}
                used.update(coset)
                next_layer.add(space | coset)
        layer = next_layer


def occupancy(legal, space):
    counts = Counter(min(x ^ y for y in space) for x in legal)
    return list(counts.values())


def local_support(space, width):
    return sum(any(x >> (3 * i) & 7 for x in space) for i in range(width))


def check(width):
    legal = graph(width)
    totals = Counter()
    for space in subspaces(3 * width):
        dimension = len(space).bit_length() - 1
        sizes = occupancy(legal, space)
        totals[dimension] += 1
        if max(sizes) == len(space):
            required = len(legal) * Fraction(3, 4) ** dimension
            assert len(sizes) >= required
        expected = Fraction(sum(size * size for size in sizes), len(legal))
        if dimension <= 2:
            assert expected < 4
        elif dimension == 3:
            assert expected <= 4
            assert (expected == 4) == (local_support(space, width) == 1)
    return totals


if __name__ == "__main__":
    for width, number in ((1, 16), (2, 2825)):
        totals = check(width)
        assert sum(totals.values()) == number
        print(f"{width} AND coordinates: {number} subspaces, by dimension {dict(totals)}")
