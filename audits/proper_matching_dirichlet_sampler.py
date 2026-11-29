"""Exact finite checks of the conditional Dirichlet row sampler."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, prod


def rising(start, length):
    return prod(start + j for j in range(length))


@cache
def completion(counts, rows):
    """Compute the integer recurrence for E[(1-3P2+2P3)^rows | counts]."""
    colors = len(counts)
    total = 1 + sum(counts)
    indices = [(i, j) for i in range(rows + 1) for j in range(rows + 1 - i)]
    numerators = {ij: int(ij == (0, 0)) for ij in indices}
    for h in counts:
        scaled = [prod(colors * (h + j) + 1 for j in range(z)) for z in range(3 * rows + 1)]
        numerators = {
            (i, j): sum(
                comb(i, x) * comb(j, y) * scaled[2 * x + 3 * y] * numerators[i - x, j - y]
                for x in range(i + 1) for y in range(j + 1)
            )
            for i, j in indices
        }
    return sum(
        comb(rows, i) * comb(rows - i, j) * (-3) ** i * 2 ** j
        * Fraction(numerators[i, j], colors ** (2 * i + 3 * j) * rising(total, 2 * i + 3 * j))
        for i, j in indices
    )


@cache
def proper_rows(colors):
    return tuple(permutations(range(colors), 3))


def data_likelihood(counts, data):
    colors = len(counts)
    multiplicities = Counter(i for row in data for i in row)
    return prod(
        rising(h + Fraction(1, colors), multiplicities[i]) for i, h in enumerate(counts)
    ) / rising(1 + sum(counts), 3 * len(data))


def update(counts, row):
    return tuple(n + (i in row) for i, n in enumerate(counts))


def sequential_probability(counts, data):
    probability = Fraction(1)
    for index, row in enumerate(data):
        left = len(data) - index
        posterior = update(counts, row)
        probability *= data_likelihood(counts, (row,)) * completion(posterior, left - 1)
        probability /= completion(counts, left)
        counts = posterior
    return probability


if __name__ == "__main__":
    checked = 0
    for counts in ((0, 0, 0), (3, 1, 2), (0, 0, 0, 0), (0, 1, 2, 5)):
        for depth in (0, 1, 2):
            paths = list(product(proper_rows(len(counts)), repeat=depth))
            normalizer = sum(data_likelihood(counts, data) for data in paths)
            assert completion(counts, depth) == normalizer
            for data in paths:
                assert sequential_probability(counts, data) == data_likelihood(counts, data) / normalizer
            checked += len(paths)
    print(f"Verified all {checked} ordered paths across twelve exact posterior-completion tests.")
