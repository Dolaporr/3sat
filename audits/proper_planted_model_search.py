"""Exact finite checks for model tilting and weighted-budget witness search."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from random import Random


def cycle_names(perm):
    names = [-1] * len(perm)
    count = 0
    for start in range(len(perm)):
        if names[start] >= 0:
            continue
        j = start
        while names[j] < 0:
            names[j] = count
            j = perm[j]
        count += 1
    return tuple(names)


def satisfied(names, signs, assignment):
    return all(any(((assignment >> names[i]) ^ (signs >> i)) & 1
                   for i in range(start, start + 3))
               for start in range(0, len(names), 3))


def weighted_search(names, signs):
    v = max(names) + 1
    degrees = [0] * v
    positive = [0] * v
    for i, x in enumerate(names):
        degrees[x] += 1
        positive[x] += 1 - ((signs >> i) & 1)
    baseline = sum(1 << x for x in range(v) if 2 * positive[x] > degrees[x])

    def search(x, assignment, remaining):
        if x == v:
            return assignment if satisfied(names, signs, assignment) else None
        found = search(x + 1, assignment, remaining)
        if found is None and remaining >= degrees[x]:
            return search(x + 1, assignment ^ (1 << x), remaining - degrees[x])
        return found

    for budget in range(len(names) + 1):
        found = search(0, baseline, budget)
        if found is not None:
            return found, budget
    return None, None


def proper_histogram(m):
    histogram = Counter()
    for perm in permutations(range(m)):
        names = cycle_names(perm)
        if all(len(set(names[j:j + 3])) == 3 for j in range(0, m, 3)):
            histogram[names] += 1
    return histogram


def exact_measures(q):
    m = 3 * q
    histogram = proper_histogram(m)
    pairs = sum(histogram.values())
    weighted_wirings = sum(mult * 2 ** (1 + max(names))
                           for names, mult in histogram.items())
    sat_pairs = edge_sat_sum = numerator_raw = numerator_edge = Fraction()
    for names, mult in histogram.items():
        v = max(names) + 1
        degrees = [names.count(i) for i in range(v)]
        all_models = list(range(2 ** v))
        plant_counts = Counter()
        for hidden in all_models:
            for truth in product(range(1, 8), repeat=q):
                signs = 0
                for i, x in enumerate(names):
                    literal_truth = (truth[i // 3] >> (i % 3)) & 1
                    negative = literal_truth ^ ((hidden >> x) & 1)
                    signs |= negative << i
                plant_counts[signs] += 1
        for signs in range(2 ** m):
            models = [x for x in all_models if satisfied(names, signs, x)]
            count = len(models)
            assert plant_counts[signs] == count
            found, budget = weighted_search(names, signs)
            assert found in models if count else found is None
            if not count:
                continue
            sat_pairs += mult
            edge_sat_sum += Fraction(mult, 2 ** v)
            # Compute the inverse-model expectation under each planted measure.
            p = Fraction(plant_counts[signs], (2 ** v) * 7 ** q)
            numerator_raw += Fraction(mult * 2 ** v, weighted_wirings) * p / count
            numerator_edge += Fraction(mult, pairs) * p / count
            positive = [sum(1 - ((signs >> i) & 1)
                            for i, name in enumerate(names) if name == x)
                        for x in range(v)]
            center = sum(1 << x for x in range(v) if 2 * positive[x] > degrees[x])
            best = min(sum(d for x, d in enumerate(degrees) if (u ^ center) >> x & 1)
                       for u in models)
            assert budget == best
    p_sat = sat_pairs / (pairs * 2 ** m)
    p_edge = edge_sat_sum / (pairs * 2 ** m)
    assert p_sat == Fraction(7, 8) ** q * Fraction(weighted_wirings, pairs) * numerator_raw
    assert p_edge == Fraction(7, 8) ** q * numerator_edge
    assert weighted_wirings <= factorial(m + 1)
    return pairs, p_sat, p_edge


def arbitrary_tests():
    rng = Random(11381)
    for trial in range(400):
        v = rng.randrange(3, 9)
        rows = [rng.sample(range(v), 3) for _ in range(rng.randrange(5, 28))]
        names = [x for row in rows for x in row]
        signs = rng.getrandbits(len(names))
        if trial % 7 == 0:
            offset = len(names)
            names.extend([0, 1, 2] * 8)
            signs |= sum(pattern << (offset + 3 * pattern) for pattern in range(8))
        found, _ = weighted_search(names, signs)
        possible = any(satisfied(names, signs, u) for u in range(2 ** v))
        assert (found is not None) == possible
        if found is not None:
            assert satisfied(names, signs, found)


if __name__ == "__main__":
    for q in (1, 2):
        print(q, exact_measures(q))
    arbitrary_tests()
    print("400 arbitrary-sign witness/UNSAT checks passed")
