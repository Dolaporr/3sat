"""Exact deterministic certificate costs for small advice-colored table classes."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def two_advice_symbols(d, k):
    hidden = [x for x in range(1 << d) if x.bit_count() <= k]
    all_tables = (1 << len(hidden)) - 1
    probes = sorted(range(1 << d), key=int.bit_count)
    distinguishing = []
    for x in hidden:
        choices = []
        for q in probes:
            conflicts = sum(1 << j for j, y in enumerate(hidden) if y != x and not ((x ^ y) & q))
            choices.append((q.bit_count(), conflicts))
        distinguishing.append(choices)

    @lru_cache(None)
    def class_cost(family):
        cost = 0
        for j, choices in enumerate(distinguishing):
            if (family >> j) & 1:
                cost = max(cost, next(q for q, conflicts in choices if not (family & conflicts)))
        return cost

    best = min(max(class_cost(left), class_cost(all_tables ^ left))
               for left in range(1, all_tables+1, 2))
    assert best * 2 >= d-1 if k >= 2 else True
    return class_cost(all_tables), best, (all_tables+1)//2


def check_residue_verifier(d, k, m):
    instances = [x for x in range(1 << d) if x.bit_count() <= k]
    smallest = d
    for actual, proposed in product(instances, repeat=2):
        if proposed & ~actual or actual.bit_count() % m != proposed.bit_count() % m:
            continue
        if actual != proposed:
            smallest = min(smallest, (actual ^ proposed).bit_count())
    assert smallest == m
    return smallest


def chain_density(d, m):
    # Check the expected collision estimate under a deliberately nonlinear advice function.
    def color(x):
        return ((x ^ (x >> 1)).bit_count() + (x*x).bit_count()) % m

    mass = Fraction()
    for i in range(m+1):
        sets = list(combinations(range(d), i))
        for items in sets:
            x = sum(1 << a for a in items)
            remaining = sorted(set(range(d)).difference(items))
            for j in range(i+1, m+1):
                extensions = list(combinations(remaining, j-i))
                hits = sum(color(x) == color(x | sum(1 << a for a in extra)) for extra in extensions)
                mass += Fraction(hits, len(sets)*len(extensions))
    assert mass >= 1
    return mass


if __name__ == '__main__':
    for d, k in ((3,1),(3,2),(4,2),(5,2)):
        print('keys, patch cap, costs with 0/1 advice bits, partitions:', d, k, *two_advice_symbols(d,k))
    print('fewest hidden cells after residue and positive checks:', check_residue_verifier(8,5,3))
    print('mean same-advice prefix pairs on a random chain:', chain_density(8,4))
