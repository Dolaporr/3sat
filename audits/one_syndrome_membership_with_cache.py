"""Check single equality-verdict bounds with a cache and diagonal-only probe budgets."""

from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def volume(p, n, degree):
    return sum(comb(n, j) * (p - 1)**j for j in range(min(degree, n) + 1))


def rank_mod(rows, prime):
    pivots = {}
    for sample in rows:
        row = [v % prime for v in sample]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j in pivots:
                factor = row[j]
                row = [(a - factor * b) % prime for a, b in zip(row, pivots[j])]
            else:
                scale = pow(row[j], -1, prime)
                pivots[j] = [(v * scale) % prime for v in row]
                break
    return len(pivots)


def binary_syndrome(x, rows):
    return sum(((x & row).bit_count() % 2) << j for j, row in enumerate(rows))


def binary_code(rows):
    words = {0}
    for row in rows:
        words |= {a ^ row for a in words}
    assert len(words) == 1 << len(rows)
    return words


def audit_fourier():
    # F_2 data, F_3 or F_5 coefficients. The seventh simplex coordinate is punctured.
    rows = (0b010101, 0b100110, 0b111000)
    n, h = 6, 1
    code = binary_code(rows)
    assert min(u.bit_count() for u in code if u) == 3
    balls = [{u ^ v for v in range(1 << n) if v.bit_count() <= h} for u in code]
    freqs = sorted(set.union(*balls))
    size = len(freqs)
    assert size == len(code) * volume(2, n, h) == 56
    rng = Random(92761)
    rank_tests = 0
    for field in (3, 5):
        matrix = [[(-1)**((x & v).bit_count() % 2) for v in freqs] for x in range(1 << n)]
        assert rank_mod(matrix, field) == size
        for cardinality in (0, 1, 3, 13, 29, 55, 61):
            for _ in range(8):
                sample = rng.sample(range(1 << n), cardinality)
                assert (1 << n) * rank_mod([matrix[x] for x in sample], field) >= size * cardinality
                rank_tests += 1
    return rows, rank_tests


def max_fast_yes(classes, labels, cuts, depth):
    """Exact adaptive raw-bit tree optimum with unbounded remaining time on other paths."""
    @lru_cache(None)
    def solve(group, allowed, remaining):
        if not (allowed & group):
            return 0
        if not (group & ~allowed):
            return group.bit_count()
        if not remaining:
            return 0
        return max(solve(group & cut, allowed, remaining - 1) +
                   solve(group & ~cut, allowed, remaining - 1)
                   for cut in cuts if group & cut and group & ~cut)
    return sum(solve(group, label, depth) for group in classes for label in labels)


def audit_advice(rows):
    n = 6
    count = 1 << n
    all_rows = (1 << count) - 1
    cuts = [sum(1 << x for x in range(count) if x >> j & 1) for j in range(n)]
    labels = [sum(1 << x for x in range(count) if binary_syndrome(x, rows) == y)
              for y in range(1 << len(rows))]
    tests, high = 0, 0
    for permitted in combinations(range(len(labels)), 2):
        group = labels[permitted[0]] | labels[permitted[1]]
        # Some cache functions depend on the raw symbols even within a syndrome.
        for flag in [0, all_rows, *cuts]:
            for first in (group, group & flag, group ^ flag, labels[permitted[0]],
                          (labels[permitted[0]] & flag) | (labels[permitted[1]] & ~flag)):
                classes = (first, all_rows ^ first)
                for d in (0, 1, 2):
                    cheap = max_fast_yes(classes, labels, cuts, d)
                    for h in (0, 1):
                        assert cheap * len(labels) * volume(2, n, h) <= (
                            count * len(classes) * volume(2, n, h + d))
                    high = max(high, cheap) if d == 1 else high
                    tests += 1
    # An honest receiver can reject every prescribed nonzero offset with one cached bit.
    for e in range(1, len(labels)):
        j = (e & -e).bit_length() - 1
        assert all(((binary_syndrome(x, rows) ^ (binary_syndrome(x, rows) ^ e)) >> j) & 1
                   for x in range(count))
    return tests, high


def audit_shells():
    queries = 0
    for p, n in ((2, 6), (3, 4)):
        domain = list(product(range(p), repeat=n))
        for t in range(n + 1):
            uncovered = set(range(len(domain)))
            shells = []
            for center in domain:
                shells.append({i for i, x in enumerate(domain)
                               if sum(a != b for a, b in zip(center, x)) == t})
            cache = {}
            while uncovered:
                index = max(range(len(domain)), key=lambda j: len(shells[j] & uncovered))
                for i in shells[index] & uncovered:
                    cache[i] = index
                uncovered -= shells[index]
            for i, x in enumerate(domain):
                center = domain[cache[i]]
                for y in domain:
                    diff = [j for j in range(n) if y[j] != center[j]]
                    accepts = len(diff) == t and all(y[j] == x[j] for j in diff)
                    assert accepts == (x == y)
                    queries += 1
    return queries


def audit_exclusive_regions(rows):
    rng = Random(2268)
    n = 6
    size = 1 << n
    rank = len(rows)
    nlabels = 1 << rank
    full = (1 << size) - 1
    fibers = [sum(1 << x for x in range(size) if binary_syndrome(x, rows) == y)
              for y in range(nlabels)]
    checks = 0
    for limited in (False, True):
        sites = range(2 if limited else n)
        cylinders = [sum(1 << x for x in range(size)
                         if all((x >> site & 1) == bit for site, bit in zip(supp, pattern)))
                     for width in (1, 2) for supp in combinations(sites, width)
                     for pattern in product((0, 1), repeat=width)]
        for _ in range(120):
            groups = [0 for _ in fibers]
            for term in rng.sample(cylinders, rng.randint(1, len(cylinders))):
                groups[rng.randrange(nlabels)] |= term
            total = 0
            for group in groups:
                total |= group
            unique_mass = 0
            right_label = 0
            aggregate_error = 0
            for y, group in enumerate(groups):
                others = 0
                for z, other in enumerate(groups):
                    if z != y:
                        others |= other
                exclusive = group & ~others & full
                assert exclusive == (total ^ others)
                unique_mass += exclusive.bit_count()
                right_label += (exclusive & fibers[y]).bit_count()
                for dnf in (total, others):
                    error = abs(nlabels * (dnf & fibers[y]).bit_count() - dnf.bit_count())
                    if limited:
                        assert error == 0
                    aggregate_error += error
            assert abs(nlabels * right_label - unique_mass) <= aggregate_error
            checks += 1
    return checks


def check_weight_hierarchy(rows):
    n = 6
    code = binary_code(rows)
    rank = len(rows)
    subspaces = [{frozenset({0})}]
    for _ in range(rank):
        subspaces.append({prev | frozenset(c ^ a for c in prev)
                          for prev in subspaces[-1] for a in range(1 << n) if a not in prev})
    for blocks, expected in [([1 << j for j in range(n)], [6, 5, 3, 0]),
                             ([3, 12, 48], [3, 3, 2, 0])]:
        index_sets = {sum((block for j, block in enumerate(blocks) if bitset >> j & 1), 0):
                      bitset.bit_count() for bitset in range(1 << len(blocks))}
        hierarchy = []
        for d in range(rank + 1):
            hierarchy.append(min(count for mask, count in index_sets.items()
                                 if sum(not (c & ~mask) for c in code) >= 1 << d))
        assert list(reversed(hierarchy)) == expected
        # Enumerate every choice of linear advice up to basis equivalence. On the
        # zero fiber a read set succeeds exactly when it hides no wrong syndrome.
        wrong = [h for h in range(1 << n) if binary_syndrome(h, rows)]
        for level, spaces in enumerate(subspaces):
            minimum = len(blocks)
            for space in spaces:
                directions = [h for h in wrong if all((h & q).bit_count() % 2 == 0 for q in space)]
                cost = min(count for mask, count in index_sets.items()
                           if all(mask & h for h in directions))
                assert cost >= expected[level]
                minimum = min(minimum, cost)
            assert minimum == expected[level]
    return sum(map(len, subspaces))


def dirty_input_example():
    # The second word is initially public zero but may subsequently be overwritten.
    def run(x, y, replay):
        memory = [x, 0]
        if not replay:
            memory[1] = 1 - x
        return memory[y] == 0

    assert all(run(x, y, False) == (x == y) for x, y in product((0, 1), repeat=2))
    # At x=0 the y=0 continuation consumes no dirty word. Applying its empty
    # dictionary with raw defaults to another query on the same x is unsound.
    assert run(0, 0, True) and run(0, 1, True) and not run(0, 1, False)


if __name__ == "__main__":
    test_rows, rank_trials = audit_fourier()
    tree_trials, high = audit_advice(test_rows)
    comparisons = audit_shells()
    subspaces = check_weight_hierarchy(test_rows)
    exclusive = audit_exclusive_regions(test_rows)
    dirty_input_example()
    print(f"{rank_trials} translated-rank tests, {tree_trials} adaptive cache budgets "
          f"(largest one-probe success set tested: {high}/64), "
          f"{comparisons} shell comparisons, {exclusive} exclusive-region trials, "
          f"{subspaces} linear cache spaces with individual "
          f"and blocked probes, dirty-input fallback counterexample")
