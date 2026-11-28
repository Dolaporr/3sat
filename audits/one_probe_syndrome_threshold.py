"""Enumerate actual one-probe cache classes and replay open-neighborhood decoders."""

from itertools import combinations


def labels_for(rows, n):
    return [sum(((row & x).bit_count() % 2) << i for i, row in enumerate(rows))
            for x in range(1 << n)]


def one_probe_class(points, labels, n):
    """Return whether each achieved label has a deterministic one-read equality test."""
    achieved = {labels[x] for x in points}
    if len(achieved) <= 1:
        return True
    for label in achieved:
        for j in range(n):
            own = {x >> j & 1 for x in points if labels[x] == label}
            others = {x >> j & 1 for x in points if labels[x] != label}
            if own.isdisjoint(others):
                break
        else:
            return False
    return True


def check_small_classes():
    # Both examples have n=4 and can be exhausted without assuming a form of preprocessing.
    n = 4
    for rows, expected in [([0b0111], 8), ([0b1001, 0b1010, 0b1100], 4)]:
        labels = labels_for(rows, n)
        census = [0] * (2**n + 1)
        for k in range(1, 2**n + 1):
            for group in combinations(range(2**n), k):
                if one_probe_class(group, labels, n):
                    census[k] += 1
        assert max(k for k, count in enumerate(census) if count) == expected
        print(f"n=4, rank={len(rows)}: all 65535 nonempty classes; largest admissible size {expected}")


def center(x, n):
    j = 0
    for i in range(n):
        if x >> i & 1:
            j ^= i
    return x ^ (1 << j)


def check_decoder(n, exhaustive_queries):
    words = 1 << n
    labels = labels_for([(1 << i) | (1 << (n-1)) for i in range(n-1)], n)
    groups = {}
    for x in range(words):
        groups.setdefault(center(x, n), []).append(x)
    assert len(groups) * n == words
    for c, points in groups.items():
        directory = {labels[c ^ (1 << i)]: i for i in range(n)}
        assert len(directory) == n and len(points) == n
        for x in points:
            matched = [label for label, i in directory.items() if (x ^ c) >> i & 1]
            assert matched == [labels[x]]
            if exhaustive_queries:
                for y in range(words // 2):
                    result = y in directory and ((x ^ c) >> directory[y] & 1)
                    assert bool(result) == (y == labels[x])
    print(f"n={n}: {len(groups)} cache centers, {n} points per class")


if __name__ == "__main__":
    check_small_classes()
    check_decoder(4, True)
    check_decoder(8, True)
    check_decoder(16, False)
