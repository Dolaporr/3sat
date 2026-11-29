"""Enumerate binary affine certificates of a two-coordinate field-dot test."""

from collections import Counter
from itertools import product
from random import Random


def multiply(a, b):
    """F4 in the basis 1, alpha with alpha^2 = alpha + 1."""
    polynomial = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return polynomial ^ (7 if polynomial & 4 else 0)


def field_dot(z, m):
    u, v = z & ((1 << m) - 1), z >> m
    result = 0
    for pos in range(0, m, 2):
        result ^= multiply((u >> pos) & 3, (v >> pos) & 3)
    return result


def directions(n):
    """Binary linear subspaces, each once by its reduced pivot basis."""
    def extend(points, pivots, next_pivot):
        yield len(points).bit_length() - 1, sum(1 << i for i in points)
        for p in range(next_pivot, n):
            for v in range(1 << p, 1 << (p + 1)):
                if not v & pivots:
                    new_points = points + tuple(t ^ v for t in points)
                    yield from extend(new_points, pivots | (1 << p), p + 1)
    yield from extend((0,), 0, 0)


def expected(m, c, z, q):
    if c == 0 or z == 0:
        return m
    return m + 1 if c == q else m - 1


def audit(m, points):
    n = 2 * m
    values = [field_dot(z, m) for z in range(1 << n)]
    for c in range(4):
        assert values.count(c) == (1 << (m - 2)) * ((1 << m) - 1 + 4 * (c == 0))
    # Translating the verdict by z puts every flat through z at the origin.
    tests = []
    for z in points:
        for c in range(4):
            opposing = sum(1 << v for v in range(1 << n)
                           if (values[z ^ v] == c) != (values[z] == c))
            tests.append((z, c, opposing))
    best = [-1] * len(tests)
    counts = Counter()
    for dim, direction in directions(n):
        counts[dim] += 1
        for i, (_, _, opposing) in enumerate(tests):
            if dim > best[i] and direction & opposing == 0:
                best[i] = dim
    # Gaussian binomial recurrence independently checks every direction count.
    gaussian = [1]
    for rank in range(1, n + 1):
        gaussian = [1] + [gaussian[j - 1] + (1 << j) * gaussian[j]
                          for j in range(1, rank)] + [1]
    assert [counts[j] for j in range(n + 1)] == gaussian
    for (z, c, _), dim in zip(tests, best):
        assert n - dim == expected(m, c, z, values[z]), (m, z, c, n - dim)
    return sum(counts.values()), len(tests)


def audit_successors():
    m = 2
    differences = set()
    for z in range(1 << (2 * m)):
        u, v = z & 3, z >> m
        for c in range(4):
            old_q = field_dot(z, m)
            for a in range(4):
                for b in range(4):
                    new_z = (u | (a << m)) | ((v | (b << m)) << (m + 2))
                    new_c = c ^ multiply(a, b)
                    new_q = field_dot(new_z, m + 2)
                    assert (old_q == c) == (new_q == new_c)
                    delta = expected(m + 2, new_c, new_z, new_q) - expected(m, c, z, old_q)
                    assert 1 <= delta <= 3
                    if a == b == 0:
                        assert delta == 2
                    differences.add(delta)
    assert differences == {1, 2, 3}


def packed_fields(left, right):
    """Validate printed digits, then return the two packed lanes of the scanner."""
    k = len(left)
    assert k == len(right) and k % 2 == 0
    even = int.from_bytes(bytes([1, 0]) * (k // 2), "little")
    odd = even << 8
    lanes = even | odd
    zeroes = int.from_bytes(b"0" * k, "little")
    x, y = (int.from_bytes(s, "little") for s in (left, right))
    if (x & ~lanes) != zeroes or (y & ~lanes) != zeroes:
        raise ValueError("nonbinary ASCII digit")
    x, y = x & lanes, y & lanes
    jy = ((y >> 8) & even) | (((y << 8) ^ y) & odd)
    return x & y, x & jy


def audit_packed_fields():
    if __package__:
        from .private_prediction_sat_handoffs import forms, make_file
    else:
        from private_prediction_sat_handoffs import forms, make_file

    rng = Random(20)
    pairs = 0
    for k in (2, 4, 6, 8, 24, 64):
        values = range(1 << k) if k <= 6 else [rng.getrandbits(k) for _ in range(80)]
        for x, y in product(values, repeat=2):
            u, v = (format(a, f"0{k}b").encode() for a in (x, y))
            words = packed_fields(u, v)
            assert tuple(t.bit_count() % 2 for t in words) == forms(x, y, k)
            pairs += 1
    for bad in (b"02", b"/1", b"30", b"0 "):
        try:
            packed_fields(bad, b"11")
        except ValueError:
            continue
        raise AssertionError(bad)

    # The small upstream layout has two blocks, four copies per gate, two rails.
    for x, y, core, offsets in ((9, 6, 0, (1, 1)), (7, 12, 1, (0, 1))):
        data, left_words, right_words = make_file(x, y, offsets, core)
        data_words = sorted(right_words)
        assert len(data_words) == 16 and {b - 1 for b in data_words} == left_words
        seen = {}
        acc = [0, 0]
        for index, word in enumerate(data_words):
            boundary = 4 * word
            fields = (data[boundary - 2:boundary], data[boundary:boundary + 2])
            block = (index // 4) % 2
            if block in seen:
                assert fields == seen[block]
            else:
                seen[block] = fields
                for rail, mask in enumerate(packed_fields(*fields)):
                    acc[rail] ^= mask
        assert tuple(t.bit_count() % 2 for t in acc) == forms(x, y, 4)
    return pairs


if __name__ == "__main__":
    for m in (2, 4):
        points = range(1 << (2 * m))
        count, cases = audit(m, points)
        print(f"m={m}: {count:,} linear directions, {cases} point/target pairs passed")
    audit_successors()
    print("1,024 verdict-preserving one-plane extensions passed")
    print(f"{audit_packed_fields():,} packed rail pairs and two physical DIMACS files passed")
