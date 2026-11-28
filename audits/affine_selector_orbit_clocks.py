"""One-bit affine insertions and pointwise native clocks on one SAT selector orbit."""

from functools import lru_cache
from itertools import combinations, permutations

import numpy as np

from adjacent_width_native_clock_audit import operation


def verdict(n, packed):
    half = n // 2
    negatives = packed >> half
    return ((packed & negatives & ((1 << half) - 1)) == 0) & (
        negatives != (1 << (n - half)) - 1
    )


def extend(n, packed):
    half = n // 2
    if n % 2 == 0:
        source = half + (1 - half % 2)
        return packed | (((packed >> source) & 1) << n)
    positives = (1 << half) - 1
    tip = packed >> (n - 1)
    return (packed & positives) | ((1 - tip) << half) | ((packed >> half) << (half + 1))


def unpack(n, packed):
    width = (n - 1).bit_length()
    return tuple((packed >> i) % (1 << width) for i in range(0, n, width))


def native(width, opcode, a, b):
    if width == 5:
        return operation(opcode, a, b)
    mask = (1 << width) - 1
    sign = (mask + 1) // 2
    signed = (a ^ sign) - sign
    if opcode < 6:
        result = (a & b, a | b, a ^ b, a + b, a - b, a * b)[opcode]
    elif opcode < 12:
        shift = np.minimum(b, width) if opcode < 9 else b % width
        result = (a << shift, a >> shift, signed >> shift)[(opcode - 6) % 3]
    elif opcode < 14:
        shift = (b if opcode == 12 else -b) % width
        result = (a << shift) | (a >> (width - shift))
    else:
        signed_b = (b ^ sign) - sign
        result = (a == b, a < b, signed < signed_b, a != b, a >= b, signed >= signed_b)[opcode - 14]
    return np.asarray(result, dtype=np.int64) & mask


def bounds(n, packed):
    base = unpack(n, packed)
    width = (n - 1).bit_length()
    assert verdict(n, packed)
    lengths = [1 << min(width, n - width * i) for i in range(len(base))]

    # Check conflicts by physical bit index. This also works past 64 packed bits.
    def edited_verdict(edits):
        conflicts, all_negative = False, True
        for j in range((n + 1) // 2):
            def bit(pos):
                site, shift = divmod(pos, width)
                return (edits.get(site, base[site]) >> shift) & 1
            neg = bit(n // 2 + j)
            if j < n // 2:
                conflicts = conflicts | (bit(j) & neg)
            all_negative = all_negative & neg
        return (conflicts | all_negative) == 0

    marked = [i for i, lim in enumerate(lengths)
              if not np.all(edited_verdict({i: np.arange(lim)}))]
    # Only the first reads of these cells supply free address observations.
    # A wire cannot supply the first original read of a source it already used.
    def pinnable(value, ancestors):
        return value in marked and value not in ancestors

    free_sets = []
    for i in marked:
        if pinnable(base[i], (i,)):
            free_sets.append(1 << i)

    for i, j in combinations(marked, 2):
        a, b = np.indices((lengths[i], lengths[j]))
        negatives = ~edited_verdict({i: a, j: b})
        for k, values in ((i, a), (j, b)):
            if pinnable(base[k], (k,)):
                negatives &= values == base[k]
        # A component is allowed as soon as one possible actual test could
        # eliminate all negative edits. Each branch is checked separately.
        survives = True
        for op in (14, 15, 16):
            for u, v, au, av in ((a, b, base[i], base[j]), (b, a, base[j], base[i])):
                fixed = native(width, op, au, av)
                if not np.any(negatives & (native(width, op, u, v) == fixed)):
                    survives = False
        if survives:
            for (values, center), (other_values, other_center) in permutations(
                    ((a, base[i]), (b, base[j]))):
                for opcode in range(20):
                    target = int(native(width, opcode, center, other_center))
                    if pinnable(target, (i, j)):
                        if not np.any(negatives & (native(width, opcode, values, other_values) == target)):
                            survives = False
                            break
                if not survives:
                    break
        if not survives:
            free_sets.append((1 << i) | (1 << j))

    # Larger components were not tested. Including every triple suffices for
    # an upper bound on the number of disjoint possible free components.
    free_sets.extend(sum(1 << i for i in triple) for triple in combinations(marked, 3))

    @lru_cache(None)
    def max_components(remaining):
        return max((1 + max_components(remaining ^ group) for group in free_sets
                    if group & remaining == group), default=0)

    m = len(marked)
    free = max_components(sum(1 << i for i in marked))
    return m, free, 2 * m - free


def main():
    for n in range(4, 18):
        xs = np.arange(1 << n)
        ys = extend(n, xs)
        assert len(np.unique(ys)) == len(xs)
        assert np.array_equal(verdict(n, xs), verdict(n + 1, ys))
    x = sum(v << (5 * i) for i, v in enumerate((6, 25, 25, 6, 0)))
    expected = [7, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 10, 10, 10, 10]
    expected.extend([18, 19, 15])
    found = []
    for n in range(21, 66):
        if n <= 36 or n in (63, 64, 65):
            result = bounds(n, x)
            found.append(result[-1])
            print(n, unpack(n, x), result)
        x = extend(n, x)
    assert found == expected


if __name__ == '__main__':
    main()
