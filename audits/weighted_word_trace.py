"""Exact checks for word comparisons on two separately preprocessed input banks."""
from collections import Counter
from fractions import Fraction
from math import isqrt


def fourier_norm(values):
    coefficients = list(values)
    size = len(coefficients)
    stride = 1
    while stride < size:
        for start in range(0, size, stride * 2):
            for index in range(start, start + stride):
                low = coefficients[index]
                high = coefficients[index + stride]
                coefficients[index] = low + high
                coefficients[index + stride] = low - high
        stride *= 2
    return Fraction(sum(map(abs, coefficients)), size)


def verify_norms():
    for width in range(1, 9):
        modulus = 1 << width
        for relation, expected in [
            (lambda a, b: a == b, (Fraction(1), 2 - Fraction(2, modulus))),
            (lambda a, b: a > b, (1 + Fraction(width, 2) - Fraction(1, modulus),
                                   1 + Fraction(width, 2))),
        ]:
            values = [int(relation(a, b)) for a in range(modulus) for b in range(modulus)]
            assert (fourier_norm(values), fourier_norm(1 - v for v in values)) == expected


def parity_table(x_digit, block_bits):
    return sum(((x_digit & z).bit_count() % 2) << z for z in range(1 << block_bits))


def order_answers(x, y, length, block_bits):
    mask = (1 << block_bits) - 1
    for start in range(0, length, block_bits):
        a = parity_table((x >> start) & mask, block_bits)
        index = (y >> start) & mask
        yield int(a > (a ^ (1 << index)))


def equality_answers(x, y, length):
    for i in range(length):
        # (x_i,1) == (1,y_i) exactly when both bits are one.
        yield int((2 * ((x >> i) & 1) + 1) == (2 + ((y >> i) & 1)))


def partner(y, length):
    result = 0
    for i in range(0, length, 2):
        a, b = (y >> i) & 1, (y >> (i + 1)) & 1
        result |= b << i | (a ^ b) << (i + 1)
    return result


def check_actual_paths(length, core, order):
    width = 8 if order else 2
    norms = ((1 + Fraction(width, 2), 1 + Fraction(width, 2) - Fraction(1, 1 << width))
             if order else (2 - Fraction(2, 1 << width), Fraction(1)))
    answers = (lambda x, y: tuple(order_answers(x, y, length, 3))) if order else (
        lambda x, y: tuple(equality_answers(x, y, length)))
    histogram = Counter()
    size = 1 << length
    row_counts = [Counter() for _ in range(size)]
    col_counts = [Counter() for _ in range(size)]
    paths = []
    for y in range(1 << length):
        jy = partner(y, length)
        for x in range(1 << length):
            first = answers(x, y)
            rail = sum(first) % 2
            trace = first
            if rail == core:
                verdict = core
            else:
                second = answers(x, jy)
                verdict = sum(second) % 2
                trace += second
            expected = ((x & y).bit_count() % 2 + (x & jy).bit_count() % 2 + core >= 2)
            assert verdict == expected
            histogram[trace] += 1
            row_counts[x][trace] += 1
            col_counts[y][trace] += 1
            paths.append(trace)
    assert sum(histogram.values()) == 1 << (2 * length)
    # Upper-round every square root so the moment check is a rational certificate.
    precision = 1 << 12
    weighted_roots = Counter()
    for index, path in enumerate(paths):
        y, x = divmod(index, size)
        square = row_counts[x][path] * col_counts[y][path] * precision**2
        root = isqrt(square)
        weighted_roots[path] += root + (root * root < square)
    moment_numerator = Fraction(0)
    for path, count in histogram.items():
        ones = sum(path)
        product = norms[1] ** ones * norms[0] ** (len(path) - ones)
        assert count <= 3 * (1 << (3 * length // 2)) * product
        moment_numerator += weighted_roots[path] / product
    assert moment_numerator / (size**3 * precision) <= Fraction(3, 1 << (length // 2))
    return len(histogram)


def verify_block_decomposition(length):
    size = 1 << length
    low_bits = sum(1 << i for i in range(0, length, 2))

    def swap(value):
        return ((value & low_bits) << 1) | ((value >> 1) & low_bits)

    def q(value):
        return ((value >> 1) & value & low_bits).bit_count() % 2

    assert fourier_norm((-1) ** q(x) for x in range(size)) == 1 << (length // 2)
    for y in range(size):
        for ay in (y, partner(y, length), y ^ partner(y, length)):
            uy = swap(ay)
            for x in range(size):
                assert q(x ^ uy) ^ q(x) ^ q(uy) == (x & ay).bit_count() % 2


if __name__ == '__main__':
    verify_norms()
    for width in [2, 4, 6, 8]:
        verify_block_decomposition(width)
    print('All three bent-function factorizations at even widths 2 through 8.')
    print('Exact Fourier norms for both outcomes of EQ and GT at each width 1 through 8.')
    for length in [4, 6, 8]:
        leaves = [check_actual_paths(length, core, order)
                  for order in [False, True] for core in [0, 1]]
        print(f'{length} bits per bank, {4**length:,} input pairs per tree, private-code moment verified, leaf counts {leaves}.')
