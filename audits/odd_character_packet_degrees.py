"""Independent checks for the nontrivial-character degree bound in characteristic two."""

from itertools import product
from random import Random


def multiply_gf16(a, b):
    """Polynomial-basis GF(16), modulo X^4+X+1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011
    return result


MUL = [[multiply_gf16(a, b) for b in range(16)] for a in range(16)]


def power(a, e):
    value = 1
    for _ in range(e):
        value = MUL[value][a]
    return value


ROOTS = [power(power(2, 3), j) for j in range(5)]
assert len(set(ROOTS)) == 5 and power(ROOTS[1], 5) == 1


def degree(values):
    """Multilinear degree by the Boolean Möbius transform in characteristic two."""
    coeffs = values.copy()
    step = 1
    while step < len(coeffs):
        for start in range(step, len(coeffs), 2 * step):
            for j in range(start, start + step):
                coeffs[j] ^= coeffs[j - step]
        step *= 2
    return max((i.bit_count() for i, c in enumerate(coeffs) if c), default=-1)


def twist(factors):
    outputs = [1]
    for c in factors:
        outputs += [MUL[c][v] for v in outputs]
    return outputs


def test_uncertainty():
    cases = 0
    rng = Random(191023)
    for n in range(1, 5):
        settings = product(ROOTS[1:], repeat=n) if n <= 3 else [ROOTS[1:]]
        for constants in settings:
            chars = twist(constants)
            for fn in range(1, 1 << (1 << n)):
                f = [(fn >> i) & 1 for i in range(1 << n)]
                g = [c if x else 0 for c, x in zip(chars, f)]
                assert degree(f) + degree(g) >= n
                cases += 1
            for _ in range(32):
                f = [rng.randrange(16) for _ in chars]
                f[0] = rng.randrange(1, 16)
                g = [MUL[c][x] for c, x in zip(chars, f)]
                assert degree(f) + degree(g) >= n
                cases += 1
    return cases


def min_degree_on_zero_carry(weights, p):
    """Find the exact minimum binary degree of f with f(0)=1 on a carry fiber.

    Unknowns are truth values on fiber points, so every solution automatically
    vanishes off the fiber. Rows encode high-degree Möbius coefficients.
    """
    n = len(weights)
    sums = [(0, 0)]
    for a, b in weights:
        sums += [((x + a) % p, (y + b) % p) for x, y in sums]
    allowed = [i for i, pair in enumerate(sums) if pair == (0, 0)]
    assert allowed[0] == 0
    rhs = 1 << len(allowed)
    rows = [
        sum(1 << j for j, x in enumerate(allowed) if x & mask == x)
        for mask in range(1 << n)
    ]
    for d in range(n + 1):
        basis = {}
        for row in [1 | rhs] + [r for mask, r in enumerate(rows) if mask.bit_count() > d]:
            while row & (rhs - 1):
                lead = (row & (rhs - 1)).bit_length() - 1
                if lead not in basis:
                    basis[lead] = row
                    break
                row ^= basis[lead]
            else:
                if row == rhs:
                    break
        else:
            return d
    raise AssertionError("singleton indicator has degree n")


def test_fiber_degrees():
    cases = 0
    rng = Random(314160)
    p = 5
    choices = [c for c in product(range(p), repeat=2) if c != (0, 0)]
    for n in range(1, 10):
        for _ in range(20):
            weights = rng.choices(choices, k=n)
            size = max(
                sum((u*a + v*b) % p != 0 for a, b in weights)
                for u, v in choices
            )
            assert (p + 1) * size >= p*n
            minimum = min_degree_on_zero_carry(weights, p)
            assert 2 * minimum >= size
            cases += 1
    for k in range(1, 6):
        weights = [(1, 0), (-1, 0)] * k
        assert min_degree_on_zero_carry(weights, p) == k
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{test_uncertainty()} function/twist checks")
    print(f"{test_fiber_degrees()} exact GF(2) fiber degrees")
