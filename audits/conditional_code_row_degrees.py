"""Finite checks for the conditional Fourier degree bound and Toeplitz transforms."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from shutil import which
from subprocess import check_output, run


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def local_evaluation(point, degree, monomial_ids):
    """Evaluate products of at most degree unary digit indicators at this point."""
    active = tuple((i, value) for i, value in enumerate(point) if value)
    return sum(1 << monomial_ids[m]
               for length in range(min(degree, len(active)) + 1)
               for m in combinations(active, length))


def minimum_certificate_degree(p, rows, current):
    """Exact GF(2) symbol-local degree on the conditional zero transcript.

    The basis for one p-ary coordinate is 1 and the point indicators for
    nonzero digits. A degree-d function can use products on at most d sites.
    There is a certificate exactly when evaluation at zero is independent
    of the evaluations on all negative instances with the specified history.
    """
    n = len(rows[current])
    negatives = [x for x in product(range(p), repeat=n)
                 if all(dot(r, x) % p == 0 for r in rows[:current])
                 and dot(rows[current], x) % p]
    for degree in range(n + 1):
        ids = {}
        for length in range(degree + 1):
            for sites in combinations(range(n), length):
                for digits in product(range(1, p), repeat=length):
                    ids[tuple(zip(sites, digits))] = len(ids)
        basis = {}
        for x in negatives:
            row = local_evaluation(x, degree, ids)
            while row:
                pivot = row.bit_length()
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
            if 1 in basis:
                break
        if 1 not in basis:
            return degree
    raise AssertionError("the origin indicator always qualifies")


def quotient_degree(p, current, previous):
    """Minimize the largest coset-leader weight along a target-direction line."""
    n = len(current)
    span = {tuple(sum(coeff * row[j] for coeff, row in zip(coeffs, previous)) % p
                  for j in range(n))
            for coeffs in product(range(p), repeat=len(previous))}
    leaders = {}
    for beta in product(range(p), repeat=n):
        if beta in leaders:
            continue
        coset = [tuple((b + h) % p for b, h in zip(beta, shift)) for shift in span]
        weight = min(sum(x != 0 for x in point) for point in coset)
        for point in coset:
            leaders[point] = weight

    def max_weight(beta):
        return max(leaders[tuple((b + t*a) % p for b, a in zip(beta, current))]
                   for t in range(p))

    return min(max_weight(beta) for beta in leaders)


def check_distances():
    cases = [
        (3, [(1, 1, 1, 1, 1, 1), (1, 1, 1, 2, 2, 2), (1, 2, 0, 1, 2, 0)]),
        (5, [(1, 1, 1, 1, 1), (1, 2, 3, 4, 1), (3, 1, 2, 1, 4)]),
        (7, [(1, 1, 1, 1), (1, 2, 3, 4)]),
    ]
    for p, rows in cases:
        seen = []
        for current, row in enumerate(rows):
            previous = rows[:current]
            d = min(
                sum((value - sum(c * old[j] for c, old in zip(coeffs, previous))) % p != 0
                    for j, value in enumerate(row))
                for coeffs in product(range(p), repeat=current)
            )
            minimum = minimum_certificate_degree(p, rows, current)
            radius = quotient_degree(p, row, previous)
            assert minimum == radius, (p, previous, row, minimum, radius)
            assert d and 2 * minimum >= d
            seen.append((d, minimum))
        print(f"prime={p} (coset distance, exact degree), GF(2) ranks = orbit radii: {seen}")

    for p, n in [(3, 6), (5, 5), (7, 4)]:
        for support in range(n + 1):
            row = tuple(1 + j % (p - 1) if j < support else 0 for j in range(n))
            expected = support - support // p
            assert quotient_degree(p, row, []) == expected
            assert minimum_certificate_degree(p, [row], 0) == expected
    print("18 empty-history support sizes, closed formula = orbit radius = GF(2) rank minimum")


def toeplitz(seed, n, r):
    return [tuple(seed[n-1+i-j] for j in range(n)) for i in range(r)]


def test_seed_distribution():
    r, n = 2, 3
    for p in (5, 7):
        coefficients = list(product(range(p), repeat=r))[1:]
        histograms = [Counter() for _ in coefficients]
        for seed in product(range(p), repeat=r + n - 1):
            rows = toeplitz(seed, n, r)
            columns = list(zip(*rows))
            for c, counts in zip(coefficients, histograms):
                counts[tuple(dot(c, column) % p for column in columns)] += 1
        assert all(len(h) == p**n and set(h.values()) == {p**(r-1)} for h in histograms)
        print(f"prime={p} all {p**(r+n-1)} seeds, {len(coefficients)} uniform combinations")


def packed_product(seed, digits, rows):
    # Choose the radix to forbid carries anywhere in the full convolution.
    n = len(digits)
    shift = max(1, (n * max(seed) * max(digits)).bit_length())
    left = sum(value << (shift * i) for i, value in enumerate(seed))
    right = sum(value << (shift * i) for i, value in enumerate(digits))
    full = left * right
    mask = (1 << shift) - 1
    return [(full >> (shift * (n - 1 + i))) & mask for i in range(rows)]


def check_packed_products():
    rng = Random(261128)
    cases = 0
    for p in (5, 7):
        for n, r in [(1, 1), (2, 3), (7, 4), (17, 11), (53, 16)]:
            for _ in range(20):
                seed = [rng.randrange(p) for _ in range(r + n - 1)]
                a = toeplitz(seed, n, r)
                for modulus in (p, p*p):
                    digits = [rng.randrange(modulus) for _ in range(n)]
                    direct = [dot(row, digits) for row in a]
                    packed = packed_product(seed, digits, r)
                    assert direct == packed
                    assert [v % modulus for v in direct] == [v % modulus for v in packed]
                    cases += 1
                z = [rng.randrange(p) for _ in range(n)]
                lifted = packed_product(seed, [p * t for t in z], r)
                assert all(h % p == 0 and (h // p) % p == dot(row, z) % p
                           for row, h in zip(a, lifted))
    print(f"{cases} Kronecker integer products at both moduli and 200 high-carry lifts")


def test_shared_advice():
    # The two ternary rows span a distance-three code. At k=2, D=1 the
    # conditional success on binary syndrome histories must be exactly 1/4.
    p = 3
    rows = [(1, 1, 1, 1, 1, 1), (1, 1, 1, 2, 2, 2)]
    points = [(x, tuple(dot(row, x) % p for row in rows))
              for x in product(range(p), repeat=6)]
    assert min(sum((u * a + v * b) % p != 0 for a, b in zip(*rows))
               for u, v in product(range(p), repeat=2) if u or v) == 3
    binary = [(x, y) for x, y in points if all(t < 2 for t in y)]
    assert len(binary) == 4 * p**4

    for advice in range(24):
        def predictions(x, y):
            first = (advice + x[advice % 6]) % p
            second_site = (advice + y[0] + 1) % 6
            second = ((advice // 2) * x[second_site] + y[0]) % p
            return first, second

        correct_zero_tests = sum(all((actual == 0) == (guess == 0)
                                     for actual, guess in zip(y, predictions(x, y)))
                                 for x, y in binary)
        correct_full_outputs = sum(y == predictions(x, y) for x, y in points)
        assert correct_zero_tests * 4 == len(binary)
        assert correct_full_outputs * p**2 == len(points)
    print("24 history-dependent probe rules: zero tests succeed on 1/4, "
          "full ternary predictions on 1/9, of the chosen distribution")


def proper_cnf(pins, labels):
    """Truth-table realization on two three-site banks with two annotated rows."""
    # The first three names are false anchors, fixed by allowing just (0,0,0).
    clauses = [tuple(-v if bit else v for v, bit in zip((1, 2, 3), bits))
               for bits in list(product((0, 1), repeat=3))[1:]]
    top = 3

    def fresh():
        nonlocal top
        top += 1
        return top

    def require(*lits):
        assert len(set(map(abs, lits))) == len(lits)
        if len(lits) == 4:
            bridge = fresh()
            clauses.extend([(*lits[:2], bridge), (-bridge, *lits[2:])])
        else:
            clauses.append(lits + (1, 2)[:3-len(lits)])

    bank_bits = [[fresh() for _ in range(3)] for _ in range(2)]
    flags = [[fresh() for _ in range(2)] for _ in range(2)]
    claims = [fresh(), fresh()]
    for i, (p, seed) in enumerate([(5, (1, 4, 1, 2)), (7, (2, 5, 2, 3))]):
        for var, bit in zip(bank_bits[i], pins[i]):
            require(var if bit else -var)
        for row_id, row in enumerate(toeplitz(seed, 3, 2)):
            for values in product((0, 1), repeat=3):
                # The real data representative is p times its small digit.
                ok = (p * dot(row, values)) % (p*p) == 0
                forbidden = tuple(-v if x else v for v, x in zip(bank_bits[i], values))
                flag = flags[i][row_id]
                require(*forbidden, flag if ok else -flag)
    for j, wanted in enumerate(labels):
        a, b = flags[0][j], flags[1][j]
        c = claims[j]
        require(-a, -b, c)
        require(a, -c)
        require(b, -c)
        require(c if wanted else -c)
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in clauses)
    return (f"p cnf {top} {len(clauses)}\n" +
            "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)).encode("ascii")


def check_cnf():
    cadical = which("cadical")
    if cadical is None:
        prefix = check_output(["lean", "--print-prefix"], text=True).strip()
        cadical = Path(prefix) / "bin" / "cadical"
    census = Counter()
    for data in product((0, 1), repeat=6):
        banks = [data[:3], data[3:]]
        # Spell out both Toeplitz matrices separately from the CNF constructor.
        u, v, w = banks[0]
        s, t, z = banks[1]
        a = ((u + 4*v + w) % 5, (2*u + v + 4*w) % 5)
        b = ((2*s + 5*t + 2*z) % 7, (3*s + 2*t + 5*z) % 7)
        answers = tuple(not (x or y) for x, y in zip(a, b))
        for labels in product((0, 1), repeat=2):
            expected = 10 if labels == answers else 20
            outcome = run([cadical, "-q"], input=proper_cnf(banks, labels),
                          capture_output=True, check=False)
            assert outcome.returncode == expected, (data, labels, outcome.stderr)
            census[outcome.returncode] += 1
    assert census == {10: 64, 20: 192}
    print(f"{sum(census.values())} proper 3-CNF verdicts, 64 satisfiable and 192 unsatisfiable")


if __name__ == "__main__":
    check_distances()
    test_seed_distribution()
    check_packed_products()
    test_shared_advice()
    check_cnf()
