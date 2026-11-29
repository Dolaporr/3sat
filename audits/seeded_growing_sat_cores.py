"""Finite checks of the trace-weighted Reed-Solomon masking construction.

Elements of F16 use the basis (1,beta) over F4 with beta^2=beta+alpha.
An element of F4 has bits giving its coordinates on (1,alpha), alpha^2=alpha+1.
"""
from itertools import combinations, product


def times4(a, b):
    polynomial = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return polynomial ^ (7 if polynomial & 4 else 0)


def times16(a, b):
    x, y = a & 3, a >> 2
    u, v = b & 3, b >> 2
    cross = times4(y, v)
    lo = times4(x, u) ^ times4(2, cross)
    hi = times4(x, v) ^ times4(y, u) ^ cross
    return lo | (hi << 2)


MUL = [[times16(a, b) for b in range(16)] for a in range(16)]


def trace(value):
    square = MUL[value][value]
    return value ^ MUL[square][square]


def evaluate(coefficients, a):
    value = 0
    for coeff in reversed(coefficients):
        value = MUL[value][a] ^ coeff
    return value


def mask_checks():
    assert all(trace(a) in range(4) for a in range(16))
    assert all(len(set(MUL[a])) == 16 for a in range(1, 16))
    seeds = list(product(range(16), repeat=2))
    rows = [tuple(evaluate(seed, a) for a in range(16)) for seed in seeds]
    for a, b in combinations(range(16), 2):
        assert len({(row[a], row[b]) for row in rows}) == 16**2
    for left in rows:
        for right in rows:
            plain = weighted = chosen = 0
            for i, (u, v) in enumerate(zip(left, right)):
                pair = trace(MUL[u][v])
                plain ^= pair
                weighted ^= times4(2 if i < 2 else 1, pair)
                if i < 2:
                    chosen ^= pair
            assert plain == 0 and weighted == times4(3, chosen)
    # The full F4-valued form is nondegenerate on the independent seed symbols.
    for idx, left in enumerate(rows):
        possible = {times4(3, trace(MUL[left[0]][r[0]] ^ MUL[left[1]][r[1]]))
                    for r in rows}
        assert possible == ({0} if idx == 0 else set(range(4)))
    return len(rows)**2


def formula_with_signs(core, z, m):
    # The positive occurrence of variable 2 in every marker is available
    # for a satisfying assignment. Variable 2 never occurs in the core.
    markers = [('-' if (z >> i) & 1 else ' ') + '1 2 3 0\n' for i in range(m)]
    clauses = [' '.join(map(str, clause)) + ' 0\n' for clause in core]
    return ('p cnf ' + str(m) + ' ' + str(m + len(core)) + '\n'
            + ''.join(markers + clauses)).encode()


def check_from_file(raw):
    header, _, data = raw.partition(b'\n')
    _, _, m, q = header.split()
    m, q = int(m), int(q)
    records = data.splitlines()
    assert len(records) == q
    stride = len(b' 1 2 3 0\n')
    def value(v):
        return data[(v - 1) * stride] == ord('-')
    return all(any(value(abs(lit)) == (lit > 0) for lit in map(int, row.split()[:-1]))
               for row in records)


def file_checks():
    # All 256 subsets of the eight clauses forbidding one core assignment each.
    universe = list(product((4, -4), (5, -5), (6, -6)))
    count = 0
    for mask in range(256):
        core = [c for i, c in enumerate(universe) if (mask >> i) & 1]
        witnessed = False
        for z in range(64):
            verdict = check_from_file(formula_with_signs(core, z, 6))
            if verdict:
                witnessed = True
                assert all(any(bool(z & (1 << (abs(v)-1))) == (v > 0) for v in c)
                           for c in core)
            count += 1
        assert witnessed == (mask != 255)
    return count


if __name__ == '__main__':
    print(mask_checks(), 'polynomial-seed pairs and all 120 two-coordinate projections passed')
    print(file_checks(), 'actual DIMACS files checked through their sign fields')
