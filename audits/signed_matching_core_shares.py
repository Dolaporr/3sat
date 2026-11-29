"""Small exact tests of the two signed perfect matchings carrying a 3-SAT core."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path
from random import Random
from shutil import which

from core_sensitive_composite_file import solver


def cycles(successor):
    groups = []
    unseen = set(range(len(successor)))
    while unseen:
        i = min(unseen)
        group = []
        while i in unseen:
            unseen.remove(i)
            group.append(i)
            i = successor[i]
        groups.append(group)
    return groups


def boundary(successor, bits):
    return sum((((bits >> i) ^ (bits >> j)) & 1) << i for i, j in enumerate(successor))


def good_occurrences(size, bits):
    return all(bits & (7 << i) for i in range(0, size, 3))


def core_bits(clauses):
    literals = [l for clause in clauses for l in clause]
    by_name = {}
    for i, literal in enumerate(literals):
        by_name.setdefault(abs(literal), []).append(i)
    successor = [0] * len(literals)
    for group in by_name.values():
        for i, j in zip(group, group[1:] + group[:1]):
            successor[i] = j
    polarity = sum((l < 0) << i for i, l in enumerate(literals))
    return tuple(successor), boundary(successor, polarity)


def split(successor, signs, sigma, alpha):
    tau = [0] * len(sigma)
    beta = 0
    for i, j in enumerate(sigma):
        tau[j] = successor[i]
        beta |= (((signs ^ alpha) >> i) & 1) << j
    return tuple(tau), beta


def xor_clauses(a, b, s):
    clauses = []
    for values in product((0, 1), repeat=3):
        if sum(values) % 2:
            clauses.append(tuple(-n if v else n for n, v in zip((a, b, s), values)))
    return clauses


def render(sigma, alpha, tau, beta, word_bytes=8):
    """One 0/1 ASCII digit pins each sign. All bank records are word-aligned."""
    m = len(sigma)
    rows = []
    def row(triple, sign_field=False):
        rows.append((triple, sign_field))
    for bits in range(1, 8):
        row(tuple(-i if bits & (1 << (i-1)) else i for i in range(1, 4)))
    row((4, 1, 2))
    for i in range(0, m, 3):
        row((5+i, 6+i, 7+i))
    top = 10 * (4*m) + 1
    for i in range(5, top+1):
        row((i, 4, 1))
    for side, (perm, mask) in enumerate(((sigma, alpha), (tau, beta))):
        for i, j in enumerate(perm):
            a, b = (5+i, 5+m+j) if side == 0 else (5+m+i, 5+j)
            flag = 10 * (1+2*m+side*m+i)
            for triple in xor_clauses(a, b, flag+1):
                row(triple)
            row((flag, flag+1, 1))
            row((-flag, -flag-1, 1))
            row((flag + ((mask >> i) & 1), 1, 2), True)
    result = bytearray(f'p cnf {top} {len(rows)}\n', 'ascii')
    positions = []
    width = len(str(top))+1
    for triple, sign_field in rows:
        result.extend(b' ' * (-len(result) % word_bytes))
        if sign_field:
            positions.append(len(result)+width-1)
        result.extend((' '.join(str(n).rjust(width) for n in triple)+' 0\n').encode())
    return bytes(result), positions


def audit_masks():
    # For every signed three-point source, enumerate all possible first shares.
    perms = list(permutations(range(3)))
    for successor in perms:
        for signs in range(8):
            second = {split(successor, signs, sigma, alpha) for sigma in perms for alpha in range(8)}
            assert len(second) == factorial(3) * 8
    # Count consistent edge signings vs the independent incidence-polarity model.
    for successor in permutations(range(6)):
        allowed = {boundary(successor, x) for x in range(64) if good_occurrences(6, x)}
        polarity_count = sum(boundary(successor, p) in allowed for p in range(64))
        assert polarity_count == len(allowed) * (1 << len(cycles(successor)))
    # One repeated scope with all eight independently signed rows. Count the SAT
    # signings directly by dynamic programming on the set of forbidden triples.
    freq = Counter({0: 1})
    for _ in range(8):
        out = Counter()
        for mask, count in freq.items():
            for i in range(8):
                out[mask | 1 << i] += count
        freq = out
    assert freq[255] == factorial(8)
    assert sum(freq.values()) == 8**8


def audit_physical():
    rng = Random(47621)
    cadical = which('cadical') or next(iter(sorted((Path.home()/'.elan/toolchains').glob('*/bin/cadical'))), None)
    repeated_scope = [tuple(-j if pattern & (1 << (j-1)) else j for j in range(1, 4)) for pattern in range(8)]
    cores = [[(1, -2, 3)], [(1, -2, 3), (2, -3, 4)], repeated_scope, repeated_scope[:-1]]
    count = flips = 0
    for clauses in cores:
        successor, signs = core_bits(clauses)
        m = len(successor)
        names = max(abs(l) for c in clauses for l in c)
        sat = any(all(any(bool(assignment & (1 << (abs(l)-1))) != (l < 0) for l in c) for c in clauses) for assignment in range(1 << names))
        for _ in range(3):
            sigma = rng.sample(range(m), k=m)
            alpha = rng.getrandbits(m)
            tau, beta = split(successor, signs, sigma, alpha)
            base, positions = render(sigma, alpha, tau, beta)
            assert solver(base, cadical) == sat
            assert len({pos // 8 for pos in positions}) == 2*m
            count += 1
            if sat:
                for pos in positions:
                    changed = bytearray(base)
                    assert changed[pos] in (48,49)
                    changed[pos] ^= 1
                    assert not solver(bytes(changed), cadical)
                    flips += 1
    return count, flips


def verify_planting():
    for size in [3, 6]:
        feasible = [x for x in range(1 << size) if good_occurrences(size, x)]
        sat_cases = 0
        inverse_sum = Fraction(0)
        update_count = Fraction(0)
        for perm in permutations(range(size)):
            histogram = Counter(boundary(perm, x) for x in feasible)
            sat_cases += len(histogram)
            inverse_sum += sum(Fraction(1, histogram[boundary(perm, x)]) for x in feasible)
            lengths = sorted(map(len, cycles(perm)))
            update_count += sum(length << (len(lengths)-j-1) for j,length in enumerate(lengths))
        assert inverse_sum == sat_cases
        expected_updates = sum(Fraction(sum(min(map(len,cycles(perm))) for perm in permutations(range(k))),
                                        factorial(k)) for k in range(1, size+1))
        assert update_count / factorial(size) == expected_updates


def mul8(a, b):
    result = 0
    while a:
        if a & 1:
            result ^= b
        b = (b << 1) ^ (11 if b & 4 else 0)
        a >>= 1
    return result


def verify_extensions():
    for base, delta in product(range(8), repeat=2):
        rows = [base ^ mul8(j, delta) for j in range(8)]
        assert (set(rows) == set(range(8))) == bool(delta)
    # Lift the variation in one old row of an overlapping two-clause source,
    # then introduce a second parameter in just one of the replicated rows.
    scopes = [(0,1,2), (1,2,3)]
    for seed in range(16):
        for d, new in product(range(8), repeat=2):
            rows = [(scopes[0], (seed & 7) ^ mul8(j, d)) for j in range(8)]
            first = rows.pop(0)
            rows.extend((first[0], first[1] ^ mul8(j, new)) for j in range(8))
            rows.append((scopes[1], seed >> 1))
            def assignment_ok(x):
                return all(any(((x >> variable) ^ (pattern >> lane)) & 1
                               for lane, variable in enumerate(scope)) for scope, pattern in rows)
            assert any(assignment_ok(x) for x in range(16)) == (d == new == 0)


def sample_reciprocal(size, runs, rng):
    starters = ((1 << size)-1) // 7
    estimates = []
    for _ in range(runs):
        witness = sum(rng.randrange(1, 8) << i for i in range(0, size, 3))
        perm = rng.sample(range(size), k=size)
        toggles = [sum(1 << i for i in cycle) for cycle in cycles(perm)]
        z = 0
        for j in range(1 << len(toggles)):
            if j:
                witness ^= toggles[(j & -j).bit_length()-1]
            z += (witness | (witness >> 1) | (witness >> 2)) & starters == starters
        assert z >= 1
        estimates.append(1/z)
    return sum(estimates)/runs


if __name__ == '__main__':
    audit_masks()
    verify_planting()
    verify_extensions()
    count, flips = audit_physical()
    print(f'48 complete share distributions, 720 polarity counts, {count} DIMACS files and {flips} one-bit rejections passed.')
    rng = Random(30853)
    for size in [24, 96, 384, 1536]:
        print(f'{size} occurrences, 1000 planted samples: mean reciprocal model count {sample_reciprocal(size, 1000, rng):.4f}')
