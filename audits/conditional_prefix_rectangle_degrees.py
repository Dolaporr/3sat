"""Test signed prefix and Walsh edits, conditional histories, and native answers."""

from itertools import product
from math import prod
from random import Random


PRIMES = (5, 7)


def half_intervals(side):
    """Construct the order and half-intervals by bisecting grid edges."""
    intervals = {}
    pending = [(0, side, 0)]
    while pending:
        left, right, depth = pending.pop()
        if right - left == 1:
            continue
        center = (left + right) // 2
        intervals[center] = (left, center - left, depth)
        pending.extend([(left, center, depth + 1), (center, right, depth + 1)])
    return intervals


def flat_index(point, side):
    index = 0
    for coordinate in point:
        index = index * side + coordinate - 1
    return index


def all_prefixes(site_values, side, dimension):
    """Axis sweeps on the integer array; no modular or corner simplification."""
    table = site_values.copy()
    stride = 1
    for _ in range(dimension):
        for address in range(len(table)):
            if address // stride % side:
                table[address] += table[address - stride]
        stride *= side
    return table


def signed_moves(endpoint, intervals, side):
    halves = [intervals[c][1] for c in endpoint]
    lowers = [range(c - h + 1, c + 1) for c, h in zip(endpoint, halves)]
    for lower in product(*lowers):
        move = []
        for upper in product((0, 1), repeat=len(endpoint)):
            point = tuple(a + direction * h for a, direction, h in zip(lower, upper, halves))
            move.append((flat_index(point, side), (-1) ** sum(upper)))
        yield move


def evaluate_moves(moves, chosen, side, dimension):
    sites = [0] * (side**dimension)
    for index in chosen:
        for site, sign in moves[index]:
            sites[site] += sign
    return all_prefixes(sites, side, dimension)


def replay(side, dimension):
    intervals = half_intervals(side)
    endpoints = list(product(range(1, side), repeat=dimension))
    endpoints.sort(key=lambda point: (sum(intervals[x][2] for x in point), point))
    previous = []
    totals = {p: [0, 0, 0] for p in PRIMES}
    moves_seen = 0

    for endpoint in endpoints:
        current = flat_index(endpoint, side)
        moves = list(signed_moves(endpoint, intervals, side))
        corners = [site for move in moves for site, _ in move]
        assert len(corners) == len(set(corners)) == len(moves) * 2**dimension
        moves_seen += len(moves)
        for index in range(len(moves)):
            table = evaluate_moves(moves, [index], side, dimension)
            assert table[current] == 1
            assert all(table[at] == 0 for at in previous)

        for p in PRIMES:
            packets = len(moves) // p
            masks = {0, (1 << packets) - 1, (1 << min(p, packets)) - 1}
            if packets:
                masks.add(1)
            for mask in masks:
                chosen = [i for i in range(p * packets) if (mask >> (i // p)) & 1]
                table = evaluate_moves(moves, chosen, side, dimension)
                assert table[current] % p == 0
                assert (table[current] % (p * p) == 0) == (mask.bit_count() % p == 0)
                assert all(table[at] == 0 for at in previous)
            totals[p][0] += packets
            totals[p][1] += (packets + 1) // 2
            totals[p][2] += len(masks)
        previous.append(current)

    d = side.bit_length() - 1
    assert moves_seen == (side * d // 2) ** dimension
    for p in PRIMES:
        counts = totals[p]
        # Independently count by depth multiplicity rather than by endpoints.
        expected = [0, 0]
        for depths in product(range(d), repeat=dimension):
            count = 2 ** sum(depths)
            block_size = prod(side >> (depth + 1) for depth in depths)
            packets = block_size // p
            expected[0] += count * packets
            expected[1] += count * ((packets + 1) // 2)
        assert expected == counts[:2]
        print(f"side={side} axes={dimension} prime={p} cuts={len(previous)} "
              f"moves={moves_seen} packets={counts[0]} degree_sum_bound={counts[1]} "
              f"mask_replays={counts[2]}")


def test_annotated_answers():
    rng = Random(20261128)
    checks = 0
    for side, dimension in [(8, 2), (4, 3)]:
        points = list(product(range(1, side + 1), repeat=dimension))
        cuts = list(product(range(1, side), repeat=dimension))
        for _ in range(16):
            banks = [[rng.randrange(2) - rng.randrange(2) for _ in points] for _ in PRIMES]
            tables = [all_prefixes(values, side, dimension) for values in banks]
            claims = []
            for cut in cuts:
                prefix = [i for i, point in enumerate(points) if all(x <= y for x, y in zip(point, cut))]
                residues = [sum(bank[i] for i in prefix) % (p*p) for bank, p in zip(banks, PRIMES)]
                claims.append(not any(residues))
                assert all(table[flat_index(cut, side)] % (p*p) == residue
                           for table, p, residue in zip(tables, PRIMES, residues))
                checks += 1
            from_tables = [all(table[flat_index(cut, side)] % (p*p) == 0
                               for table, p in zip(tables, PRIMES)) for cut in cuts]
            assert claims == from_tables
            index = rng.randrange(len(claims))
            claims[index] = not claims[index]
            assert claims != from_tables
    print(f"{checks} independently evaluated signed annotated answers")



def walsh(values):
    result = values.copy()
    step = 1
    while step < len(result):
        for base in range(0, len(result), 2 * step):
            for lo in range(base, base + step):
                a, b = result[lo], result[lo + step]
                result[lo], result[lo + step] = a + b, a - b
        step *= 2
    return result


def replay_walsh(dimension):
    size = 2 ** dimension
    rows = sorted(range(size), key=lambda mask: (mask.bit_count(), mask))
    signs = [[(-1) ** (s & x).bit_count() for x in range(size)] for s in range(size)]
    past = []
    faces_seen = 0
    totals = {p: [0, 0] for p in PRIMES}
    for row in rows:
        faces = {}
        for v in range(size):
            faces.setdefault(v & ~row, []).append(v)
        pieces = list(faces.values())
        faces_seen += len(pieces)
        for face in pieces:
            def change(s):
                return sum(signs[row][v] * signs[s][v] for v in face)

            assert change(row) == 2 ** row.bit_count()
            assert all(change(s) == 0 for s in past)
        for p in PRIMES:
            packets = len(pieces) // p
            totals[p][0] += packets
            totals[p][1] += (packets + 1) // 2
            for mask in {0, (1 << packets) - 1, (1 << min(p, packets)) - 1,
                         1 if packets else 0}:
                edits = [0] * size
                for j, face in enumerate(pieces[:p * packets]):
                    if mask & (1 << (j // p)):
                        for v in face:
                            edits[v] = signs[row][v]
                observed = walsh(edits)
                assert all(observed[s] == 0 for s in past)
                assert observed[row] % p == 0
                assert (observed[row] % (p*p) == 0) == (mask.bit_count() % p == 0)
        past.append(row)
    assert faces_seen == 3 ** dimension
    rng = Random(4729 + dimension)
    for _ in range(30):
        sites = [rng.randrange(2) - rng.randrange(2) for _ in range(size)]
        direct = [sum(a * b for a, b in zip(sites, sign_row)) for sign_row in signs]
        assert walsh(sites) == direct
        assert walsh(direct) == [size * value for value in sites]
        for p in PRIMES:
            assert all(t % (p*p) == 0 for t in direct) == all(v == 0 for v in sites)
    for p, (packets, degree_bound) in totals.items():
        print(f"Walsh axes={dimension} prime={p} cuts={size} faces={faces_seen} "
              f"packets={packets} degree_sum_bound={degree_bound}")


def test_binary_degree(max_bits=10):
    """Reject small-degree certificates by binary row span on the wrong fibers."""
    cases = 0
    for p in PRIMES:
        for n in range(1, max_bits + 1):
            d = (n - 1) // 2
            monomials = [u for u in range(1 << n) if u.bit_count() <= d]
            basis = {}
            for mask in range(1 << n):
                if mask.bit_count() % p == 0:
                    continue
                row = sum(1 << j for j, u in enumerate(monomials) if u & mask == u)
                while row:
                    lead = row.bit_length()
                    if lead not in basis:
                        basis[lead] = row
                        break
                    row ^= basis[lead]
            # At the origin only the constant monomial evaluates to one.
            # If that evaluation row is spanned, zero on all wrong points
            # forces zero at the origin as well.
            assert basis.get(1) == 1
            cases += 1
    print(f"{cases} GF(2) certificate lower bounds checked by row span")


if __name__ == "__main__":
    for shape in [(8, 2), (16, 2), (8, 3)]:
        replay(*shape)
    for dimension in [4, 6, 8]:
        replay_walsh(dimension)
    test_annotated_answers()
    test_binary_degree()
