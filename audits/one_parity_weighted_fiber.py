"""Independent finite checks for the single-parity lifted zero-sum threshold."""

from itertools import product
from math import comb
from random import Random


def residue_weight(point, p, q):
    power = 1
    while power * p < q and all(v % (p * power) == 0 for v in point):
        power *= p
    return power


def detector_tables(points, p, q):
    sums = [(0, 0)]
    weights = [0]
    for a, b in points:
        sums += [(x + a, y + b) for x, y in sums]
        w = residue_weight((a, b), p, q)
        weights += [v + w for v in weights]
    for coordinate in (0, 1):
        table = []
        for pair in sums:
            x, y = pair[coordinate], pair[1-coordinate]
            expected = x // q % p if x % q == y % q == 0 else 0
            a = comb(x + q - 1, 2*q-1) % p
            b = comb(y + q - 1, q-1) % p
            assert a*b % p == expected
            table.append(expected)
        for i in range(len(points)):
            for m in range(len(table)):
                if m & (1 << i):
                    table[m] = (table[m] - table[m ^ (1 << i)]) % p
        assert all(weights[m] <= 3*q-2 or c == 0 for m, c in enumerate(table))


def rank_of_restriction(masks, monomials, p):
    """Rank modulo p of the evaluation matrix outside a given low fiber."""
    pivots = {}
    n = len(monomials)
    for mask in masks:
        row = [int(mask & term == term) for term in monomials]
        for j in range(n):
            c = row[j]
            if not c:
                continue
            if j in pivots:
                v = pivots[j]
                row = [(x-c*y) % p for x, y in zip(row, v)]
            else:
                inv = pow(c, -1, p)
                pivots[j] = [(x*inv) % p for x in row]
                break
        if len(pivots) == n:
            break
    return len(pivots)


def check_fibers(points, p, q):
    """Vary every coefficient of a candidate low-degree section by rank testing."""
    points = [(u % (p*q), v % (p*q)) for u, v in points]
    totals = [(0, 0)]
    weights = [0]
    for a, b in points:
        totals += [((x+a) % (p*q), (y+b) % (p*q)) for x, y in totals]
        w = residue_weight((a, b), p, q)
        weights += [v+w for v in weights]
    for a, b in totals:
        assert a % q or b % q or (a, b) == (0, 0)
    low = [(a % q, b % q) for a, b in totals]
    monomials = [j for j, degree in enumerate(weights) if 2*degree < len(points)]
    for target in set(low):
        outside = [j for j, value in enumerate(low) if value != target]
        assert rank_of_restriction(outside, monomials, p) == len(monomials)
    return len(set(low))


def check_filler(p, q):
    """Test the worst count of smaller weights at each allowed scale."""
    scales = []
    h = p
    while h < q:
        scales.append(h)
        h *= p
    tests = 0
    for d in range(q-q//p, q-1):
        # Assume only the minimal d+1 exterior positions and saturate every
        # upper bound for counts of positions divisible by the larger scales.
        outside = [1] * (d+1)
        for h in scales:
            count = min(len(outside), 4*(q//h)-4)
            outside[:count] = [h] * count
        reached = 0
        for w in sorted(outside):
            assert w <= reached+1
            reached += w
        assert reached >= d+1
        tests += 1
    return tests


def zero_parity_lifts(weights, p, q):
    """Reachability of all selected high sums, separated by their exact parity."""
    modulus = p*q
    states = {(0, 0, 0)}
    for tag, x, y in weights:
        shifted = {(t ^ tag, (a+x) % modulus, (b+y) % modulus) for t, a, b in states}
        if any(not t and not a % q and not b % q and (a or b)
               for t, a, b in shifted):
            return True
        states.update(shifted)
    return False


def main():
    rng = Random(751)
    fibers = 0
    det = 0
    for p, q in [(5,5),(7,7),(5,25),(7,49),(5,125)]:
        for n in (4,5,6,7):
            points = []
            # Stay on a low-sum-safe box, including repeated and opposite
            # vectors. When q>p, mix at least two valuations.
            scale = q//p
            pool = [(1,0),(-1,0),(0,1),(0,-1),(scale,0),(-scale,0),
                    (0,scale),(0,-scale)]
            while len(points) < n:
                v = rng.choice(pool)
                if all(sum(max(0,sgn*x[j]) for x in points+[v]) < q
                       for j, sgn in product((0,1),(-1,1))):
                    points.append(v)
            fibers += check_fibers(points,p,q)
            detector_tables([(u % (p*q),v % (p*q)) for u,v in points], p, q)
            det += 1
        assert check_filler(p,q) == max(0, q//p-1)
        # The sharp list has global parity and no lift. At the next position
        # every tag and each of these independent directions give a lift.
        extremal = [(1,x,0) for x in (1,-1) for _ in range(2*q-1)]
        extremal += [(1,0,y) for y in (1,-1) for _ in range(q-1)]
        if q <= 25:
            assert not zero_parity_lifts(extremal, p, q)
            for tag,(x,y) in product((0,1),((1,0),(-1,0),(0,1),(1,1))):
                assert zero_parity_lifts(extremal+[(tag,x,y)],p,q)
    for q in (625,3125):
        check_filler(5,q)
    print(f"{fibers} full-rank low-fiber restrictions; {det} pairs of carry tables")
    print("Sharp lists and extensions at 5, 7 and 25; filler counts through 3125")


if __name__ == "__main__":
    main()
