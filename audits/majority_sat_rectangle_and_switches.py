"""Check the rail predicates, Walsh matrices and active GIP slices directly."""

from collections import Counter
from itertools import combinations, permutations, product


DIRECTIONS = (1, 2, 3)


def order_three(y, m):
    result = 0
    for pos in range(0, m, 2):
        a = (y >> pos) & 1
        b = (y >> (pos + 1)) & 1
        result |= (b | ((a ^ b) << 1)) << pos
    return result


def majority(rails, core):
    return (rails & 1) + ((rails >> 1) & 1) + core >= 2


def offset(bits):
    value = 0
    for j, delta in enumerate(DIRECTIONS):
        if bits >> j & 1:
            value ^= delta
    return value


def check_predicates():
    states = 0
    for s, base, g, switches in product(range(2), range(4), range(8), range(8)):
        fixed = base ^ offset(switches)
        rails = fixed ^ offset(g)
        actual = majority(rails, s)
        a, b = rails & 1, rails >> 1
        enabled = any((not e or s) and (a or b) and (a or e) and (b or e)
                      for e in (False, True))
        assert actual == enabled
        if a != b:
            assert actual == s
        pivotal = [d for d in DIRECTIONS if majority(rails ^ d, s) != actual]
        assert pivotal
        for j, d in enumerate(DIRECTIONS):
            # Fix only the other two independent GIP blocks.
            zero = g & ~(1 << j)
            one = zero | (1 << j)
            lo = majority(fixed ^ offset(zero), s)
            hi = majority(fixed ^ offset(one), s)
            assert (lo != hi) == (d in pivotal)
            assert majority(base ^ offset(g) ^ offset(switches ^ (1 << j)), s) == (
                actual ^ (d in pivotal))
        states += 1
    return states


def bilinear_table(m):
    n = 1 << m
    images = [order_three(y, m) for y in range(n)]
    assert len(set(images)) == len({y ^ images[y] for y in range(n)}) == n
    assert all(order_three(order_three(jy, m), m) == y for y, jy in enumerate(images))
    rows = [[((x & y).bit_count() & 1) | (((x & jy).bit_count() & 1) << 1)
             for y, jy in enumerate(images)] for x in range(n)]
    for y in range(1, n):
        assert Counter(row[y] for row in rows) == {i: n // 4 for i in range(4)}
    for direction in DIRECTIONS:
        signs = [sum(1 << y for y, z in enumerate(row)
                     if (z & direction).bit_count() & 1) for row in rows]
        for i in range(n):
            for j in range(i):
                assert (signs[i] ^ signs[j]).bit_count() == n // 2
    return rows


def largest_rectangle_missing(rows, forbidden):
    # For each possible row set, use the largest compatible column set.
    n = len(rows)
    all_columns = (1 << n) - 1
    allowed = [sum(1 << y for y, value in enumerate(row) if value != forbidden)
               for row in rows]
    columns = [all_columns] * (1 << n)
    best = 0
    for chosen in range(1, 1 << n):
        low = chosen & -chosen
        cols = columns[chosen ^ low] & allowed[low.bit_length() - 1]
        columns[chosen] = cols
        best = max(best, chosen.bit_count() * cols.bit_count())
    assert best <= 9 * n
    return best


def toy_wiring():
    # The complete 6-vertex walk with a loop at each vertex has every
    # ordered triple of distinct vertices exactly once before coloring.
    vertices = set(range(6))
    lanes = []
    used = []
    for triple in permutations(range(6), 3):
        which = next((i for i, seen in enumerate(used) if seen.isdisjoint(triple)),
                     len(used))
        if which == len(used):
            used.append(set())
            lanes.append([])
        lanes[which].append(triple)
        used[which].update(triple)
    for lane, seen in zip(lanes, used):
        missing = sorted(vertices - seen)
        for start in range(0, len(missing), 3):
            lane.append(tuple(missing[start:start + 3]))
        assert len(lane) == 2 and set(lane[0]).isdisjoint(lane[1])
        assert set(lane[0]) | set(lane[1]) == vertices
    cuts = 0
    for a in combinations(range(6), 2):
        for b in combinations(sorted(vertices.difference(a)), 2):
            c = vertices.difference(a, b)
            crossing = sum(not set(triple).isdisjoint(a) and not set(triple).isdisjoint(b)
                           and not set(triple).isdisjoint(c)
                           for lane in lanes for triple in lane)
            assert crossing >= 6 * 2**3
            cuts += 1
    assert 12 * 19**64 < 20**64 and (16**64)**2 >= 48 * 162
    return cuts


def main():
    print(f"{check_predicates()} rail, core, GIP and switch combinations")
    print(f"{toy_wiring()} balanced cuts on the six-vertex toy wiring")
    for m in (2, 4, 6):
        rows = bilinear_table(m)
        messages = f"m={m}: three orthogonal Walsh matrices"
        if m <= 4:
            maxima = [largest_rectangle_missing(rows, f) for f in range(4)]
            messages += f", largest rectangles omitting each rail value {maxima}"
        print(messages)


if __name__ == "__main__":
    main()
