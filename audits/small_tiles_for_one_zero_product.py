"""Check optimal binary space covers, exact product tests and rectangle capacities."""

from packed_and_chart_averages import subspaces


IRREDUCIBLE = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 283}


def field_mul(a, b, degree):
    result = 0
    for _ in range(degree):
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & (1 << degree):
            a ^= IRREDUCIBLE[degree]
    return result


def cover(d, h):
    if d == h:
        return [set(range(1 << h))]
    r = d - h
    if r >= h:
        graphs = [{x | (field_mul(a, x, r) << h) for x in range(1 << h)}
                  for a in range(1 << r)]
        return graphs + [{y << h for y in block} for block in cover(r, h)]
    quotient = cover(2*r, r)
    kernel_dimension = h-r
    return [{(y << kernel_dimension) | z for y in block for z in range(1 << kernel_dimension)}
            for block in quotient]


def validate_covers():
    checked = 0
    for d in range(1, 10):
        for h in range(1, d+1):
            blocks = cover(d, h)
            assert len(blocks) == ((1 << d)+(1 << h)-3)//((1 << h)-1)
            assert set.union(*blocks) == set(range(1 << d))
            for block in blocks:
                assert len(block) == 1 << h and 0 in block
                # A basis taken greedily must generate exactly the reported set.
                generated = {0}
                for x in sorted(block):
                    if x not in generated:
                        generated.update([x ^ y for y in generated])
                assert generated == block
            checked += 1
    return checked


def validate_decisions(d):
    spaces = [sum(1 << v for v in block) for block in subspaces(d)]
    checked = 0
    for h in range(1, d+1):
        tiles = [sum(1 << v for v in block) for block in cover(d, h)]
        for kernel in spaces:
            for image in spaces:
                target = all(not ((image & tile) & ~(kernel & tile)) for tile in tiles)
                assert target == (not (image & ~kernel))
                checked += 1
    return checked


def max_rectangle(d):
    side = 1 << d
    rows = [sum(1 << y for y in range(side) if (x & y).bit_count() % 2) for x in range(side)]
    possible = [(1 << side)-1]
    best = 0
    for mask in range(1, 1 << side):
        lowest = mask & -mask
        cols = possible[mask ^ lowest] & rows[lowest.bit_length()-1]
        possible.append(cols)
        best = max(best, mask.bit_count()*cols.bit_count())
    assert best == 1 << (d-1)
    return best


def reversed_polarity(d):
    spaces = sorted([sum(1 << v for v in block) for block in subspaces(d)], key=int.bit_count)
    left = [sum(1 << j for j, w in enumerate(spaces) if not (w & ~t)) for t in spaces]
    right = [sum(1 << j for j, w in enumerate(spaces) if not (s & ~w)) for s in spaces]
    for i, kernel in enumerate(spaces):
        for j, image in enumerate(spaces):
            exists_witness = bool(left[i] & right[j])
            assert exists_witness == (not (image & ~kernel))
            if i <= j:
                assert exists_witness == (i == j)
    return len(spaces)


if __name__ == '__main__':
    print('verified covering parameters through dimension 9:', validate_covers())
    print('kernel/image decisions through dimension 5:', sum(validate_decisions(d) for d in range(1, 6)))
    print('largest monochromatic-1 rectangles in dimensions 1..4:', [max_rectangle(d) for d in range(1, 5)])
    print('reversed-test inner dimensions through d=5:', [reversed_polarity(d) for d in range(1, 6)])
