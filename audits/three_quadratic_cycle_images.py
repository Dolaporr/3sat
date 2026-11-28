"""Exhaust degree-two four-bit insertion polynomials and check the chosen cover."""

from itertools import product


def path_covered(word, length):
    return all((word >> i) & 3 for i in range(length - 1))


def insert(word, gap, bit):
    place = 1 << (gap + 1)
    return word % place + bit * place + 2 * place * (word // place)


def monomial_table(support):
    return sum(1 << word for word in range(16) if word & support == support)


def polynomial_tables():
    tables = [(0, 0)]
    for support in range(16):
        degree = support.bit_count()
        if degree > 2:
            continue
        monomial = monomial_table(support)
        tables += [(truth ^ monomial, max(d, degree)) for truth, d in tables]
    return tables


def preserving(gap, tables):
    valid = []
    for truth, degree in tables:
        images = [insert(x, gap, truth >> x & 1) for x in range(16)]
        if all(path_covered(y, 5) == path_covered(x, 4) for x, y in enumerate(images)):
            valid.append((truth, degree, sum(1 << y for y in images)))
    return valid


def main():
    rows = polynomial_tables()
    assert len({t for t, _ in rows}) == 1 << 11
    eligible = [preserving(g, rows) for g in range(3)]
    assert [len(r) for r in eligible] == [16, 64, 16]
    counts = [0, 0, 0]
    covering_tables = set()
    for left, middle, right in product(*eligible):
        if left[2] | middle[2] | right[2] != (1 << 32) - 1:
            continue
        counts[max(left[1], middle[1], right[1])] += 1
        covering_tables.add((left[0], middle[0], right[0]))
    assert counts == [0, 0, 14]
    assert (28512, 15420, 53235) in covering_tables
    print("2048 degree-at-most-two rules; 16, 64, 16 eligible; 14 covering triples")


if __name__ == "__main__":
    main()
