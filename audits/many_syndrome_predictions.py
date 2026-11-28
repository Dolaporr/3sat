"""Enumerate the triangular error distributions and a sharp systematic example."""

from collections import Counter
from itertools import combinations, product
from math import comb


def dot(left, right, p):
    return sum(a*b for a, b in zip(left, right)) % p


def check_matrix(tags, p, copies):
    """The code has systematic columns and repeated columns for the hidden tags."""
    rows = len(tags)
    distance = rows + copies * len(tags[0])
    for c in product(range(p), repeat=rows):
        systematic_weight = sum(v != 0 for v in c)
        if not systematic_weight:
            continue
        hidden_weight = sum(dot(c, column, p) != 0 for column in zip(*tags))
        distance = min(distance, systematic_weight + copies * hidden_weight)
    return distance


def check_case(tags, p, copies, binary_test, costs, seed, read_systematic=False):
    rows = len(tags)
    dim = len(tags[0])
    b = 2 if binary_test else p
    delta = check_matrix(tags, p, copies)
    hist = Counter()
    for auxiliary in product(range(p), repeat=dim * copies):
        hidden = tuple(sum(auxiliary[j::dim]) % p for j in range(dim))
        offset = tuple(dot(hidden, tag, p) for tag in tags)
        for y in product(range(b), repeat=rows):
            data = tuple((v-s) % p for v, s in zip(y, offset)) + auxiliary
            errors = []
            history = seed
            for i, cost in enumerate(costs):
                if read_systematic:
                    prediction = data[i]
                else:
                    # The first address uses the public syndrome history. The
                    # following address is allowed to depend on the data read.
                    state = history + 3*i
                    prediction = state % p
                    for step in range(cost):
                        lookup = (state*5 + 7*step + seed) % len(data)
                        value = data[lookup]
                        prediction = (prediction + value) % p
                        state += (value+1)*(step+1)
                if binary_test:
                    prediction = int(prediction != 0)
                errors.append((y[i]-prediction) % b)
                history = 3*history + y[i] + seed
            hist[tuple(errors)] += 1
    observations = sum(hist.values())
    checked = 0
    for size in range(1, rows + 1):
        for subset in combinations(range(rows), size):
            if sum(costs[i] for i in subset) >= delta:
                continue
            marginal = Counter()
            for e, count in hist.items():
                marginal[tuple(e[i] for i in subset)] += count
            assert len(marginal) == b**size
            assert set(marginal.values()) == {observations // b**size}
            checked += 1
    k = min(rows, (delta-1) // max(costs))
    even_radius, odd = divmod(k, 2)
    rao = b**odd * sum(comb(rows-odd, j)*(b-1)**j for j in range(even_radius + 1))
    assert max(hist.values()) * max(rao, b**k) <= observations
    if read_systematic:
        assert len(hist) == 2**dim == rao
        assert hist[(0,) * rows] * rao == observations
    return observations, checked, delta, rao


def main():
    tags = list(product(range(2), repeat=3))[1:]
    sharp = check_case(tags, 2, 2, False, [1]*7, 0, read_systematic=True)
    assert sharp[2:] == (3, 8)
    cases = [sharp]
    for seed in (3, 11):
        cases.append(check_case(tags, 2, 2, True, [1]*7, seed))
    # An odd strength with unequal row budgets also exercises weighted marginals.
    tags = [(1, a, b) for a, b in product(range(2), repeat=2)]
    for costs in ([1]*4, [2, 1, 1, 1]):
        cases.append(check_case(tags, 2, 3, False, costs, 5))
    # These are four distinct projective points over F_3.
    tags = [(1, 0), (0, 1), (1, 1), (1, 2)]
    for binary_test in (True, False):
        cases.append(check_case(tags, 3, 2, binary_test, [1]*4, 7))
    assert all(c[2] in (3, 4) for c in cases)
    print(f"{len(cases)} decoder distributions, {sum(c[0] for c in cases)} input/rule pairs, "
          f"{sum(c[1] for c in cases)} exact uniform marginals; "
          "one raw probe and exactly three shared bits for seven binary outputs.")


if __name__ == "__main__":
    main()
