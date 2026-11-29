"""Finite checks for weighted parity repairs, balls and row-parity expansion."""

from collections import Counter
from itertools import combinations, product
from math import comb
from fractions import Fraction


def vote_charges():
    # Four teacher labels (three observations each), and two test variables
    # whose clean votes use every teacher once. All values are in true
    # coordinates, so a set bit marks a measured error.
    second_masks = list(range(256))
    checked = 0
    for training_counts in product(range(4), repeat=4):
        wrong = sum(1 << y for y, h in enumerate(training_counts) if h >= 2)
        assert 3 * wrong.bit_count() <= 2 * sum(training_counts)
        clean_margin = 4 - 2 * wrong.bit_count()
        if clean_margin <= 0:
            continue
        for bad in second_masks:
            wrong_final = [((bad >> (4 * x) ^ wrong) & 15).bit_count() >= 2
                           for x in range(2)]
            # A tie may be incorrect. Each wrong output spends half its
            # clean margin from its own physically disjoint test edges.
            assert clean_margin * sum(wrong_final) <= 2 * bad.bit_count()
            checked += 1
    return checked


def parity_expansion():
    cases = 0
    for q in range(1, 5):
        m = 3 * q
        for d in range(m + 1):
            counted = 0
            for slots in combinations(range(m), d):
                row_counts = Counter(i // 3 for i in slots)
                counted += sum(r % 2 for r in row_counts.values())
            formula = q * (d * comb(m-d, 2) + comb(d, 3))
            assert Fraction(counted, comb(m, d)) == Fraction(formula, comb(m, 3))
            cases += 1
    return cases


def bounded_flips(degrees, free_degree, budget):
    def visit(i, remaining, mask):
        if i == len(degrees):
            yield mask
            return
        yield from visit(i + 1, remaining, mask)
        cost = degrees[i] if degrees[i] > free_degree else 0
        if cost <= remaining:
            yield from visit(i + 1, remaining - cost, mask | (1 << i))
    return list(visit(0, budget, 0))


def cycle_budget_checks():
    cases = 0
    for degrees in product((1, 2, 4), repeat=5):
        for free_degree in (0, 1, 2):
            for budget in range(9):
                candidates = bounded_flips(degrees, free_degree, budget)
                expected = {
                    mask for mask in range(32)
                    if sum(d for x, d in enumerate(degrees)
                           if d > free_degree and ((mask >> x) & 1)) <= budget
                }
                assert len(candidates) == len(set(candidates))
                assert set(candidates) == expected
                # Use rational e^{-lambda}=1/2, so the generating
                # function upper bound can be checked exactly.
                weight = Fraction(1)
                for d in degrees:
                    weight *= 2 if d <= free_degree else 1 + Fraction(1, 2**d)
                assert len(candidates) <= (2 ** budget) * weight
                cases += 1
    return cases


def parity_ball_checks():
    scopes = list(combinations(range(5), 3))
    code = []
    for model in range(32):
        parity = sum((sum((model >> x) & 1 for x in row) % 2) << i
                     for i, row in enumerate(scopes))
        code.append(parity)
    for rhs in range(1 << len(scopes)):
        distances = [(p ^ rhs).bit_count() for p in code]
        for a in range(32):
            for b in range(a):
                changed = (a ^ b).bit_count()
                expected = changed * comb(5 - changed, 2) + comb(changed, 3)
                assert expected == (code[a] ^ code[b]).bit_count()
                assert expected <= distances[a] + distances[b]
    return 1024


def clause_ball_checks():
    # A row forbids one assignment on its scope. Test different scopes on four
    # names so a false clause can avoid a high bit that is still available.
    templates = [(7, 0), (7, 7), (11, 1), (11, 11), (13, 4), (14, 6)]
    tested = 0
    for active in range(1 << len(templates)):
        rows = [row for i, row in enumerate(templates) if active & (1 << i)]
        models = [a for a in range(16) if all((a & scope) != bad for scope, bad in rows)]
        for high in range(16):
            for center in range(16):
                for radius in range(5):
                    def search(assignment, available, left):
                        for scope, bad in rows:
                            if assignment & scope == bad:
                                if not left:
                                    return False
                                return any(search(assignment ^ (1 << i), available ^ (1 << i), left - 1)
                                           for i in range(4) if scope & available & (1 << i))
                        return True

                    found = any(search((center & high) | light, high, radius)
                                for light in range(16) if light & high == 0)
                    assert found == any(((a ^ center) & high).bit_count() <= radius for a in models)
                    tested += 1
    return tested


if __name__ == "__main__":
    print(f"{vote_charges()} corruption patterns with positive clean margins")
    print(f"{parity_expansion()} uniform slot-selection means")
    print(f"{cycle_budget_checks()} exact weighted searches and leaf bounds")
    print(f"{parity_ball_checks()} full parity-ball centers on five names")
    print(f"{clause_ball_checks()} clause-branch decisions with freely assigned light variables")
