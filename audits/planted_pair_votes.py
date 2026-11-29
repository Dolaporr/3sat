"""Finite checks for spin votes, weighted repair, and one corrupt parity row."""

from itertools import permutations, product


def spin(bits, i):
    return 1 - 2 * ((bits >> i) & 1)


def sign(value):
    return (value > 0) - (value < 0)


def slot_order(x, y, z, i, j):
    scope = [None] * 3
    scope[i], scope[j], scope[3 - i - j] = x, y, z
    return tuple(scope)


def training_and_test(scopes, truths, hidden, i, j, bias):
    observed = [[spin(t, slot) * spin(hidden, x) for slot, x in enumerate(scope)]
                for scope, t in zip(scopes, truths)]
    training = [0] * 4
    for scope, signs in zip(scopes[:3], observed[:3]):
        assert scope[i] == 0
        training[scope[j]] += bias * signs[i] * signs[j]
    estimate = [sign(v) for v in training]
    estimate[0] = 1
    votes = tuple(bias * signs[i] * signs[j] * estimate[scope[j]]
                  for scope, signs in zip(scopes[3:], observed[3:]))
    return tuple(estimate), votes


def audit_spins():
    # A hidden spin and a physical gauge both multiply the local observation.
    # Verify this independently for every satisfying truth row, variable mask,
    # gauge mask, and ordered literal coordinate pair.
    for i, j in permutations(range(3), 2):
        for truth, hidden, gauge in product(range(1, 8), range(8), range(8)):
            physical = truth ^ hidden
            recoded = physical ^ gauge
            new_hidden = hidden ^ gauge
            assert spin(recoded, i) * spin(new_hidden, i) == spin(truth, i)
            physical_pair = spin(recoded, i) * spin(recoded, j)
            assert physical_pair * spin(new_hidden, i) * spin(new_hidden, j) == (
                spin(truth, i) * spin(truth, j))

    tied = observed = 0
    for i, j in permutations(range(3), 2):
        # Training has two rows from anchor 0 to name 1, one to name 2 and none
        # to name 3. Tests use trained, missing, and anchor estimates.
        endpoints = [(0, 1, 3), (0, 1, 2), (0, 2, 3), (1, 2, 3),
                     (2, 1, 0), (0, 3, 2), (2, 0, 1)]
        scopes = [slot_order(*row, i, j) for row in endpoints]
        for first, second, bias in product(range(1, 8), range(1, 8), (-1, 1)):
            truths = [first, second, 5, 2, 7, 1, 4]
            reference, reference_votes = training_and_test(scopes, truths, 0, i, j, bias)
            assert reference[3] == 0
            if reference[1] == 0:
                tied += 1
                assert reference_votes[1] == 0
            for hidden in range(16):
                estimate, votes = training_and_test(scopes, truths, hidden, i, j, bias)
                for y in range(4):
                    assert estimate[y] * spin(hidden, y) * spin(hidden, 0) == reference[y]
                for vote, correct, scope in zip(votes, reference_votes, scopes[3:]):
                    assert vote * spin(hidden, scope[i]) * spin(hidden, 0) == correct
                observed += 1
    assert tied > 0
    return observed, tied


def weighted_budget_mask(baseline, weights, budget):
    reachable = 0

    def visit(i, remaining, assignment):
        nonlocal reachable
        if i == len(weights):
            reachable |= 1 << assignment
            return
        visit(i + 1, remaining, assignment)
        if weights[i] <= remaining:
            visit(i + 1, remaining - weights[i], assignment ^ (1 << i))

    visit(0, budget, baseline)
    visit(0, budget, baseline ^ ((1 << len(weights)) - 1))
    return reachable


def audit_budgets():
    checks = 0
    for baseline, weights in product(range(8), product(range(3), repeat=3)):
        total = sum(weights)
        costs = []
        for x in range(8):
            difference = x ^ baseline
            distance = sum(w for i, w in enumerate(weights) if (difference >> i) & 1)
            costs.append(min(distance, total - distance))
        budgets = [weighted_budget_mask(baseline, weights, h) for h in range(total + 1)]
        # Every three-variable model set is realized by forbidding its missing
        # assignments, one signed proper clause per missing row.
        for models in range(256):
            expected = min((costs[x] for x in range(8) if (models >> x) & 1), default=None)
            actual = next((h for h, possible in enumerate(budgets) if models & possible), None)
            assert actual == expected
            checks += 1
    return checks


def row_rhs(signs):
    return 1 ^ (signs.bit_count() & 1)


def audit_bad_row():
    # Every row is ternary, each variable occurs in three rows, and the three
    # paths from 0 to 1 use disjoint pairs of physical rows.
    pairs = [(2, 3), (4, 5), (6, 7)]
    scopes = [(t, a, b) for a, b in pairs for t in (0, 1)] + [(2, 4, 6), (3, 5, 7)]
    assert all(sum(x in s for s in scopes) == 3 for x in range(8))
    count = 0
    for hidden in range(256):
        target = (hidden & 1) ^ ((hidden >> 1) & 1)
        # Each uncorrupted row has an odd number of true signed literals.
        polarities = []
        for idx, scope in enumerate(scopes):
            local_hidden = sum(((hidden >> x) & 1) << i for i, x in enumerate(scope))
            truth = (1, 2, 4, 7)[idx % 4]
            polarities.append(truth ^ local_hidden)
        for damaged, arbitrary in product(range(8), range(8)):
            trial = polarities.copy()
            trial[damaged] = arbitrary
            votes = [row_rhs(trial[2*i]) ^ row_rhs(trial[2*i+1]) for i in range(3)]
            assert (sum(votes) >= 2) == bool(target)
            count += 1
    return count


if __name__ == "__main__":
    votes, ties = audit_spins()
    print(f"Checked {votes:,} training/test spin recodings, including {ties} tied training patterns.")
    print(f"Checked the first successful two-orientation repair budget in {audit_budgets():,} cases.")
    print(f"Checked {audit_bad_row():,} one-row parity corruptions on a cubic ternary incidence graph.")
