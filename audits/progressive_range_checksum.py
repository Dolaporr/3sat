"""Finite checks of progressive range recovery, advice interpolation, and recurrence exceptions."""

from fractions import Fraction
from itertools import product
from math import comb


def direct(points, a, b):
    return sum(w for x, y, w in points if x <= a and y <= b)


def recover(cut, query, prior):
    def residual(a, b):
        return query(a, b) - direct(prior, a, b)

    weight = residual(cut, cut)
    assert weight > 0

    def coordinate(axis):
        lo, hi = 1, cut
        while lo < hi:
            mid = (lo + hi) // 2
            observed = residual(mid, cut) if axis == 0 else residual(cut, mid)
            assert observed in (0, weight)
            if observed:
                hi = mid
            else:
                lo = mid + 1
        return lo

    return coordinate(0), coordinate(1), weight


def update_sequences():
    n, p = 4, 67
    alphabet = list(product(range(1, n + 1), repeat=3))
    outputs = set()
    for history in product(alphabet, repeat=2):
        packed = [(x - 1) * n**2 + (y - 1) * n + w - 1 for x, y, w in history]
        slope = (packed[1] - packed[0]) % p
        intercept = (packed[0] - slope) % p
        extracted = []
        for stage in range(1, 3):
            def query(a, b):
                points = []
                for i in range(1, stage + 1):
                    code = (intercept + i * slope) % p
                    x, rem = divmod(code, n**2)
                    y, w = divmod(rem, n)
                    points.append((x + 1, y + 1, w + 1))
                return direct(points, a, b)

            extracted.append(recover(n, query, extracted))
        assert tuple(extracted) == history
        outputs.add((intercept, slope))
    assert len(outputs) == n**6
    return len(outputs)


def correction_recipes(p, length, order, exceptions):
    coefficient_vectors = list(product(range(p), repeat=order))
    eligible = set()
    actual_recipes = 0
    for seq in product(range(p), repeat=length):
        for coefficients in coefficient_vectors:
            residuals = []
            for t in range(order, length):
                expected = sum(c * seq[t - j - 1] for j, c in enumerate(coefficients))
                error = (seq[t] - expected) % p
                if error:
                    residuals.append((t, error))
            if len(residuals) > exceptions:
                continue
            corrected = list(seq[:order])
            residual = dict(residuals)
            for t in range(order, length):
                predicted = sum(c * corrected[t - j - 1] for j, c in enumerate(coefficients))
                corrected.append((predicted + residual.get(t, 0)) % p)
            assert tuple(corrected) == seq
            actual_recipes += 1
            eligible.add(seq)
    bound = p**(2 * order) * sum(comb(length - order, j) * (p - 1)**j
                                    for j in range(exceptions + 1))
    assert actual_recipes == bound
    return len(eligible), bound


def adaptive_guessing():
    # Distinct calls may be made depending on preceding replies; their total is variable.
    max_calls = 7

    def run(coins, payload):
        used, stage, number = 0, 0, 0
        while used < max_calls and stage < 12:
            if (stage + number) % 3:
                supplied = coins[used]
                correct = (payload >> ((stage + number + used) % 6)) & 1
                if supplied != correct:
                    return used + 1, False
                number = 3 * number + supplied + 1
                used += 1
            stage += 1
            if used > 1 and (number + payload) % 7 < 2:
                break
        return used, True

    for payload in range(64):
        hits = [k for coins in product(range(2), repeat=max_calls)
                for k, ok in [run(coins, payload)] if ok]
        assert len(set(hits)) == 1
        assert Fraction(len(hits), 2**max_calls) == Fraction(1, 2**hits[0])


if __name__ == '__main__':
    print('Update sequences recovered from polynomial coefficients:', update_sequences())
    for settings in [(2, 8, 0, 2), (2, 8, 2, 1), (3, 6, 2, 1)]:
        print('Recurrence parameters, distinct sequences, recipes:', settings,
              correction_recipes(*settings))
    adaptive_guessing()
    print('Adaptive guessing identities checked:', 64)
