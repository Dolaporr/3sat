"""Check the two-trie prefix formula and feedback compilation on finite streams."""

from itertools import product


class PrefixWeights:
    def __init__(self, width, radix):
        self.radix = radix
        self.depth = 1
        while radix**self.depth <= 1 << width:
            self.depth += 1
        self.weights = {}

    def path(self, number):
        prefix = 1
        for level in reversed(range(self.depth)):
            digit = number // self.radix**level % self.radix
            yield prefix, digit
            prefix = prefix * self.radix + digit

    def insert(self, x, y, weight):
        for px, dx in self.path(x):
            for py, dy in self.path(y):
                for i in range(dx + 1, self.radix):
                    for j in range(dy + 1, self.radix):
                        key = px, py, i, j
                        self.weights[key] = self.weights.get(key, 0) + weight

    def query(self, x, y):
        return sum(
            self.weights.get((px, py, dx, dy), 0)
            for px, dx in self.path(x + 1)
            for py, dy in self.path(y + 1)
        )


def check_ranges():
    total = 0
    for width in range(1, 5):
        coords = range(1 << width)
        locations = list(product(coords, repeat=2))
        for radix in (2, 4, 8):
            index = PrefixWeights(width, radix)
            points = []
            for i, (x, y) in enumerate(locations + list(reversed(locations))):
                weight = (i**2 + 3 * x + y) % 17
                points.append((x, y, weight))
                index.insert(x, y, weight)
                for a, b in locations:
                    expected = sum(w for px, py, w in points if px <= a and py <= b)
                    assert index.query(a, b) == expected
                    total += 1
    return total


def run(source, compiled):
    # Both coordinates and the next inserted weight depend on earlier replies.
    index = PrefixWeights(2, 2)
    updates = []
    errors = []
    state = 0
    for date, raw in enumerate(source):
        if date % 3 == 0:
            x = (state + raw) % 4
            y = (2 * state + raw) % 4
            weight = 1 + (state ^ raw) % 5
            updates.append((x, y, weight))
            index.insert(x, y, weight)
        else:
            x = (raw + 3 * state + date) % 4
            y = (raw ^ state ^ date) % 4
            truth = index.query(x, y) if compiled else sum(
                w for px, py, w in updates if px <= x and py <= y
            )
            supplied = truth if raw == 2 else raw
            errors.append((date, supplied != truth))
            state = (2 * state + (supplied if compiled else truth) + date) % 11
    return next((date for date, error in errors if error), None)


def check_feedback():
    seen = set()
    for source in product(range(3), repeat=8):
        reference = run(source, False)
        assert run(source, True) == reference
        seen.add(reference)
    assert seen == {None, 1, 2, 4, 5, 7}
    return 3**8


def check_padding():
    # Small periods exercise dummy updates in the middle of the payload pair.
    checks = 0
    for period in (2, 3, 4, 5):
        for host_period in (period, period + 1):
            groups = 4
            host_bound = 4 * host_period * groups + 2
            source_bound = period * groups
            for seed in range(11):
                source_updates = []
                host = PrefixWeights(host_bound.bit_length(), 4)
                outputs = []
                source_xor = 0
                for block in range(groups):
                    pending = []
                    for j in range(period - 1):
                        a = (seed + j + block**2) % source_bound + 1
                        b = (seed * 3 + 2 * j + block) % source_bound + 1
                        source_xor ^= a ^ b
                        expected = sum(w for x, y, w in source_updates if x <= a and y <= b)
                        pending.append(("hard", a + 1, b + 1, expected))
                        pending.append(("low", 0, 0, 0))
                        pending.append(("high", 0, 0, 0))
                    x = (seed + block**2) % source_bound + 1
                    y = (seed + block) % source_bound + 1
                    weight = (5 * seed + 3 * block) % source_bound + 1
                    source_xor ^= x ^ y ^ weight
                    hidden_value = 0
                    for slot in range(1, 4 * host_period + 1):
                        if slot == 4 * host_period:
                            source_updates.append((x, y, weight))
                            host.insert(x + 1, y + 1, weight)
                        elif slot % host_period == 0:
                            host.insert(host_bound, host_bound, 1)
                        elif pending:
                            kind, px, py, expected = pending.pop(0)
                            if kind == "hard":
                                hidden_value = host.query(px, py)
                                assert hidden_value == expected
                                outputs.append([expected])
                            else:
                                digit = (hidden_value % host_bound if kind == "low"
                                         else hidden_value // host_bound)
                                assert host.query(1, digit + 1) == 0
                                outputs[-1].append(digit)
                        else:
                            assert host.query(1, 1) == 0
                    assert not pending
                assert all(lo + hi * host_bound == expected for expected, lo, hi in outputs)
                for tag in (0, 1):
                    final_claim = tag ^ (source_xor.bit_count() % 2)
                    assert (host.query(1, 1) != final_claim) == bool(final_claim)
                checks += len(outputs)
    return checks


def check_proper_files():
    # Variables 1,2 are anchors, 3..6 the public dictionary,
    # and 7..9 are three successive accumulator bits for two raw words.
    def pin(clauses, variable, bit):
        for left, right in product((1, -1), repeat=2):
            clauses.append((variable if bit else -variable, left, right * 2))

    checked = 0
    for first, second, tag in product(range(4), range(4), range(2)):
        clauses = []
        for value in range(4):
            pin(clauses, 3 + value, value.bit_count() % 2)
        pin(clauses, 7, False)
        for i, value in enumerate((first, second)):
            names = (7 + i, 3 + value, 8 + i)
            for x, y, z in product(range(2), repeat=3):
                if z != x ^ y:
                    clauses.append(tuple(-v if b else v for v, b in zip(names, (x, y, z))))
        pin(clauses, 9, 1 ^ tag)
        assert all(len({abs(v) for v in clause}) == 3 for clause in clauses)
        # Model count factors only through the two unconstrained anchors.
        models = sum(
            all(any(bool(bits & (1 << (abs(v) - 1))) == (v > 0) for v in clause)
                for clause in clauses)
            for bits in range(1 << 9)
        )
        assert models == 4 * (tag ^ ((first ^ second).bit_count() % 2))
        checked += 1
    return checked


if __name__ == "__main__":
    print("Prefix queries verified", check_ranges())
    print("Adaptive raw records verified", check_feedback())
    print("Hidden replies reconstructed from padded coordinates", check_padding())
    print("Proper-3-CNF truth tables verified", check_proper_files())
