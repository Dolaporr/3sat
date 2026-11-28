"""Replay occurrence circuits and the two-round hidden-clause reduction on finite tables."""

from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random


class Circuit:
    """The input gates are the low-to-high bits of the guessed address."""

    def __init__(self, address_bits):
        self.address_bits = address_bits
        self.nodes = [("input", i) for i in range(address_bits)]

    def gate(self, kind, *pins):
        assert all(0 <= i < len(self.nodes) for i in pins)
        self.nodes.append((kind, *pins))
        return len(self.nodes) - 1

    def evaluate(self):
        """Evaluate the gate list on all addresses as a bitset of assignments."""
        universe = 1 << self.address_bits
        full = (1 << universe) - 1
        values = []
        for kind, *pins in self.nodes:
            if kind == "input":
                bit = pins[0]
                value = sum(1 << j for j in range(universe) if (j >> bit) & 1)
            elif kind == "zero":
                value = 0
            elif kind == "one":
                value = full
            elif kind == "not":
                value = full ^ values[pins[0]]
            elif kind == "and":
                value = values[pins[0]] & values[pins[1]]
            elif kind == "or":
                value = values[pins[0]] | values[pins[1]]
            else:
                raise AssertionError(kind)
            values.append(value)
        return values


def address_indicators(circuit, pins, one):
    indicators = [one]
    for pin in reversed(pins):
        negated = circuit.gate("not", pin)
        indicators = [
            circuit.gate("and", parent, extension)
            for parent in indicators
            for extension in (negated, pin)
        ]
    return indicators


def subset_rank(offsets):
    return sum(comb(offset, i) for i, offset in enumerate(offsets, start=1))


def occurrence_circuit(r, positions, chunk):
    assert positions and positions == sorted(set(positions))
    size = 1 << r
    block_needed = (size * chunk + len(positions) - 1) // len(positions)
    low_bits = (block_needed - 1).bit_length()
    block = 1 << low_bits
    assert chunk <= block <= size
    circuit = Circuit(r)
    zero = circuit.gate("zero")
    one = circuit.gate("one")
    lows = address_indicators(circuit, range(low_bits), one)
    highs = address_indicators(circuit, range(low_bits, r), one)
    library = [[zero], lows]
    for width in range(2, chunk + 1):
        wires = [None] * comb(block, width)
        for offsets in combinations(range(block), width):
            parent = library[width - 1][subset_rank(offsets[:-1])]
            wire = circuit.gate("or", parent, lows[offsets[-1]])
            rank = subset_rank(offsets)
            assert wires[rank] is None
            wires[rank] = wire
        library.append(wires)
    buckets = defaultdict(list)
    for j in positions:
        buckets[j // block].append(j % block)
    output = zero
    for high, offsets in buckets.items():
        for start in range(0, len(offsets), chunk):
            part = offsets[start:start + chunk]
            mask = library[len(part)][subset_rank(part)]
            term = circuit.gate("and", highs[high], mask)
            output = circuit.gate("or", output, term)
    return circuit, output


def local_bits(assignment, scope):
    return sum(((assignment >> v) & 1) << j for j, v in enumerate(scope))


def learned_verdict(scopes, hidden, frequent, chunk):
    r = max(1, (len(scopes) - 1).bit_length())
    groups = defaultdict(list)
    for j, scope in enumerate(scopes):
        groups[scope].append(j)
    learned = {}
    rare_positions = []
    for scope, positions in groups.items():
        if scope not in frequent:
            rare_positions.extend(positions)
            continue
        circuit, output = occurrence_circuit(r, positions, min(chunk, len(positions)))
        mask = circuit.evaluate()[output]
        assert mask == sum(1 << j for j in positions)
        # The masked rejection test has one computed-index oracle call for each
        # witness j. Invalid j have arbitrary oracle values and no membership.
        forbidden = {
            bits for bits in range(8) if any(
                mask & (1 << j) and bits == (hidden[j] if j < len(hidden) else 0)
                for j in range(1 << r)
            )
        }
        learned[scope] = forbidden

    variables = 1 + max(max(scope) for scope in scopes)
    return any(
        all(local_bits(x, s) not in forbidden for s, forbidden in learned.items())
        and all(local_bits(x, scopes[j]) != hidden[j] for j in rare_positions)
        for x in range(1 << variables)
    )


def true_verdict(scopes, hidden):
    variables = 1 + max(max(scope) for scope in scopes)
    return any(
        all(local_bits(x, scope) != b for scope, b in zip(scopes, hidden))
        for x in range(1 << variables)
    )


def main():
    library_tests = 0
    for size in (2, 4, 8):
        for bits in range(1, 1 << size):
            positions = [j for j in range(size) if bits & (1 << j)]
            for chunk in range(1, min(3, len(positions)) + 1):
                circuit, output = occurrence_circuit(size.bit_length() - 1, positions, chunk)
                assert circuit.evaluate()[output] == bits
                library_tests += 1

    template = [(0, 1, 2)] * 8
    a, b = (0, 1, 2), (2, 1, 0)
    queries = 0
    rng = Random(0xB1)
    for additions in product(range(8), repeat=2):
        scopes = template + [b, b]
        mask = list(range(8)) + list(additions)
        for i in range(8):
            for replacement in range(8):
                hidden = mask.copy()
                hidden[i] = replacement
                order = list(range(10))
                rng.shuffle(order)
                files = [scopes[j] for j in order]
                signs = [hidden[j] for j in order]
                correct = true_verdict(files, signs)
                for frequent in ({a}, {b}, {a, b}, set()):
                    assert learned_verdict(files, signs, frequent, 2) == correct
                    queries += 1
    for k in range(14, 34):
        hidden = [j % 7 for j in range(k)]
        assert set(hidden) == set(range(7))
        for j in range(k):
            replacement = hidden[:]
            replacement[j] = 7
            assert set(replacement) == set(range(8))
    print(f"{library_tests} occurrence circuits and {queries} two-round verdicts checked")


if __name__ == "__main__":
    main()
