"""Check exact query interning, mutation, truncation and the spanning-tree space bound."""
from itertools import product
from random import Random


class QueryBuffer:
    def __init__(self, leaves, width):
        assert leaves > 0 and leaves.bit_count() == 1
        self.leaves = leaves
        self.width = width
        self.height = leaves.bit_length() - 1
        self.words = [0] * leaves
        self.cached = {}
        self.keys = {}
        self.zero = [0]
        self.fills = 0
        self.invalidations = 0
        for height in range(1, self.height + 1):
            value = self.zero[-1]
            self.zero.append(self.intern(height, value, value))

    def intern(self, height, left, right):
        key = (height, left, right)
        if key not in self.keys:
            self.keys[key] = len(self.keys) + 1
        return self.keys[key]

    def write(self, position, value):
        self.words[position] = value
        for height in range(self.height + 1):
            key = (height, position >> height)
            if self.cached.pop(key, None) is not None:
                self.invalidations += 1

    def view(self, length):
        def visit(height, position):
            start = position * (1 << height) * self.width
            if start >= length:
                return self.zero[height]
            full = start + (1 << height) * self.width <= length
            key = (height, position)
            if full and key in self.cached:
                return self.cached[key]
            if height == 0:
                value = self.words[position] & ((1 << min(self.width, length - start)) - 1)
            else:
                value = self.intern(height, visit(height - 1, 2 * position),
                                    visit(height - 1, 2 * position + 1))
            if full:
                self.cached[key] = value
                self.fills += 1
            return value
        return length, visit(self.height, 0)

    def plain(self, length):
        return (length,) + tuple((value & ((1 << max(0, min(self.width, length - i * self.width))) - 1))
                                 for i, value in enumerate(self.words))


def distance(a, b):
    return sum(x != y for x, y in zip(a, b))


def spanning_cost(points):
    points = iter(points)
    first = next(points, None)
    if first is None:
        return 0
    costs = {node: distance(first, node) for node in points}
    total = 0
    while costs:
        chosen = min(costs, key=costs.get)
        total += costs.pop(chosen)
        for node, previous in costs.items():
            costs[node] = min(previous, distance(chosen, node))
    return total


def run(leaves, width, operations):
    buffer = QueryBuffer(leaves, width)
    identifiers, versions = {}, {}
    calls = 0
    for operation in operations:
        if len(operation) == 2:
            buffer.write(*operation)
            continue
        length, = operation
        key = buffer.view(length)
        data = buffer.plain(length)
        assert identifiers.setdefault(data, key) == key
        assert versions.setdefault(key, data) == data
        calls += 1
    mst = spanning_cost(identifiers)
    # The added zero nodes need at most one key per height; one complete
    # binary tree contributes fewer than 'leaves' non-leaf keys.
    assert len(buffer.keys) <= buffer.height + leaves - 1 + mst * buffer.height
    assert len(identifiers) <= mst + 1
    assert buffer.fills <= 2 * leaves - 1 + buffer.invalidations
    return calls, len(identifiers), mst


def main():
    alphabet = [(i, v) for i in range(2) for v in (1, 2)]
    alphabet += [(n,) for n in range(5)]
    for operations in product(alphabet, repeat=4):
        run(2, 2, operations)
    rng = Random(9341003)
    totals = [0, 0, 0]
    for _ in range(128):
        ops = [(rng.randrange(8), rng.randrange(16)) if rng.randrange(3)
               else (rng.randrange(33),) for _ in range(160)]
        for k, value in enumerate(run(8, 4, ops)):
            totals[k] += value
    # The actual buffer undergoes many transient writes but the issued
    # views keep returning to the same fully restored data.
    restored = []
    for i in range(16):
        restored.extend(((i, 15), (i, 0), (64,)))
    assert run(16, 4, restored)[1:] == (1, 0)
    print("exhausted", len(alphabet)**4, "short schedules and 128 longer schedules")
    print("long-run calls, distinct contents and total minimum spanning lengths", *totals)


if __name__ == "__main__":
    main()
