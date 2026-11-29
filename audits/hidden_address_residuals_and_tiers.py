"""Native suffix checks, actual DIMACS trees, and small weighted query games."""

import argparse
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import xor
from random import Random

from hidden_address_parity_blocks import check_external, clauses


@dataclass(frozen=True)
class Layer:
    pins: tuple
    pool: tuple
    residual: int = 1

    @property
    def labels(self):
        return self.pins + self.pool

    @property
    def arity(self):
        return len(self.pins) + self.residual


def encode(label, width):
    return int.from_bytes(label.encode().ljust(width, b" "), "little")


def gf_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (0x43 if a & 32 else 0)
        b >>= 1
    return result


def decimal_layer(m):
    digits = len(str(m))
    labels = tuple(str(i).zfill(digits) for i in range(m + 1))
    return Layer(labels[:m-1], labels[m-1:])


def drawing(layers, rng):
    counts = 1
    choices = []
    for layer in layers:
        order = []
        for _ in range(counts):
            selected = list(layer.pins) + rng.sample(layer.pool, layer.residual)
            rng.shuffle(selected)
            order.append(tuple(selected))
        choices.append(order)
        counts *= len(layer.labels)
    return choices, [bool(rng.randrange(2)) for _ in range(counts)]


def restrict_pins(layers, values):
    live = [True]
    for layer in layers:
        live = [old and label not in layer.pins for old in live for label in layer.labels]
    return [present and v for present, v in zip(live, values)]


def render(layers, choices, leaves):
    parents = [4]
    next_name = 10
    groups = []
    gates = 0
    for layer in layers:
        width = len(layer.labels[0])
        assert len(set(layer.labels)) == len(layer.labels)
        assert all(len(label) == width for label in layer.labels)
        scale = 10 ** width
        prefix = (next_name + scale - 1) // scale
        state = (prefix + len(parents)) * scale
        children, current = [], []
        for i, parent in enumerate(parents):
            child_name = {c: (prefix+i) * scale + int(c) for c in layer.labels}
            current.append((parent, str(prefix+i), child_name, state + i*(layer.arity-1)))
            children.extend(child_name.values())
        gates += layer.arity * len(parents)
        next_name = state + len(parents) * (layer.arity - 1)
        parents = children
        groups.append(current)
    assert len(parents) == len(leaves)
    row_count = 9 + 4 * gates + len(leaves)
    w = 16
    while row_count * 16 * w + 2 > 1 << w:
        w += 16
    width = w // 8
    rows = []

    def emit(text):
        assert len(text) < 16 * width
        rows.append(text.ljust(16 * width - 1, b" ") + b"\n")

    def fixed(lits):
        emit((" ".join(map(str, lits)) + " 0").encode())

    emit(f"p cnf {next_name-1} {row_count-1}".encode())
    for a in list(product((False, True), repeat=3))[1:]:
        fixed(tuple(-i if b else i for i, b in enumerate(a, 1)))
    fixed((4, 1, 2))
    truth = dict(zip(parents, leaves))
    for level in reversed(range(len(layers))):
        for (parent, _, children, _), seq in zip(groups[level], choices[level]):
            truth[parent] = reduce(xor, (truth[children[c]] for c in seq))
    argument_words = []
    for level, nodes in enumerate(groups):
        for (parent, prefix, _, state), seq in zip(nodes, choices[level]):
            first_words = []
            for i, selected in enumerate(seq):
                before = 1 if i == 0 else state + i - 1
                after = parent if i + 1 == len(seq) else state + i
                first_words.append(16 * len(rows) + 4)
                for p, v, q in product((False, True), repeat=3):
                    if p ^ v == q:
                        continue
                    stem = (("-" if v else "") + prefix).encode()
                    assert len(stem) <= 4 * width and len(selected) <= width
                    right = f" {-before if p else before} {-after if q else after} 0"
                    emit(stem.rjust(4 * width, b" ") + selected.encode().ljust(width) +
                         right.encode())
            argument_words.append((seq, first_words))
    for label, bit in zip(parents, leaves):
        emit((b"\r" if bit else b"-") + f"{label} 1 2 0".encode())
    assert len(rows) == row_count
    blob = b"".join(rows)
    parsed = clauses(blob)
    assert len(parsed) == len({frozenset(row) for row in parsed})
    for seq, positions in argument_words:
        for c, addr in zip(seq, positions):
            observed = blob[width*addr:width*(addr+1)]
            assert observed == c.encode().ljust(width)
    return blob, width, truth[4]


def decision_cost(rows, outputs, costs):
    classes = []
    for col in zip(*rows):
        by_value = {}
        for i, val in enumerate(col):
            by_value[val] = by_value.get(val, 0) | (1 << i)
        classes.append(tuple(by_value.values()))
    ones = sum(x << i for i, x in enumerate(outputs))

    @lru_cache(None)
    def visit(live):
        if live & ones in (0, live):
            return 0
        options = []
        for cost, query in zip(costs, classes):
            children = [live & group for group in query if live & group]
            if len(children) > 1:
                options.append(cost + max(visit(p) for p in children))
        return min(options)

    return visit((1 << len(rows))-1)


def weighted_game(k, child_cost, full):
    m = k + 1
    pins = tuple(range(k))
    rows, outputs = [], []
    for d in (k, k+1):
        for seq in permutations((*pins, d)):
            for a, b in product((0, 1), repeat=2):
                for aux in product((0, 1), repeat=k) if full else [(0,)*k]:
                    rows.append(seq + aux + (a, b))
                    outputs.append(reduce(xor, aux, (a, b)[d-k]))
    answer = decision_cost(rows, outputs, [1]*m + [child_cost]*(k+2))
    assert answer == m + (m if full else 1) * child_cost
    return answer


def main(minisat=None):
    rng = Random(830621)
    checked = 0
    sidon = tuple(f"{a:02o}{gf_mul(gf_mul(a, a), a):02o}" for a in range(54))
    layer = Layer(tuple(f"9{i:03d}" for i in range(48)), sidon, 2)
    table = {encode(a, 4)^encode(b, 4): (a, b) for a, b in combinations(sidon, 2)}
    assert len(table) == 1431
    for _ in range(8):
        orders, bits = drawing([layer], rng)
        bits = restrict_pins([layer], bits)
        blob, width, answer = render([layer], orders, bits)
        assert width == 4
        key = reduce(xor, (encode(s, width) for s in (*orders[0][0], *layer.pins)))
        selected = table[key]
        assert set(selected) == set(orders[0][0]).intersection(layer.pool)
        assert answer == reduce(xor, (bits[layer.labels.index(c)] for c in selected))
        check_external(blob, answer, minisat)
        checked += 1
    collision = Layer(tuple(map(str, range(100, 164))), tuple(map(str, range(164, 234))), 2)
    memory = [int(c == "164") for c in collision.labels]
    syndromes, decisions = [], []
    for residual in (("164", "167"), ("165", "166")):
        seq = collision.pins + residual
        blob, width, answer = render([collision], [[seq]], memory)
        syndromes.append(reduce(xor, (encode(c, width) for c in seq)))
        decisions.append(answer)
        check_external(blob, answer, minisat)
        checked += 1
    assert syndromes[0] == syndromes[1] and decisions[0] != decisions[1]
    for r in (1, 2, 3):
        common = tuple(range(5-r))
        rows = []
        labels = []
        for bit in (0, 1):
            distinct = tuple(range(10+3*bit, 10+3*bit+r))
            for seq in permutations(common+distinct):
                rows.append(seq)
                labels.append(bit)
        assert decision_cost(rows, labels, [1]*5) == 5-r+1
    for k in (1, 2):
        for cost in (1, 2, 4):
            for lifted in (False, True):
                weighted_game(k, cost, lifted)
    for height in range(1, 5):
        layers = [decimal_layer(1 << level) for level in range(1, height+1)]
        orders, random_bits = drawing(layers, rng)
        for bits in (random_bits, restrict_pins(layers, random_bits)):
            blob, width, ans = render(layers, orders, bits)
            check_external(blob, ans, minisat)
            checked += 1
        print(f"height {height}: {len(random_bits)} leaf bits, {len(blob)} bytes, width {8*width}")
    print(f"checked {checked} proper DIMACS files, 1431 distinct two-label checksums, "
          f"12 weighted games, 3 reread games; MiniSat {bool(minisat)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minisat")
    main(parser.parse_args().minisat)
