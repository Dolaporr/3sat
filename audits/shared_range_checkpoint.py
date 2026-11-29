"""Single-query proper files and all suffixes served by one persistent prefix index."""

from bisect import bisect_right
from itertools import product
from random import Random
from weighted_range_transcript_audit import Transcript, count_models, proper, render


class QueryFile(Transcript):
    def __init__(self, bits, slots):
        self.bits = bits
        self.false, self.true, self.last = 4, -4, 4
        self.rows = [tuple(-i if code & (1 << (i - 1)) else i for i in (1, 2, 3))
                     for code in range(1, 8)]
        self.rows.append(proper(-4))
        self.a, self.b = self.bit_word(), self.bit_word()
        width = (slots * ((1 << bits) - 1)).bit_length()
        self.mask = [self.fresh() for _ in range(width)]
        self.fields = []
        total = [self.false] * width
        for _ in range(slots):
            active = self.fresh()
            x, y, weight = (self.bit_word() for _ in range(3))
            self.fields.append(([active], x, y, weight))
            take = self.and_gate(active, self.and_gate(self.leq(x, self.a), self.leq(y, self.b)))
            term = [self.and_gate(take, v) for v in weight] + [self.false] * (width - bits)
            carry = self.false
            new_total = []
            for left, right in zip(total, term):
                mixed = self.xor_gate(left, right)
                new_total.append(self.xor_gate(mixed, carry))
                carry = self.or_gate(self.and_gate(left, right), self.and_gate(carry, mixed))
            total = new_total
        value = self.false
        for t, m in zip(total, self.mask):
            value = self.xor_gate(value, self.and_gate(t, m))
        self.rows.append(proper(value))
        pins = slots * (1 + 3 * bits) + 2 * bits + width
        self.prefix = (f'p cnf {self.last} {len(self.rows) + pins}\n'.encode()
                       + b' ' * bits + b'\t' * slots + b'\n' + render(self.rows))
        self.slot_bytes = 3 * len(str(self.last)) + 12

    def pins(self, word, value):
        out = bytearray()
        for j, wire in enumerate(word):
            raw = render([proper(wire if value & 1 << j else -wire)])
            assert len(raw) <= self.slot_bytes
            out.extend(raw + b' ' * (self.slot_bytes - len(raw)))
        return bytes(out)

    def database(self, rows):
        out = bytearray(self.prefix)
        for fields, record in zip(self.fields, rows):
            for bits, value in zip(fields, record):
                out.extend(self.pins(bits, value))
        return bytes(out)

    def query(self, a, b, mask):
        return self.pins(self.a, a) + self.pins(self.b, b) + self.pins(self.mask, mask)


class PrefixIndex:
    def __init__(self, records, bits):
        self.limit = (1 << bits) - 1
        self.nodes = [(0, 0, 0)]
        self.xs, self.roots, self.ids = [], [], []
        self.prefix_totals = {}
        top = 0
        for x, i, y, w in sorted((x, i, y, w) for i, (live, x, y, w)
                                 in enumerate(records) if live):
            top = self.insert(top, 0, self.limit, y, w)
            self.xs.append(x)
            self.ids.append(i)
            self.roots.append(top)
            self.prefix_totals[i] = self.nodes[top][2]

    def insert(self, node, lo, hi, y, w):
        left, right, before = self.nodes[node]
        if lo < hi:
            mid = (lo + hi) // 2
            if y <= mid:
                left = self.insert(left, lo, mid, y, w)
            else:
                right = self.insert(right, mid + 1, hi, y, w)
        self.nodes.append((left, right, before + w))
        return len(self.nodes) - 1

    def query(self, a, b):
        k = bisect_right(self.xs, a)
        if k == 0:
            return 0
        if b == self.limit:
            return self.prefix_totals[self.ids[k - 1]]

        def scan(node, lo, hi):
            left, right, total = self.nodes[node]
            if b < lo or node == 0:
                return 0
            if hi <= b:
                return total
            mid = (lo + hi) // 2
            return scan(left, lo, mid) + scan(right, mid + 1, hi)

        return scan(self.roots[k - 1], 0, self.limit)


def verify():
    rng = Random(9821)
    queries = 0
    for bits in (2, 3, 4):
        limit = 1 << bits
        for _ in range(20):
            rows = [(rng.randrange(2), *(rng.randrange(limit) for _ in range(3)))
                    for _ in range(7)]
            index = PrefixIndex(rows, bits)
            for a, b in product(range(limit), repeat=2):
                assert index.query(a, b) == sum(w for live, x, y, w in rows
                                                if live and x <= a and y <= b)
                queries += 1

    bits, slots = 2, 2
    f = QueryFile(bits, slots)
    formula_count = 0
    for rows in [[(1, 1, 1, 3), (1, 2, 1, 2)], [(0, 1, 1, 3), (1, 3, 3, 2)]]:
        frozen = f.database(rows)
        index = PrefixIndex(rows, bits)
        for a, b, mask in product(range(4), range(4), range(8)):
            guess = (index.query(a, b) & mask).bit_count() % 2
            assert count_models(frozen + f.query(a, b, mask), []) == guess
            formula_count += 1

    records, old, changes = [], {}, 0
    for i in range(1, 25):
        records.append((1, 25 - i, 0, 1))
        new = PrefixIndex(records, 5).prefix_totals
        changes += sum(new[j] != v for j, v in old.items())
        old = new
    assert changes == 24 * 23 // 2
    return queries, formula_count, changes


if __name__ == '__main__':
    print('Index queries, SAT-model checked files, descending-key changes:', verify())
