"""Necessary remaining clocks from the unfetched original words of a finite RAM.

The numerical instructions have no implicit memory operand. Input and scratch
share writable memory. Branches test word equality, unsigned order or signed
order. Program text, destinations, and terminal labels are unrestricted.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Fiber:
    name: int
    essential: int
    unary: int
    clock: int


class ObservedWords:
    def __init__(self, widths, labels):
        self.widths = tuple(widths)
        self.word_size = 1 << max(widths)
        self.count = len(widths)
        self.full = (1 << self.count) - 1
        self.offsets = tuple(sum(widths[:i]) for i in range(self.count))
        self.values = tuple(range(1 << w) for w in widths)
        size = 1 << sum(widths)
        if len(labels) != size or self.count > self.word_size:
            raise ValueError("every packed file needs a verdict and an address")
        self.physical = [
            sum(((1 << widths[i]) - 1) << self.offsets[i]
                for i in range(self.count) if mask >> i & 1)
            for mask in range(self.full + 1)
        ]
        self.tables = [{} for _ in range(self.full + 1)]
        self.tables[self.full] = {
            code: Fiber(int(bool(label)), 0, 0, 0)
            for code, label in enumerate(labels)
        }
        # A final branch comparing the last load to a literal or the
        # preceding raw word. The complement represents reversed labels.
        self.predicates = []
        seen_tables = set()
        for op, ref, reverse, invert in product(
            range(3), range(-1, self.word_size), (False, True), (False, True)
        ):
            table = []
            for x in range(self.word_size):
                mask = 0
                for g in range(self.word_size):
                    other = x if ref < 0 else ref
                    a, b = (other, g) if reverse else (g, other)
                    if op == 2:
                        a ^= self.word_size // 2
                        b ^= self.word_size // 2
                    bit = (a == b) if op == 0 else (a < b)
                    mask |= int(bit != invert) << g
                table.append(mask)
            key = tuple(table)
            if key not in seen_tables:
                seen_tables.add(key)
                self.predicates.append(key)
        self.unary_tests = []
        for domain in self.values:
            span = (1 << len(domain)) - 1
            self.unary_tests.append({row[0] & span for row in self.predicates})
        for mask in range(self.full - 1, -1, -1):
            self._fill(mask)

    def get(self, mask, code):
        return self.tables[mask][code & self.physical[mask]]

    @staticmethod
    def _as_unary(child, j, span):
        if child.name < 2:
            return span if child.name else 0
        if child.essential == (1 << j):
            return child.unary
        return None

    def _two_loads(self, branches, essential):
        for i, chain in branches.items():
            if not (essential >> i & 1):
                continue
            # With two relevant words both fresh reads must precede the
            # only branch. No operation prepares their addresses.
            if any(f.essential.bit_count() > 1 for f in chain):
                continue
            for j in branches:
                if j == i or essential != ((1 << i) | (1 << j)):
                    continue
                span = (1 << len(self.values[j])) - 1
                targets = tuple(self._as_unary(f, j, span) for f in chain)
                if any(all((row[x] & span) == target
                           for x, target in enumerate(targets))
                       for row in self.predicates):
                    return True
            candidates = self.predicates
            for x, f in enumerate(chain):
                if x == i:
                    # Reloading the first original word yields x itself.
                    candidates = [row for row in candidates
                                  if f.name < 2 and (row[x] >> x & 1) == f.name]
                elif x < self.count and essential >> x & 1:
                    span = (1 << len(self.values[x])) - 1
                    target = self._as_unary(f, x, span)
                    candidates = [row for row in candidates if (row[x] & span) == target]
                else:
                    # Grant an arbitrary pre-existing constant at this address.
                    # It cannot depend on any unread independent word.
                    if f.name >= 2:
                        candidates = []
                    else:
                        full_word = (1 << self.word_size) - 1
                        candidates = [row for row in candidates
                                      if row[x] != (0 if f.name else full_word)]
                if not candidates:
                    break
            if candidates:
                return True
        return False

    def _fill(self, mask):
        indices = [i for i in range(self.count) if not (mask >> i & 1)]
        chosen = [i for i in range(self.count) if mask >> i & 1]
        classes = {}
        cache = {}
        for digits in product(*(self.values[i] for i in chosen)):
            key = sum(x << self.offsets[i] for i, x in zip(chosen, digits))
            chains = {
                i: tuple(self.tables[mask | (1 << i)][key | (x << self.offsets[i])]
                         for x in self.values[i])
                for i in indices
            }
            signature = tuple(f.name for f in chains[indices[0]])
            if signature in cache:
                self.tables[mask][key] = cache[signature]
                continue
            if all(value == signature[0] for value in signature) and signature[0] < 2:
                info = Fiber(signature[0], 0, 0, 0)
            else:
                essential = sum(1 << i for i, chain in chains.items()
                                if any(f.name != chain[0].name for f in chain[1:]))
                unary = 0
                if essential.bit_count() == 1:
                    j = essential.bit_length() - 1
                    unary = sum(f.name << x for x, f in enumerate(chains[j]))
                    clock = 2 if unary in self.unary_tests[j] else 3
                elif self._two_loads(chains, essential):
                    clock = 3
                else:
                    clock = max(4, 1 + min(max(f.clock for f in chain)
                                           for chain in chains.values()))
                info = Fiber(classes.setdefault(signature, 2 + len(classes)), essential, unary, clock)
            cache[signature] = info
            self.tables[mask][key] = info


def cycle_labels(bits):
    size = 1 << bits
    return [int((x | (((x << 1) % size) | (x >> (bits - 1)))) == size - 1)
            for x in range(size)]


def check():
    from collections import Counter
    for widths in ((4, 4, 1), (4, 4, 4, 4)):
        labels = cycle_labels(sum(widths))
        table = ObservedWords(widths, labels)
        root = table.get(0, 0)
        print("widths", widths, "root bound", root.clock)
        print("clock distribution among unique partial assignments",
              sorted(Counter(f.clock for t in table.tables for f in t.values()).items()))
        for mask in range(table.full + 1):
            for key, f in table.tables[mask].items():
                assert mask & f.essential == 0
                if f.essential.bit_count() == 1:
                    assert 2 <= f.clock <= 3
                if f.name < 2:
                    assert f.clock == 0
    widths = (2, 2, 2)
    # Exhaustive direct and indirect three-step programs on four memories;
    # scratch address 3 receives each possible initial constant.
    import random
    dec = ObservedWords(widths, [0] * 64)
    tested = set()
    for i, target, scratch in product(range(3), range(4), range(4)):
        for row in dec.predicates:
            labels = []
            for code in range(64):
                mem = [code >> (2 * j) & 3 for j in range(3)] + [scratch]
                x = mem[i]
                g = mem[x if target == 3 else target]
                labels.append(row[x] >> g & 1)
            tested.add(bytes(labels))
    for labels in tested:
        assert ObservedWords(widths, labels).get(0, 0).clock <= 3
    # Check the essential-word field against pairs independently on random
    # complete tables. Include repeated subfunctions and constant cylinders.
    rng = random.Random(11951)
    for rep in range(30):
        pattern = rng.randrange(1 << 16)
        labels = [((pattern >> ((x ^ (x >> (rep % 5))) % 16)) & 1) for x in range(64)]
        t = ObservedWords(widths, labels)
        for mask in range(t.full + 1):
            for key, info in t.tables[mask].items():
                rows = [x for x in range(64) if (x & t.physical[mask]) == key]
                expected = 0
                for i in range(3):
                    if any(labels[x] != labels[y] and (x ^ y) & ~(3 << (2*i)) == 0
                           for x in rows for y in rows):
                        expected |= 1 << i
                assert info.essential == expected
    print("all", len(tested), "distinct direct/indirect final comparison controls passed")


if __name__ == "__main__":
    check()
