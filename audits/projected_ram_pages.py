"""Finite checks for erased-bit pages, modular rows and native word claims."""

from itertools import combinations, product
from random import Random


def split_word(value, positions):
    mask = sum(1 << bit for bit in positions)
    low = sum(((value >> bit) & 1) << i for i, bit in enumerate(positions))
    return value & ~mask, low


def deposit(low, positions):
    return sum(((low >> i) & 1) << bit for i, bit in enumerate(positions))


class PackedPage:
    def __init__(self, low_width):
        self.width = low_width
        self.cells = 1 << low_width
        self.stride = low_width + (8 * self.cells + 8).bit_length()
        self.state = 0
        self.high_words = [0]
        self.index = {0: 0}
        self.rebuilds = 0

    def get(self, index):
        val = (self.state >> (index * self.stride)) & ((1 << self.stride) - 1)
        return self.high_words[val >> self.width], val % self.cells

    def intern(self, high):
        if high not in self.index:
            self.index[high] = len(self.high_words)
            self.high_words.append(high)
            assert len(self.high_words) <= 8 * self.cells + 8
        return self.index[high]

    def put(self, index, high, low):
        shift = self.stride * index
        self.state &= ~(((1 << self.stride) - 1) << shift)
        self.state |= ((self.intern(high) << self.width) | low) << shift

    def begin_use(self):
        if len(self.high_words) <= 4 * self.cells + 2:
            return
        old = [self.get(i) for i in range(self.cells)]
        self.state = 0
        self.high_words = [0]
        self.index = {0: 0}
        for index, (high, low) in enumerate(old):
            self.put(index, high, low)
        assert [self.get(i) for i in range(self.cells)] == old
        self.rebuilds += 1

    def apply(self, reads, writes):
        self.begin_use()
        # The finite test expands the page's single table query offset by
        # offset to check its semantics, rather than measuring lookup time.
        for high in {hi for hi, _ in (*reads.values(), *writes.values())}:
            self.intern(high)
        if any(self.get(i) != value for i, value in reads.items()):
            return False
        for i, (high, low) in writes.items():
            self.put(i, high, low)
        return True


def inspect_pages():
    rng = Random(1201)
    blocks = rebuilds = 0
    for positions in combinations(range(8), 2):
        memory = {}
        pages = {}
        for _ in range(80):
            # Repeated writes to disjoint numerical addresses in one mask
            # page exercise ID reuse, with the other pages retained.
            base = rng.choice((0, 0, 0, 255)) & ~sum(1 << bit for bit in positions)
            reads, writes = {}, {}
            for _ in range(12):
                low_addr = rng.randrange(4)
                addr = base + deposit(low_addr, positions)
                if rng.randrange(2):
                    value = rng.randrange(256)
                    writes[low_addr] = split_word(value, positions)
                    memory[addr] = value
                else:
                    value = split_word(memory.get(addr, 0), positions)
                    if low_addr in writes:
                        assert value == writes[low_addr]
                    else:
                        reads[low_addr] = value
            page = pages.setdefault(base, PackedPage(len(positions)))
            assert page.apply(reads, writes)
            for i in range(4):
                addr = base + deposit(i, positions)
                assert page.get(i) == split_word(memory.get(addr, 0), positions)
            hi, low = page.get(0)
            assert not page.apply({0: (hi, low ^ 1)}, {})
            blocks += 1
        assert sum(page.rebuilds for page in pages.values()) >= 3
        rebuilds += sum(page.rebuilds for page in pages.values())
    return blocks, rebuilds


def inspect_word_claims():
    checks = 0
    for width in range(2, 7):
        modulus = 1 << width
        for positions in combinations(range(width), min(2, width)):
            split = [split_word(value, positions) for value in range(modulus)]
            for left, right in product(range(modulus), repeat=2):
                high_x, compact_x = split[left]
                high_y, compact_y = split[right]
                x, y = deposit(compact_x, positions), deposit(compact_y, positions)
                shift = ((high_y % width) + y) % width
                assert shift == right % width
                assert min(width, min(high_y, width) + y) == min(right, width)
                rotation = ((left << shift) | (left >> (width - shift))) % modulus
                answers = {
                    (left * right) % modulus, rotation, left >> shift,
                    left // right if right else 0, left ^ right, 0, modulus - 1,
                }
                for result in answers:
                    high_z, compact_z = split[result]
                    z = deposit(compact_z, positions)
                    row = (y, x, 1, x * y - z)
                    unknown = (high_x, high_y, high_x * high_y - high_z, 1)
                    correct = sum(a * b for a, b in zip(row, unknown)) % modulus == 0
                    assert correct == (left * right % modulus == result)
                    quotient_lo = high_y * high_z + high_y * z + y * high_z + y * z
                    quotient_ok = quotient_lo <= high_x + x < quotient_lo + high_y + y
                    if right:
                        assert quotient_ok == (left // right == result)
                    rot_ok = ((1 << shift) * high_x - high_z
                              + (1 << shift) * x - z) % (modulus - 1) == 0
                    rot_ok &= (left == 0) == (result == 0)
                    rot_ok &= (left == modulus - 1) == (result == modulus - 1)
                    assert rot_ok == (result == rotation)
                    floor_ok = ((high_z + z) << shift) <= left < ((high_z + z + 1) << shift)
                    assert floor_ok == (left >> shift == result)
                    checks += 1
    return checks


def module(rows, modulus, dimension):
    subgroup = {(0,) * dimension}
    for row in rows:
        subgroup = {
            tuple((a + k * b) % modulus for a, b in zip(v, row))
            for v in subgroup for k in range(modulus)
        }
    return subgroup


def inspect_sparse_basis():
    rng = Random(773)
    comparisons = 0
    for modulus, dimension in product((2, 4), (1, 2, 3, 4)):
        for _ in range(15):
            rows = [tuple(rng.randrange(modulus) for _ in range(dimension))
                    for _ in range(8)]
            full = module(rows, modulus, dimension)
            for i in reversed(range(len(rows))):
                remainder = rows[:i] + rows[i + 1:]
                if rows[i] in module(remainder, modulus, dimension):
                    rows = remainder
            assert len(rows) <= dimension
            assert module(rows, modulus, dimension) == full
            comparisons += 1
    return comparisons


def inspect_simplex_witnesses():
    # The diagonally split square has two open triangles, five open edges,
    # and four vertices. Include every tie and exterior-of-box test point.
    predicates = (
        lambda x, y, b: 0 < x < y < b,
        lambda x, y, b: 0 < y < x < b,
        lambda x, y, b: x == y and 0 < x < b,
        lambda x, y, b: x == 0 and 0 < y < b,
        lambda x, y, b: x == b and 0 < y < b,
        lambda x, y, b: y == 0 and 0 < x < b,
        lambda x, y, b: y == b and 0 < x < b,
        lambda x, y, b: x == 0 and y == 0,
        lambda x, y, b: x == 0 and y == b,
        lambda x, y, b: x == b and y == 0,
        lambda x, y, b: x == b and y == b,
    )
    checks = 0
    for bound in range(1, 17):
        for x, y in product(range(-1, bound + 2), repeat=2):
            count = sum(check(x, y, bound) for check in predicates)
            assert count == int(0 <= x <= bound and 0 <= y <= bound)
            checks += 1
    return checks


def inspect_easy_projection_control():
    tests = 0
    for field_bits, width in ((2, 7), (3, 12)):
        coefficient = sum(1 << (i * field_bits) for i in range(field_bits + 1))
        batch_size = 1 << field_bits
        rows = [
            [(upper << field_bits) ^ (coefficient * low) for low in range(batch_size)]
            for upper in range(1 << (width - field_bits))
        ]
        assert {value for row in rows for value in row} == set(range(1 << width))
        for mask in range(1 << width):
            if mask.bit_count() <= field_bits:
                for row in rows:
                    assert len({value & ~mask for value in row}) == batch_size
                    tests += 1
    return tests


if __name__ == "__main__":
    blocks, rebuilds = inspect_pages()
    claims = inspect_word_claims()
    bases = inspect_sparse_basis()
    simplices = inspect_simplex_witnesses()
    controls = inspect_easy_projection_control()
    print(f"{blocks:,} page blocks, {rebuilds:,} verified rebuilds")
    print(f"{claims:,} projected word verdict tuples, {bases} modular row-basis tests")
    print(f"{simplices:,} simplex-boundary tests, {controls:,} easy projection-control rows")
