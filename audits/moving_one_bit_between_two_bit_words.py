"""Keep four independent original bits, now stored in three two-bit words."""
import argparse
from multiprocessing import Pool

from two_bit_xor_lift import Clock, Machine


class SplitLayout(Clock):
    def __init__(self, lift):
        super().__init__(lift)
        rows = [(i & 3, (i >> 2) & 1, (i >> 3) & 1, i >> 4)
                for i in range(32 if lift else 16)]
        ops = self.m.operations
        self.m = Machine(2, rows)
        self.m.memory = tuple(zip(*rows))
        self.m.operations = ops

    def at_five(self):
        m = self.m
        return self.union(self.solve(m.domain, (m.memory[i],), m.memory, 4)
                          for i in range(4 if self.lift else 3))

    @staticmethod
    def union(values):
        result = 0
        for value in values:
            result |= value
        return result


def six_task(item):
    root, action = item
    search = SplitLayout(True)
    m = search.m
    return search.follow(action, m.domain, (m.memory[root],), m.memory, 5)


def signed(x):
    return (x + 2) % 4 - 2


def table_program(x, y, v, z):
    # Each memory index is an actual 2-bit address.
    mem = (x, y, v, z)
    r = mem[0]
    s = mem[r]
    if signed(s) < signed(r):
        left = mem[2]
        right = mem[3]
        return left == right
    if 2 < r:
        other = mem[1]
    else:
        other = mem[3]
    return s == other


def main(jobs, quick):
    base = SplitLayout(False).at_five()
    assert base.bit_count() == 15384
    expected = (6495, 15182, 19513, 26280, 28200,
                37335, 39255, 46022, 50353, 59040)
    assert not (base >> expected[0]) & 1
    for row in range(32):
        x, y, v, z = row & 3, (row >> 2) & 1, (row >> 3) & 1, row >> 4
        logical = not (((x & 1) and y) or ((x in (1, 2)) and v))
        assert table_program(x, y, v, z) == (logical ^ bool(z))
        assert logical == bool((6495 >> (row % 16)) & 1)
    print("base clock five:", base.bit_count(), "tables; verified six-step program for 6495", flush=True)
    if quick:
        return
    search = SplitLayout(True)
    m = search.m
    tasks = []
    for root in range(4):
        regs = (m.memory[root],)
        tasks.extend((root, choice) for choice in search.choices(m.domain, regs, m.memory, 5))
    with Pool(jobs, maxtasksperchild=2) as pool:
        lifted = SplitLayout.union(pool.imap_unordered(six_task, tasks))
    lifted |= SplitLayout.union(search.one_tick(m.domain, (m.memory[i],)) for i in range(4))
    assert lifted.bit_count() == 3322
    assert lifted & ~base == sum(1 << f for f in expected)
    print("lifted clock six:", lifted.bit_count(), "tables; exactly ten outside base clock five")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    main(args.jobs, args.quick)
