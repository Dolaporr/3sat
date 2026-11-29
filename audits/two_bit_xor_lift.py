"""Exact finite clocks for every Boolean function of two two-bit RAM words.

With --jobs J, distribute the sixth-instruction search across J processes.
A bit in a Python integer denotes one of the 65,536 possible truth tables.
No precomputed certificates or third-party modules are used.
"""
import argparse
from functools import lru_cache
from itertools import product
from multiprocessing import Pool
from split_word_sat_adaptive_audit import Machine

TABLE_COUNT = 1 << 16
EVERY_TABLE = (1 << TABLE_COUNT) - 1
ROWS = (1 << 16) - 1


def column_for_truth_bit(row):
    # The row alternates between blocks of zeros and ones in truth-table order.
    span = 1 << row
    repetitions = EVERY_TABLE // ((1 << (2 * span)) - 1)
    return repetitions * (((1 << span) - 1) << span)


TRUTH_BITS = tuple(column_for_truth_bit(i) for i in range(16))


@lru_cache(maxsize=8000)
def compatible(zeros, ones):
    if zeros & ones:
        return 0
    choices = EVERY_TABLE
    bits = zeros | ones
    while bits:
        low = bits & -bits
        bits ^= low
        with_bit = TRUTH_BITS[low.bit_length() - 1]
        choices &= with_bit if low & ones else EVERY_TABLE ^ with_bit
    return choices


class Clock:
    def __init__(self, lift):
        rows = [(i % 4, (i >> 2) % 4, i >> 4, 0) for i in range(32 if lift else 16)]
        self.m = Machine(2, rows)
        self.m.memory = tuple(zip(*rows))
        self.m.operations += (lambda a, b: a // b if b else 0,
                              lambda a, b: a // b if b else 3,
                              lambda a, b: a % b if b else 0,
                              lambda a, b: a % b if b else a)
        self.lift = lift

    @lru_cache(maxsize=5000)
    def numerical_results(self, u, v):
        return {tuple(op(a, b) & 3 for a, b in zip(u, v)) for op in self.m.operations}

    @lru_cache(maxsize=4000)
    def all_numerical(self, registers):
        words = self.m.constants + registers
        values = set()
        for u, v in product(words, repeat=2):
            values.update(self.numerical_results(u, v))
        return values

    @lru_cache(maxsize=55000)
    def tables_for_verdicts(self, domain, yes):
        no = domain ^ yes
        ones = (yes | (no >> 16)) & ROWS
        zeros = (no | (yes >> 16)) & ROWS
        return compatible(zeros, ones)

    @lru_cache(maxsize=30000)
    def one_tick(self, domain, registers):
        if self.lift:
            paired = (domain >> 16) & domain
            if paired:
                separated = 0
                for v in registers:
                    separated |= sum(1 << i for i in range(16) if v[i] != v[i + 16])
                if paired & ~separated:
                    return 0
        feasible = 0
        for cut in self.m.cuts(registers):
            yes = domain & cut
            feasible |= self.tables_for_verdicts(domain, yes)
            feasible |= self.tables_for_verdicts(domain, domain ^ yes)
        return feasible

    def choices(self, domain, registers, memory, ticks):
        # Restrict each branch to the inputs that actually reach it.
        branches = {min(cut & domain, domain ^ (cut & domain))
                    for cut in self.m.cuts(registers)}
        for first in sorted(branches - {0}):
            yield 'branch', first
        words = self.m.constants + registers
        fetched = {self.m.load(memory, address) for address in words}
        for result in sorted((self.all_numerical(registers) | fetched).difference(words)):
            yield 'word', result
        if ticks >= 3:
            # A store needs a later load and a branch inspecting its result.
            changed = {self.m.store(memory, a, v) for a, v in product(words, repeat=2)}
            for updated in sorted(changed - {memory}):
                yield 'store', updated

    def follow(self, action, domain, registers, memory, ticks, already=0):
        kind, value = action
        if kind == 'word':
            return self.solve(domain, tuple(sorted(registers + (value,))), memory, ticks - 1)
        if kind == 'store':
            return self.solve(domain, registers, value, ticks - 1)
        left = self.solve(value, registers, memory, ticks - 1)
        if not left & ~already:
            return 0
        return left & self.solve(domain ^ value, registers, memory, ticks - 1)

    @lru_cache(maxsize=12000)
    def solve(self, domain, registers, memory, ticks):
        feasible = self.one_tick(domain, registers)
        if ticks == 1 or feasible == EVERY_TABLE:
            return feasible
        for action in self.choices(domain, registers, memory, ticks):
            feasible |= self.follow(action, domain, registers, memory, ticks, feasible)
        return feasible

    def short_clock(self, ticks):
        feasible = 0
        for i in range(3 if self.lift else 2):
            feasible |= self.solve(self.m.domain, (self.m.memory[i],), self.m.memory, ticks - 1)
        return feasible


def sixth_job(task):
    root, action = task
    search = Clock(True)
    m = search.m
    return search.follow(action, m.domain, (m.memory[root],), m.memory, 5)


def sixth_clock(jobs):
    search = Clock(True)
    m = search.m
    tasks = []
    feasible = 0
    for root in range(3):
        regs = (m.memory[root],)
        feasible |= search.one_tick(m.domain, regs)
        tasks.extend((root, a) for a in search.choices(m.domain, regs, m.memory, 5))
    with Pool(processes=jobs, maxtasksperchild=2) as pool:
        for reached in pool.imap_unordered(sixth_job, tasks):
            feasible |= reached
    return feasible


def run(args):
    base = {0: 1 | (1 << (TABLE_COUNT - 1))}
    base[1] = base[0]
    lift = {0: 0, 1: 0}
    for ticks in range(2, 6):
        base[ticks] = Clock(False).short_clock(ticks)
        lift[ticks] = Clock(True).short_clock(ticks)
        print('clock, base, lifted:', ticks, base[ticks].bit_count(), lift[ticks].bit_count(), flush=True)
    assert [base[t].bit_count() for t in range(2, 6)] == [22, 72, 4604, 64874]
    assert [lift[t].bit_count() for t in range(2, 6)] == [2, 2, 26, 74]
    if not args.short:
        lift[6] = sixth_clock(args.jobs)
        assert lift[6].bit_count() == 8194
        print('clock 6, base 65536 by binary search, lifted', lift[6].bit_count())
    for ticks in sorted(set(lift) - {0, 1}):
        assert not lift[ticks] & ~base[ticks - 1]
    harder = base[3] & ~base[2] & ~lift[5]
    assert harder == sum(1 << f for f in (242, 254, 65281, 65293))
    print('Every checked lifted table costs at least one additional tick.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--short', action='store_true', help='check through clock five only')
    parsed = parser.parse_args()
    if parsed.jobs < 1:
        parser.error('--jobs must be positive')
    run(parsed)
