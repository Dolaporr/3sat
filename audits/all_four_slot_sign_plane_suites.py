"""Enumerate all four-slot fitting suites, merging cyclic and acyclic programs.

Compile cyclic_sign_plane_suite_masks.cpp and pass its executable as the
only positional argument. The two operation sets are checked separately.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from split_word_sat_adaptive_audit import Machine

FULL = 65535
LABELS = sum((not ((i % 4) & (i // 4)) and i // 4 != 3) << i for i in range(16))


def downward_closure(possible):
    for i in range(16):
        bit = 1 << i
        for rows in range(65536):
            if rows & bit and possible[rows]:
                possible[rows ^ bit] = 1
    return possible


def predictions(extended):
    machine = Machine(2, [(i % 4, i // 4) for i in range(16)])
    if extended:
        machine.operations += (lambda a, b: a // b if b else 0,
                               lambda a, b: a // b if b else 3,
                               lambda a, b: a % b if b else 0,
                               lambda a, b: a % b if b else a)

    def cuts(regs):
        positive = machine.cuts(regs)
        return positive | {FULL ^ p for p in positive}

    def data(regs, mem, store_allowed):
        words = machine.constants + regs
        loaded = {machine.load(mem, a) for a in words}
        for value in machine.alu(regs) | loaded:
            yield regs + (value,), mem
        if store_allowed:
            for changed in {machine.store(mem, a, v) for a, v in product(words, repeat=2)}:
                yield regs, changed

    out = set()
    for r in machine.memory[:2]:
        first = cuts((r,))
        for regs, mem in data((r,), machine.memory, True):
            now = cuts(regs)
            # Two branch slots after the data slot can short-circuit.
            for a, b in product(now, repeat=2):
                out.update((a & b, a | b))
            # Or use two data slots in succession and one final branch.
            for final_regs, _ in data(regs, mem, False):
                out.update(cuts(final_regs))
            if len(regs) == 1:
                continue
            value = regs[-1]
            for first_cut in first:
                for second_cut in now:
                    out.update((first_cut & second_cut, first_cut | second_cut))
                # A bypass may jump directly to the same final branch. Only
                # overwrite of the input register or a fresh zero register
                # can distinguish its two routes.
                for overwrite, old in ((True, r), (False, machine.constants[0])):
                    joined = tuple(value[i] if first_cut >> i & 1 else old[i] for i in range(16))
                    out.update(cuts((joined,) if overwrite else (r, joined)))
        # A load followed by three guards can select any label of its four values.
        for unary in range(16):
            out.add(sum(((unary >> v) & 1) << i for i, v in enumerate(r)))
    return out


def loop_example(i):
    r, s = 0, 0
    mem = (i % 4, i // 4, 0, 0)
    seen = set()
    while (r, s) not in seen:
        seen.add((r, s))
        r = mem[r]
        if r == s:
            return False
        s = int(r != 3)
        if r == 0:
            return True
    return None


def classify(binary, extended, directory):
    output_file = directory / 'masks.bin'
    subprocess.run([str(binary), str(int(extended)), str(output_file)], check=True)
    loops = downward_closure(bytearray(output_file.read_bytes()))
    assert len(loops) == 65536
    acyclic = bytearray(65536)
    values = predictions(extended)
    for table in values:
        acyclic[FULL ^ LABELS ^ table] = 1
    downward_closure(acyclic)
    good = bytearray(a | b for a, b in zip(loops, acyclic))
    minimal = [s for s in range(65536) if not good[s] and
               all(good[s ^ (1 << i)] for i in range(16) if s & (1 << i))]
    six = [s for s in minimal if s.bit_count() == 6]
    rescued = [s for s in range(65536) if good[s] and not acyclic[s]]
    assert len(values) == (1688 if extended else 1494)
    expected = [5570, 5572, 5576, 5584, 6080, 21952]
    assert six == (expected if extended else sorted(expected + [7048]))
    assert all(s.bit_count() >= 6 for s in minimal)
    assert rescued == [15014, 15078, 47782, 47846]
    assert all(loop_example(i) == bool(LABELS & (1 << i)) for i in range(16) if 47846 & (1 << i))
    assert sum(good) == (60479 if extended else 59913)
    print('extended:', extended, 'fitted suites:', sum(good), 'minimum masks:', six)
    print('inclusion-minimal unfit by size:', sorted(Counter(s.bit_count() for s in minimal).items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cyclic_checker', type=Path)
    binary = parser.parse_args().cyclic_checker.resolve()
    with TemporaryDirectory() as tmp:
        for extended in (False, True):
            classify(binary, extended, Path(tmp))
