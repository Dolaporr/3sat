"""Exclude seven instructions after a first LOAD of the middle word y.

Every row is in the full seven-to-eight-bit gap-zero XOR image. Its low
word ranges over 0,3,5,6, independently of y (0..7) and z (0..3).
"""

from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from eight_cycle_suffix_exhaustion import ALU, ARITHMETIC, LOAD, STORE
from small_cyclic_selector_clock import cover


Y = 8  # Operand numbers 0..7 denote immediates; 8 denotes the preloaded register.
LOW = (0, 1, 2, 3)
HIGH = (4, 5, 6, 7)
SLICES = (LOW, HIGH, (1, 7), (2, 5), (2, 7), (3, 6))

# Output tuples f(y) on each indicated slice. Identical tuples from different
# instructions give identical registers on every concrete row of that slice.
EXTRA_COLUMNS = {
    (1, 7): {(6, 4)},
    (2, 5): {(0, 1), (0, 3), (0, 4), (0, 5), (0, 7), (1, 0), (1, 2), (1, 4),
             (1, 6), (2, 0), (2, 1), (2, 4), (2, 7), (3, 4), (3, 6), (4, 6),
             (4, 7), (6, 7), (7, 0), (7, 4)},
    (2, 7): {(3, 6), (4, 6), (4, 7), (5, 0), (6, 1), (6, 3)},
    (3, 6): {(5, 0), (6, 1)},
    HIGH: {(1, 1, 1, 0)},
}


def rows_on(ys):
    return [x + 8*y + 64*z for x, y, z in product((0, 3, 5, 6), ys, range(4))]


def operand(n, y):
    return y if n == Y else n


def hard_unary_actions():
    # An instruction on two immediates produces an already available literal.
    # Enumerate the remaining cases, including both operand orders and y op y.
    columns = {}
    for left, right in product(range(9), repeat=2):
        if Y not in (left, right):
            continue
        for op in range(24):
            col = tuple(ARITHMETIC[operand(left,y), operand(right,y)][op] for y in range(8))
            columns.setdefault(col, (ALU, op, left, right))
    assert len(columns) == 161
    witnesses = {}
    count = 0
    for col, action in columns.items():
        if any(len({col[y] for y in ys}) == 1 or all(col[y] == y for y in ys) for ys in SLICES):
            continue
        count += 1
        for ys, patterns in EXTRA_COLUMNS.items():
            small = tuple(col[y] for y in ys)
            if small in patterns:
                witnesses.setdefault((ys, small), action)
                break
        else:
            raise AssertionError(f'Unaccounted unary column {col}')
    assert count == 40
    return witnesses


def test_nonarithmetic():
    # A fixed branch outcome on an entire failing slice gains nothing there.
    for op, a, b in product(range(3), range(9), range(9)):
        cut = []
        for y in range(8):
            u, v = operand(a,y), operand(b,y)
            cut.append((u == v, u < v, (u^4) < (v^4))[op])
        assert any(len({cut[y] for y in half}) == 1 for half in (LOW, HIGH))

    all_rows = set(rows_on(range(8)))
    assert len(all_rows) == 128
    for address, value in product(range(9), repeat=2):
        if address not in (0, 2, Y):
            continue  # These six fixed-address STORE families are replayed on HIGH.
        # The source rows have opposite verdicts. Both keep the preloaded y=2
        # and, once the differing word is overwritten, have identical memory.
        i, j = (80, 85) if address == 0 else (21, 85)
        assert i in all_rows and j in all_rows and cover(i, 8) != cover(j, 8)
        images = []
        for row in (i, j):
            mem = [(row >> (3*k)) & 7 for k in range(8)]
            assert mem[1] == 2
            mem[operand(address, 2)] = operand(value, 2)
            images.append(mem)
        assert images[0] == images[1]
    # LOAD(1) and loads from fixed scratch cells add nothing. On HIGH, LOAD(y)
    # also reads a zero scratch cell, because no STORE preceded it.
    for addr in (1, 3, 4, 5, 6, 7, Y):
        for row in rows_on(HIGH):
            y = (row >> 3) & 7
            value = (row >> (3*operand(addr, y))) & 7
            assert value == (y if addr == 1 else 0)


def verify(binary, work):
    from eight_cycle_xor_transfer import PAIR_ROWS

    test_nonarithmetic()
    cases = []
    for ys in SLICES:
        # This repeated LOAD leaves the y-only register environment unchanged.
        cases.append((rows_on(ys), [(LOAD, 0, 1, 0)]))
    extra = hard_unary_actions()
    for ys in EXTRA_COLUMNS:
        actions = [a for (slice_y, _), a in extra.items() if slice_y == ys]
        for i in range(0, len(actions), 4):
            cases.append((rows_on(ys), actions[i:i+4]))
    for address in (1, 3, 4, 5, 6, 7):
        cases.append((rows_on(HIGH), [(STORE, 0, address, v) for v in range(9)]))
    # The two possible second direct reads of a fresh input word.
    for address, name in ((0, '01'), (2, '12')):
        cases.append((PAIR_ROWS[name], [(LOAD, 0, address, 0)]))

    def reject(item):
        case, (rows, actions) = item
        assert len(rows) == len(set(rows)) <= 64 and set(rows) <= set(rows_on(range(8)))
        path = work / f'middle-{case}.txt'
        path.write_text(''.join(' '.join(map(str, a))+'\n' for a in actions))
        result = subprocess.run([str(binary), '5', '1', str(path), *map(str, rows)],
                                check=True, capture_output=True, text=True)
        reports = [line.split() for line in result.stdout.splitlines()]
        assert len(reports) == len(actions)
        for fields, action in zip(reports, actions):
            assert tuple(map(int,fields[:4])) == action
            assert fields[4] in ('no-suffix', 'indistinguishable'), (action, fields[4])

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(reject, enumerate(cases)))
    print(f'First LOAD y excluded for every second instruction. '
          f'161 unary columns, with 40 charged to {len(extra)} slice patterns; '
          'all 81 STORE operand pairs covered.')


def main():
    source = Path(__file__).with_name('eight_cycle_suffix_exhaustion.cpp')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        binary = work / 'suffix-engine'
        subprocess.run(['c++', '-O3', '-std=c++20', str(source), '-o', str(binary)], check=True)
        verify(binary, work)


if __name__ == '__main__':
    main()
