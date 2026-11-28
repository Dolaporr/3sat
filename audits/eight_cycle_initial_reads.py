"""Exhaust the first two ticks of a putative seven-tick eight-bit cycle program
whenever its first two operations are not two distinct direct input loads.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
import tempfile


COMPACT_FIBERS = (
    (11, 19, 27, 35, 43, 51, 59, 67, 75, 83, 91, 99, 115, 123, 131,
     139, 147, 155, 163, 179, 187, 195, 203, 211, 219, 227, 235, 243),
    (26, 27, 30, 88, 89, 90, 91, 94, 95, 155, 157, 159, 217, 218,
     219, 220, 221, 223),
    (194, 202, 203, 205, 207, 208, 209, 210, 212, 213, 216, 217, 218,
     219, 220, 226, 227, 228, 230, 233, 235, 243, 249, 255),
)


def cover(row):
    return all(row & ((1 << i) | (1 << ((i+1) % 8))) for i in range(8))


def word(row, i):
    return (row >> (3*i)) & 7


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument('--compact', action='store_true',
                         help='check the specified 58-mask witness')
    sources.add_argument('--rows-json', type=Path,
                         help='check three supplied lists, one per pinned word')
    args = parser.parse_args()
    if args.rows_json:
        fibers = json.loads(args.rows_json.read_text())
    elif args.compact:
        fibers = COMPACT_FIBERS
    else:
        fibers = [tuple(row for row in range(256) if word(row, p) == 3) for p in range(3)]
    assert len(fibers) == 3
    for pinned, rows in enumerate(fibers):
        assert 0 < len(rows) == len(set(rows)) <= 64
        assert all(type(row) is int and 0 <= row < 256 and word(row, pinned) == 3
                   for row in rows)
    union = set().union(*fibers)
    if args.compact:
        assert (len(union), sum(map(cover, union))) == (58, 11)
    # Opposite verdicts with the displayed pinned word equal to three and the
    # overwritten word the only difference: even unlimited remaining time fails.
    witnesses = (((0, 1), (67, 91)), ((0, 2), (27, 91)),
                 ((1, 0), (88, 91)), ((1, 2), (26, 218)),
                 ((2, 0), (208, 213)), ((2, 1), (194, 218)))
    for (pinned, overwritten), (left, right) in witnesses:
        assert left in fibers[pinned] and right in fibers[pinned]
        assert word(left, pinned) == word(right, pinned) == 3
        assert all(word(left, i) == word(right, i) for i in range(3) if i != overwritten)
        assert cover(left) != cover(right)

    # After one read on the fiber, no input information is left in registers.
    # A single store may rewrite the known word or touch one of five scratch cells.
    one_store = [(pinned, address, value) for pinned in range(3)
                 for address in (pinned, *range(3, 8)) for value in range(8)]

    # If neither step read input, any initial input write is globally fatal.
    # At most two scratch cells can have nonzero values after the prefix.
    two_stores = [(0,)]
    two_stores += [(0, a, v) for a in range(3, 8) for v in range(1, 8)]
    two_stores += [(0, a, u, b, v) for a, b in combinations(range(3, 8), 2)
                   for u, v in product(range(1, 8), repeat=2)]
    assert len(one_store) == 144 and len(two_stores) == 526

    source = Path(__file__).with_suffix('.cpp')
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / 'five-step-suffix'
        subprocess.run(['c++', '-std=c++20', '-O3', str(source), '-o', str(binary)], check=True)

        def reject(case):
            command = [str(binary), *map(str, case)]
            if args.compact or args.rows_json:
                command += ['--rows', *map(str, fibers[case[0]])]
            outcome = subprocess.run(command, check=False)
            if outcome.returncode != 0:
                raise AssertionError(f'Five-step exclusion failed: {case}, exit {outcome.returncode}')

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(reject, dict.fromkeys(one_store + two_stores)))
    print('Five ticks excluded on all 144 pinned one-store cases and 526 initial scratch dictionaries.')
    print(f'All six destructive-write pairs occur in the {len(union)}-mask union.')


if __name__ == '__main__':
    main()
