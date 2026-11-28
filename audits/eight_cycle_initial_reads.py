"""Exhaust the first two ticks of a putative seven-tick eight-bit cycle program
whenever its first two operations are not two distinct direct input loads.
"""

from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile


def cover(row):
    return all(row & ((1 << i) | (1 << ((i+1) % 8))) for i in range(8))


def word(row, i):
    return (row >> (3*i)) & 7


def main():
    # Opposite verdicts with the displayed pinned word equal to three and the
    # overwritten word the only difference: even unlimited remaining time fails.
    witnesses = (((0, 1), (67, 91)), ((0, 2), (27, 91)),
                 ((1, 0), (88, 91)), ((1, 2), (26, 218)),
                 ((2, 0), (208, 213)), ((2, 1), (194, 218)))
    for (pinned, overwritten), (left, right) in witnesses:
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
            outcome = subprocess.run(command, check=False)
            if outcome.returncode != 0:
                raise AssertionError(f'Five-step exclusion failed: {case}, exit {outcome.returncode}')

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(reject, dict.fromkeys(one_store + two_stores)))
    print('Five ticks excluded on all 144 pinned one-store cases and 526 initial scratch dictionaries.')


if __name__ == '__main__':
    main()
