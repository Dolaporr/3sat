#!/usr/bin/env python3
"""Replay the unrestricted RAM lower bound on the actual polynomial image."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

from small_cyclic_selector_clock import cover
from eight_cycle_initial_reads import COMPACT_FIBERS


TABLE = (
  7, 252, 16, 40, 19, 236, 75, 83, 195, 198, 154, 159, 141, 163, 203, 194,
  115, 155, 229, 81, 100, 197, 64, 160, 164, 35, 26, 112, 168, 146, 132, 77,
  220, 53, 138, 92, 142, 226, 30, 207, 157, 89, 126, 107, 133, 93, 86, 91,
  242, 59, 41, 27, 216, 95, 122, 87, 139, 46, 90, 85, 47, 123, 94, 119,
  51, 228, 241, 233, 202, 209, 210, 99, 11, 67, 212, 88, 184, 17, 71, 66,
  230, 153, 185, 205, 208, 247, 222, 219, 243, 249, 238, 223, 179, 253, 250, 171,
  0, 227, 248, 69, 54, 144, 162, 147, 124, 131, 254, 187, 43, 245, 218, 255,
  25, 79, 31, 114, 224, 221, 190, 215, 217, 211, 246, 213, 34, 235, 234, 237,
)
WITNESS = (
  31, 43, 46, 47, 53, 54, 59, 69, 71, 75, 83, 90, 91, 92, 93, 94,
  95, 99, 115, 119, 122, 123, 138, 139, 142, 154, 155, 157, 159, 168, 171, 184,
  185, 187, 197, 198, 202, 207, 209, 210, 212, 215, 216, 219, 222, 223, 229, 230,
  233, 234, 235, 237, 238, 241, 242, 245, 246, 247, 248, 250, 252, 253, 254, 255,
)


def coefficients(table):
    values = list(table)
    for j in range(7):
        for row in range(128):
            if row & (1 << j):
                values[row] ^= values[row ^ (1 << j)]
    return values


def boundary(x, n):
    if all(x & (3 << i) for i in range(n-1)):
        return x & 1, x >> (n-1)
    return None


def main():
    assert len(TABLE) == len(set(TABLE)) == 128 and max(TABLE) < 256 and min(TABLE) >= 0
    assert all(cover(x, 7) == cover(y, 8) for x, y in enumerate(TABLE))
    assert all(boundary(x, 7) == boundary(y, 8) for x, y in enumerate(TABLE))
    coef = coefficients(TABLE)
    assert coefficients(coef) == list(TABLE)
    assert max(i.bit_count() for i, coefficient in enumerate(coef) if coefficient) == 5
    assert len(WITNESS) == len(set(WITNESS)) == 64
    fibers = set().union(*COMPACT_FIBERS)
    assert len(fibers) == 58
    needed = fibers | set(WITNESS)
    assert needed <= set(TABLE) and len(needed) == 94 and sum(cover(v, 8) for v in needed) == 25

    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        binary = directory / 'suffix'
        source = Path(__file__).with_name('eight_cycle_suffix_exhaustion.cpp')
        subprocess.run(['c++', '-O3', '-std=c++20', str(source), '-o', str(binary)], check=True)
        # The bitwise AND of the two immediate zeros yields the already present
        # zero register. This initializes the desired state; all five suffix
        # ticks are still granted after the original two direct loads.
        same_state = directory / 'state.txt'
        same_state.write_text('1 0 0 0\n')

        def check_pair(pair):
            cmd = [str(binary), '5', pair, str(same_state), *map(str, WITNESS)]
            result = subprocess.run(cmd, capture_output=True, text=True, check=True)
            assert result.stdout.strip() == '1 0 0 0 no-suffix', (pair, result.stdout)
            return pair

        with ThreadPoolExecutor(max_workers=3) as pool:
            assert list(pool.map(check_pair, ['01', '02', '12'])) == ['01', '02', '12']
    print('Degree five, 128 distinct images, all three five-step suffixes excluded on 64 image rows.')
    print('The 94 image witnesses include every compact prefix test. The block rule preserves both exposed endpoints on every covered path.')


if __name__ == '__main__':
    main()
