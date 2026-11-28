"""Replay the full seven-to-eight gap-zero XOR image, its upper bound, and the
initial states complementary to the middle-word-first audit. Run directly with
Python 3 and a C++20 compiler. The two numerical verdicts are complements:
cover means every cyclic edge has a selected endpoint. SAT means at least one edge has two unselected endpoints.
"""

from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path
import subprocess
import tempfile

from small_cyclic_selector_clock import cover, subdivide


# No five-step continuation works on these physical rows when the two named
# original words have already been loaded. The register order is irrelevant.
PAIR_ROWS = {
    "01": (
        11, 21, 22, 24, 27, 29, 43, 51, 53, 61, 69, 77, 80, 83, 85, 88, 91, 93, 99,
        102, 117, 118, 123, 125, 126, 141, 149, 155, 157, 158, 166, 168, 171, 179,
        181, 182, 184, 187, 198, 208, 211, 213, 214, 216, 219, 221, 227, 235, 251,
        253,
    ),
    "02": (
        5, 21, 27, 29, 54, 69, 72, 85, 86, 88, 91, 93, 94, 99, 102, 107, 110, 115,
        117, 118, 123, 125, 126, 142, 149, 157, 158, 163, 168, 173, 174, 187, 189,
        190, 198, 203, 206, 211, 213, 214, 219, 222, 227, 229, 230, 235, 238, 243,
        246, 248, 251, 253,
    ),
    "12": (
        0, 21, 22, 30, 43, 45, 53, 64, 78, 80, 83, 85, 91, 93, 94, 96, 99, 101, 107,
        109, 110, 112, 115, 117, 118, 123, 126, 139, 142, 147, 150, 155, 158, 163,
        165, 168, 171, 173, 179, 182, 190, 195, 197, 198, 200, 208, 213, 214, 216,
        219, 222, 227, 230, 235, 237, 238, 245, 246, 248, 251, 253,
    ),
}


def word(row, index):
    return (row >> (3 * index)) & 7


def upper_program(row):
    """Execute the tree in lean/EightCycleArithmeticProgram.lean on its three input words."""
    x, y, z = (word(row, index) for index in range(3))
    ticks = 3

    def compare(truth, alu=0):
        nonlocal ticks
        ticks += 1 + alu
        return truth

    def signed_less(left, right):
        return (left ^ 4) < (right ^ 4)

    def decide_cover():
        if compare(4 < y):
            if compare(signed_less(6, x)):
                if compare(6 == y):
                    return compare(signed_less(x, (4 << z) & 7), 1)
                return compare((6 >> x) < z, 1)
            return compare(((3 + x) & 7) < z, 1)
        if compare(signed_less(z, y)):
            if compare(signed_less(0, x)):
                return compare(((x * y) & 7) == z, 1)
            return compare((x & z) == 1, 1)
        if compare(4 < x):
            return compare(signed_less(1, y)) and compare(2 != z)
        if compare(signed_less(x, y)):
            return compare(signed_less(1, x))
        return compare(signed_less(2, y))

    answer = decide_cover()
    return answer, ticks


def check_image():
    rows = tuple(subdivide(source, 7, 0, "xor") for source in range(128))
    assert len(set(rows)) == 128
    assert set(rows) == {row for row in range(256) if word(row, 0) in (0, 3, 5, 6)}
    times = []
    for source, row in enumerate(rows):
        assert ((row & 1) | ((row >> 2) << 1)) == source
        assert ((row >> 1) & 1) == ((row & 1) ^ ((row >> 2) & 1))
        verdict = cover(source, 7)
        assert cover(row, 8) == verdict
        outcome, ticks = upper_program(row)
        assert outcome == verdict and ticks <= 8
        times.append(ticks)
    assert max(times) == 8
    return frozenset(rows)


def check_destructive_writes(image):
    # Each pair becomes identical if its sole differing input word is erased
    # before reading it. Pinned pairs also test overwriting an unread word.
    witnesses = (
        (0, (80, 85), {1: 2, 2: 1}),
        (1, (67, 91), {0: 3, 2: 1}),
        (2, (21, 85), {1: 2}),
        (2, (27, 91), {0: 3}),
    )
    for varying, (left, right), pins in witnesses:
        assert {left, right} <= image and cover(left, 8) != cover(right, 8)
        assert all(word(left, i) == word(right, i) for i in range(3) if i != varying)
        assert all(word(left, i) == word(right, i) == value for i, value in pins.items())


def check_x_and_scratch(binary, image):
    # On x=3 the entire unpromised x=3 fiber survives subdivision. Every
    # branch/ALU taking only x and immediates is constant there, and M[x]
    # is the zero scratch word at address 3. The five residual ticks are fresh.
    fiber = tuple(row for row in range(256) if word(row, 0) == 3)
    assert len(fiber) == 32 and set(fiber) <= image
    scratch = range(3, 8)
    one_store = {(0, address, value) for address in (0, *scratch) for value in range(8)}
    # Before either tick has read an original word, all writes are constant.
    # Up to two scratch cells may have acquired nonzero values. A scratch write
    # before a direct input read commutes with that read.
    two_stores = {(0,)}
    two_stores.update((0, address, value) for address in scratch for value in range(1, 8))
    two_stores.update((0, a, u, b, v) for a, b in combinations(scratch, 2)
                      for u, v in product(range(1, 8), repeat=2))
    assert len(one_store) == 48 and len(two_stores) == 526

    def reject(case):
        subprocess.run([str(binary), *map(str, case), "--rows", *map(str, fiber)], check=True)

    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(reject, sorted(one_store | two_stores)))


def suffix_reports(binary, directory, name, loaded, rows, actions):
    path = directory / f"{name}.actions"
    path.write_text("".join(" ".join(map(str, a)) + "\n" for a in actions))
    answer = subprocess.run([str(binary), "5", loaded, str(path), *map(str, rows)],
                            capture_output=True, text=True, check=True)
    reports = {}
    for line in answer.stdout.splitlines():
        *raw, outcome = line.split()
        action = tuple(map(int, raw))
        assert action not in reports
        reports[action] = outcome
    assert reports.keys() == set(actions)
    return reports


def check_pairs(binary, directory, image):
    # AND of immediate zeros produces an already available value. This initializes
    # exactly the given preload state, and the replay grants all five suffix ticks.
    inert = (1, 0, 0, 0)

    def reject(pair):
        rows = PAIR_ROWS[pair]
        assert len(rows) == len(set(rows)) and set(rows) <= image
        reports = suffix_reports(binary, directory, f"pair-{pair}", pair, rows, [inert])
        assert reports[inert] == "no-suffix", (pair, reports)

    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(reject, PAIR_ROWS))


def check_z(binary, directory, image):
    # On z=1, a comparison, repeated direct read, or ALU with only z has a
    # known outcome. A store to any literal or z has a known address and data.
    # One of the actions below (store zero into scratch) leaves memory untouched.
    fiber = sorted(row for row in image if word(row, 2) == 1)
    assert len(fiber) == 32
    stores = [(3, 0, address, value) for address, value in product(range(8), repeat=2)]
    reports = suffix_reports(binary, directory, "z-stores", "2", fiber, stores)
    for action, result in reports.items():
        expect = "indistinguishable" if action[2] in (0, 1) else "no-suffix"
        assert result == expect, (action, result)
    # On z in {2,3}, reading M[z] yields z or a zero scratch word. Retain
    # that actual new register throughout the exhaustive continuation test.
    two_values = sorted(row for row in image if word(row, 2) in (2, 3))
    assert len(two_values) == 64
    load_z_address = (2, 0, 8, 0)
    reports = suffix_reports(binary, directory, "z-indirect", "2", two_values, [load_z_address])
    assert reports[load_z_address] == "no-suffix"


def main():
    image = check_image()
    check_destructive_writes(image)
    print("All 128 seven-bit masks subdivide injectively, preserve verdict, and run in at most eight ticks.", flush=True)
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        binaries = []
        for stem in ("eight_cycle_initial_reads", "eight_cycle_suffix_exhaustion"):
            source = Path(__file__).with_name(stem + ".cpp")
            binary = directory / stem
            subprocess.run(["c++", "-O3", "-std=c++20", str(source), "-o", str(binary)], check=True)
            binaries.append(binary)
        initial, suffix = binaries
        check_x_and_scratch(initial, image)
        print("Five ticks fail on the x=3 fiber for every tested one-store and two-scratch-write state.", flush=True)
        check_z(suffix, directory, image)
        print("The z-first register, store, and indirect-read cases fail.", flush=True)
        check_pairs(suffix, directory, image)
        print("Five ticks fail after every pair of distinct original input reads (50, 52, and 61 rows).")


if __name__ == "__main__":
    main()
