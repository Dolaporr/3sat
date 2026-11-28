"""Exclude a seven-step full eight-bit cycle program after two original-word loads.

Use --witnesses to print the rejecting suite and, for a branch, its rejecting
child for every next-instruction effect. The suite masks are physical inputs.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from ramsey_dimacs_word_audit import calculate


# Immediate values occupy operand numbers 0..7. Starting at 8, operands name
# the raw input registers in the order in the selected preload string.
COMPARE, ALU, LOAD, STORE = range(4)
ROWS = range(256)
VALUES = range(8)
ARITHMETIC = {
    (a, b): tuple(calculate(a, b, 3)) + (
        a // b if b else 0, a // b if b else 7, a % b if b else 0, a % b if b else a)
    for a, b in product(VALUES, repeat=2)
}
SUITES = (
    (
        46, 55, 71, 75, 79, 83, 85, 91, 93, 94, 95, 103, 107, 108, 113, 117,
        118, 119, 121, 122, 123, 125, 141, 149, 150, 154, 162, 165, 166, 170, 171, 173,
        177, 183, 187, 189, 197, 198, 199, 202, 203, 207, 212, 214, 215, 218, 221, 222,
        227, 230, 233, 235, 236, 237, 238, 239, 242, 245, 246, 249, 251, 253, 254, 255,
    ),
    (
        23, 42, 53, 58, 69, 81, 85, 86, 87, 89, 93, 94, 95, 99, 107, 109,
        111, 115, 118, 121, 125, 143, 154, 155, 158, 163, 169, 170, 171, 172, 174, 178,
        179, 181, 182, 183, 184, 186, 187, 188, 190, 198, 205, 209, 210, 213, 214, 215,
        216, 217, 219, 220, 221, 223, 227, 229, 232, 235, 238, 239, 247, 251, 253, 254,
    ),
)

# Witness 0 leaves just these effects in the exhaustive list. A LOAD here is
# always the direct load of the one original word not yet present.
FIRST_SURVIVORS = {
    "01": {(COMPARE, 1, 4, 9), (COMPARE, 1, 5, 8), (LOAD, 0, 2, 0)},
    "02": {(COMPARE, 1, 1, 9), (LOAD, 0, 1, 0)},
    "12": {(COMPARE, 1, 1, 9), (LOAD, 0, 0, 0)},
    "012": {(COMPARE, 1, 1, 10)},
}
COUNTS = {"01": 502, "02": 445, "12": 445, "012": 730}


def distinct_effects(loaded):
    """Compare effects on all 256 inputs, independently of the smaller witnesses."""
    memory = [bytes((row >> (3 * j)) & 7 for row in ROWS) for j in VALUES]
    operands = [bytes([v]) * len(ROWS) for v in VALUES]
    operands += [memory[int(digit)] for digit in loaded]
    seen = set()
    actions = []

    def include(kind, opcode, left, right, effect):
        if effect not in seen:
            seen.add(effect)
            actions.append((kind, opcode, left, right))

    for left, a in enumerate(operands):
        for right, b in enumerate(operands):
            for opcode in range(3):
                cut = bytes((x == y if opcode == 0 else x < y if opcode == 1
                             else (x ^ 4) < (y ^ 4)) for x, y in zip(a, b))
                # Swapping the freely chosen successors implements the complement.
                if cut[0]:
                    cut = bytes(1 - bit for bit in cut)
                include(COMPARE, opcode, left, right, ("partition", cut))
    for left, a in enumerate(operands):
        for right, b in enumerate(operands):
            for opcode in range(24):
                column = bytes(ARITHMETIC[pair][opcode] for pair in zip(a, b))
                include(ALU, opcode, left, right, ("register", column))
    for left, addresses in enumerate(operands):
        column = bytes(memory[address][r] for r, address in enumerate(addresses))
        include(LOAD, 0, left, 0, ("register", column))
    for left, addresses in enumerate(operands):
        for right, data in enumerate(operands):
            changed = tuple(
                bytes(value if address == j else cell[r]
                      for r, (address, value) in enumerate(zip(addresses, data)))
                for j, cell in enumerate(memory))
            include(STORE, 0, left, right, ("memory", changed))
    assert len(actions) == COUNTS[loaded]
    return actions


def replay(executable, directory, loaded, verbose):
    fuel = 6 - len(loaded)  # Steps remaining after the listed next instruction.
    pending = distinct_effects(loaded)
    rejections = []
    counts = []
    for suite_number, rows in enumerate(SUITES):
        assert len(rows) == len(set(rows)) == 64 and all(row in ROWS for row in rows)
        if not pending:
            break
        filename = directory / f"actions-{loaded}-{suite_number}.txt"
        filename.write_text("".join(" ".join(map(str, a)) + "\n" for a in pending))
        answer = subprocess.run([str(executable), str(fuel), loaded, str(filename),
                                 *map(str, rows)], capture_output=True, text=True, check=True)
        reports = {}
        for line in answer.stdout.splitlines():
            k, op, a, b, reason = line.split()
            action = tuple(map(int, (k, op, a, b)))
            assert action not in reports
            reports[action] = reason
        assert set(reports) == set(pending)
        for action, reason in reports.items():
            if reason == "survives":
                continue
            assert reason in (("true-child", "false-child") if action[0] == COMPARE
                              else ("no-suffix", "indistinguishable"))
            if verbose:
                rejections.append((loaded, action, suite_number, reason))
        pending = [action for action in pending if reports[action] == "survives"]
        counts.append(len(pending))
        if suite_number == 0:
            assert set(pending) == FIRST_SURVIVORS[loaded]
    assert not pending, (loaded, pending)
    return loaded, COUNTS[loaded], counts, rejections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true")
    args = parser.parse_args()
    # These three fibres also contain all six destructive-write witnesses.
    fibres = {row for row in ROWS if any((row >> (3 * j)) & 7 == 3 for j in range(3))}
    suffix_rows = set().union(*SUITES)
    shared = fibres | suffix_rows
    covers = sum(all((row >> j | row >> ((j + 1) % 8)) & 1 for j in range(8))
                 for row in shared)
    assert (len(fibres), len(suffix_rows), len(shared), covers) == (109, 104, 155, 44)
    source = Path(__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        binary = directory / "suffix"
        subprocess.run(["c++", "-O3", "-std=c++20", str(source), "-o", str(binary)],
                       check=True)
        with ThreadPoolExecutor(max_workers=4) as workers:
            jobs = [workers.submit(replay, binary, directory, loaded, args.witnesses)
                    for loaded in COUNTS]
            for job in jobs:
                loaded, count, remaining, certificates = job.result()
                print(f"Preloaded {loaded}: {count} next effects, survivors by suite {remaining}")
                for row in certificates:
                    print(*row)
    print("No seven-step continuation exists after two distinct initial loads."
          " The independent all-three-word test also excludes four further ticks.")
    print("The two suffix suites and the three initial fibres use 155 masks in total,"
          " including 44 covers.")


if __name__ == "__main__":
    main()
