"""One exact five-to-five DIMACS growth step with an independent fresh-pivot sign."""

import argparse
from itertools import product
import struct
import subprocess

from five_tick_dimacs_selector import fixed_load_schedules


DIGITS = (0, 2, 4, 6)
DATA = tuple(0x0930 + n for n in DIGITS)
SENTINEL = 0x0939
VARS = range(1, 21)
SPARE = (4, 5, 6, 7, 8, 9, 11, 13, 15, 17)
BASE = b" -1 18 2 0\n18 19 -1 0"
HONEST = b" -20 -1 2 0\n20 18 -1 0\n-20 19 -1 0\n"


def render(index, direction, bits, edited):
    # None requests the parent. False and True are the two successor signs.
    data = bytearray(b"p cnf 19 26\n" if edited is None else b"p cnf 20 27\n")
    for choice in product((0, 1), repeat=3):
        if choice != (1, 0, 0):
            lits = [str(-j if value else j) for j, value in enumerate(choice, 1)]
            data.extend((" ".join(lits) + " 0\n").encode())
    for digit, bit in zip(DIGITS, bits):
        data.extend(f"{' ' if bit else '-'}1{digit} -1 2 0\n".encode())
    for name in SPARE:
        data.extend(f"{name} -1 2 0\n".encode())
    data.extend(b"-18 -19 -1 0\n")
    digits = (DIGITS[index], 9) if not direction else (9, DIGITS[index])
    fields = []
    for sign in (b"", b"-"):
        pair = []
        for digit in digits:
            if (len(data) + len(sign) + 1) % 2:
                data.extend(b" ")
            data.extend(sign + b"1")
            pair.append(len(data) // 2)
            data.extend(bytes((48 + digit, 9)))
        fields.append(pair)
        data.extend(b"-1 0\n")
    data.extend(b"c ")
    data.extend(b"." * (2 * DATA[0] - len(data)))
    for i, bit in enumerate(bits):
        assert len(data) == 2 * DATA[i]
        data.extend(b" \r" if bit else b" -")
        data.extend(b"c " if i < len(bits) - 1 else b"c\n")
    data.extend(b"\n" * (2 * SENTINEL - len(data)))
    assert len(data) == 2 * SENTINEL
    if edited is None:
        extra = len(HONEST) - len(BASE) - 2
        before_zero, zero = BASE.rsplit(b" ", 1)
        data.extend(before_zero + b" " * (extra + 1) + zero + b"\n")
    else:
        data.extend(HONEST if not edited else HONEST.replace(b" -20", b" \r20", 1))
        # The whitespace is a replacement for the minus, preserving byte length.
    return bytes(data), fields


def clause_list(lines):
    clauses = []
    vars_max = expected = None
    for line in lines:
        if not line.strip() or line.startswith("c"):
            continue
        words = line.split()
        if words[0] == "p":
            assert words[:2] == ["p", "cnf"]
            vars_max, expected = map(int, words[2:])
            continue
        *lits, zero = map(int, words)
        assert zero == 0 and len(lits) == len(set(map(abs, lits))) == 3
        clauses.append(tuple(lits))
    assert len(clauses) == len(set(frozenset(row) for row in clauses)) == expected
    assert vars_max == max(abs(v) for row in clauses for v in row)
    return tuple(clauses)


def model_masks():
    positive = {}
    # Truth-table elements encode assignments by their binary index.
    for v in VARS:
        step = 1 << (v - 1)
        chart = ((1 << step) - 1) << step
        size = 2 * step
        while size < 1 << len(VARS):
            chart |= chart << size
            size *= 2
        positive[v] = chart
    full = (1 << (1 << len(VARS))) - 1
    return full, {**positive, **{-k: full ^ col for k, col in positive.items()}}


def projected_sign_truth_table():
    for u, v, p, q in product((False, True), repeat=4):
        for edited in (False, True):
            witness = any((t or u or p) and (not t or v or p) and
                          ((t if edited else not t) or q or p) for t in (False, True))
            assert witness == ((u or v or p) and ((v if edited else u) or q or p))


def main(minisat=None):
    full, mask = model_masks()
    memory = [[], [], []]
    labels = [[], [], []]
    count = yes = 0
    for index, direction, bits in product(range(4), range(2), product((0, 1), repeat=4)):
        files = []
        formulas = []
        for j, stage in enumerate((None, False, True)):
            blob, fields = render(index, direction, bits, stage)
            files.append(blob)
            text = blob.decode("ascii")
            rows = clause_list(text.split("\n"))
            assert rows == clause_list(text.splitlines())
            formulas.append(rows)
            possible = full
            for a, b, c in rows:
                possible &= mask[a] | mask[b] | mask[c]
            padded = blob + b"\0" * (len(blob) % 2)
            words = struct.unpack("<" + "H" * (len(padded) // 2), padded)
            assert 2 ** 15 < 8 * len(blob) + 2 <= 2 ** 16
            u, v = fields[0]
            assert [words[a] for a in fields[1]] == [words[u], words[v]]
            assert {words[u], words[v]} == {DATA[index], SENTINEL}
            answer = words[words[u]] != words[words[v]]
            assert answer == bool(bits[index] ^ bool(stage)) == bool(possible)
            if minisat:
                result = subprocess.run([minisat, "-verb=0"], input=blob, capture_output=True)
                assert result.returncode == (10 if answer else 20), result.stderr
            memory[j].append(words)
            labels[j].append(answer)
            count += 1
            yes += answer
        parent, honest, flip = files
        assert len(honest) == len(flip) == len(parent) + 1
        boundary = parent.index(b"\n") + 1
        assert boundary == honest.index(b"\n") + 1
        assert parent[boundary:2 * SENTINEL] == honest[boundary:2 * SENTINEL]
        assert [(i, a ^ b) for i, (a, b) in enumerate(zip(honest, flip)) if a != b] == [
            (2 * SENTINEL + 1, 32)]
        parent_rows, new_rows, flip_rows = formulas
        assert parent_rows[:-2] == new_rows[:-3] == flip_rows[:-3]
        old_names = {abs(lit) for row in parent_rows for lit in row}
        new_names = {abs(lit) for row in new_rows for lit in row}
        assert old_names == set(range(1, 20)) and new_names == set(range(1, 21))
    for family, outputs in zip(memory, labels):
        print("nonconstant columns and states at depths 1, 2, 3:",
              fixed_load_schedules(family, outputs))
    projected_sign_truth_table()
    print(f"{count} files ({yes} SAT), {len(parent)} -> {len(honest)} bytes, "
          f"single-bit addresses at byte {2 * SENTINEL + 1}; MiniSat {bool(minisat)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minisat", help="optionally check each verdict using this MiniSat executable")
    main(parser.parse_args().minisat)
