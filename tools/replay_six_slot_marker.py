#!/usr/bin/env python3
"""Replay the exact sparse DIMACS witness in PR #4 with marker zero or one."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "audits"))
from mod_eight_one_site_trap_audit import build_mod8_dimacs


def witness(width, negative):
    """Return the explicit bytes and total length of the virtually padded input."""
    prefix, sat, unsat, _ = build_mod8_dimacs(2)
    *forcing, suffix = prefix.split(b"\n", 1)[1].splitlines(keepends=True)
    header = b"p cnf 808 13 \n"
    head = header.ljust(width // 8) + (unsat if negative else sat) + b"".join(forcing)
    return head, suffix, 1 << (width - 19)


def word_at(parts, width, address):
    head, suffix, size = parts
    start = address * (width // 8)
    if start >= size:
        return 0
    tail = size - len(suffix)
    data = bytes(
        head[i] if i < len(head) else suffix[i - tail] if i >= tail else 32
        for i in range(start, min(start + width // 8, size))
    )
    return int.from_bytes(data, "little")


def label(parts):
    head, suffix, _ = parts
    header, *lines = (head + suffix).splitlines()
    assert header.split() == [b"p", b"cnf", b"808", b"13"]
    clauses = [tuple(map(int, line.split())) for line in lines]
    assert len(clauses) == 13
    assert all(len(c) == 4 and c[-1] == 0 and len(set(map(abs, c[:3]))) == 3
               and all(1 <= abs(x) <= 808 for x in c[:3]) for c in clauses)
    variables = sorted({abs(x) for clause in clauses for x in clause[:3]})
    for values in product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, values))
        if all(any(assignment[abs(x)] == (x > 0) for x in c[:3]) for c in clauses):
            return True
    return False


def replay(parts, width, k, marker, count):
    q = 1 << width
    writes = {}
    cursor = 0
    rows = []
    for _ in range(count):
        reply = writes[cursor] if cursor in writes else word_at(parts, width, cursor)
        writes[cursor] = cursor
        writes[reply] = marker
        next_cursor = (reply - k) % q
        rows.append((cursor, reply, next_cursor, writes.get(1)))
        cursor = next_cursor
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write the 12-load browser fixture")
    args = parser.parse_args()
    cases = 0
    for width in (256, 272, 288):
        inputs = witness(width, False), witness(width, True)
        assert [label(parts) for parts in inputs] == [True, False]
        head, suffix, size = inputs[0]
        assert inputs[1][1:] == (suffix, size) and len(head) == len(inputs[1][0])
        assert {i // (width // 8) for i, (a, b) in enumerate(zip(head, inputs[1][0]))
                if a != b} == {1}
        q = 1 << width
        for k, marker in product((1, 2, 3, 7, 16, (q - 32) // 16), (0, 1)):
            sat, unsat = (replay(parts, width, k, marker, 2048) for parts in inputs)
            assert sat == unsat
            assert all(row[0] != 1 for row in sat[:6])
            first_write = next((i for i, row in enumerate(sat, 1) if row[3] is not None), None)
            assert first_write == (6 if marker else None)
            cases += 1
    if args.json:
        width = 256
        inputs = witness(width, False), witness(width, True)
        data = {
            "width": width,
            "initial": [hex(word_at(parts, width, 1)) for parts in inputs],
            "modes": [
                [[hex(x) if x is not None else None for x in row]
                 for row in replay(inputs[0], width, 1, marker, 12)]
                for marker in (0, 1)
            ],
        }
        args.json.write_text(json.dumps(data, indent=2) + "\n")
    print(f"PASS: {cases} paired runs, 2,048 LOADs per input")


if __name__ == "__main__":
    main()
