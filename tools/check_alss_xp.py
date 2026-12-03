#!/usr/bin/env python3
"""Reproduce the Batch 12 Lean and independently interpreted LOAD evidence."""
import argparse
from hashlib import sha256
from itertools import islice, product
import json
from math import isqrt
from pathlib import Path
import platform
from time import monotonic

from check_six_slot_native_carry import ROOT, SOURCES, verify

UPSTREAM = "33e94a056031fc22967346cd5bc6ea477d7ba07d"
BASE = "315ffb310199058ce7d4cb195715025518d3bbcb"
MODULE = "SixSlotNativeCarry.AlssXP"
LEAN = ROOT / "SixSlotNativeCarry/AlssXP.lean"
THEOREMS = tuple(f"{MODULE}.{name}" for name in (
    "self_stamp", "passes", "alssXP_delay_bound", "delay_in_input_bits",
    "header_dependent_two_loads", "unit_step_distinguishes",
))

HEADER = b"p cnf 808 13 \n"
FLIP = (b"  8   80  88 0 \n", b" -8  -80 -88 0 \n")
FORCING = tuple((v, a, b) for v in (8, 80, 88) for a, b in
                product((800, -800), (808, -808)))
FORCING_LINES = tuple(f"{v:3d}{a:6d}{b:6d} 0\n".encode("ascii") for v, a, b in FORCING)


def dimacs_word_reader(width, peer):
    """Random access to the sparsely represented ASCII file, packed little-endian."""
    size = (1 << (width - 16)) // 8
    word_bytes = width // 8
    prefix = HEADER.ljust(word_bytes) + FLIP[peer] + b"".join(FORCING_LINES[:-1])
    suffix = FORCING_LINES[-1]

    def word(address):
        start = address * word_bytes
        if start >= size:
            return 0
        stop = min(start + word_bytes, size)
        data = bytearray(b" " * (stop - start))
        for at, chunk in ((0, prefix), (size - len(suffix), suffix)):
            lo, hi = max(start, at), min(stop, at + len(chunk))
            if lo < hi:
                data[lo - start:hi - start] = chunk[lo - at:hi - at]
        return int.from_bytes(data, "little")

    return word


def audit_dimacs():
    for peer, clause in enumerate(FLIP):
        v, declared = map(int, HEADER.split()[2:])
        clauses = [tuple(map(int, line.split()[:-1])) for line in (clause, *FORCING_LINES)]
        assert declared == len(clauses)
        assert all(len(c) == 3 and len(set(map(abs, c))) == 3 and
                   all(0 < abs(x) <= v for x in c) for c in clauses)
        variables = sorted({abs(x) for c in clauses for x in c})
        verdict = any(all(any(assignment[abs(x)] == (x > 0) for x in c) for c in clauses)
                      for bits in product((False, True), repeat=len(variables))
                      for assignment in (dict(zip(variables, bits)),))
        assert verdict == (peer == 0)


def alss_xp(initial, q, k, p=0):
    """Interpret LOAD, raw clear, cursor stamp, ALU using sparse writes."""
    writes = {}
    while True:
        x = writes[p] if p in writes else initial(p)
        yield p, x
        writes[x] = 0
        writes[p] = p
        p = (x - k) % q


def pass_reply(q, k, j):
    completed = (isqrt(8*j+1)-1)//2
    i = j - completed*(completed+1)//2
    address = q - (i+1)*k
    return address, address if i < completed else 0


def audit_native():
    rows = []
    for width in (256, 272, 288):
        q = 1 << width
        left, right = (dimacs_word_reader(width, peer) for peer in range(2))
        header = left(0)
        assert header == right(0) and left(1) != right(1)
        for k in (1, 3, 7, 15):
            expected = [(0, header), (header-k, 0)]
            expected.extend(pass_reply(q, k, j) for j in range(4094))
            for initial in (left, right):
                assert list(islice(alss_xp(initial, q, k), 4096)) == expected
            rows.append(dict(width=width, step=k, common_loads=4096))
        k = header - 1
        two = [list(islice(alss_xp(initial, q, k), 2)) for initial in (left, right)]
        assert two == [[(0, header), (1, left(1))], [(0, header), (1, right(1))]]
        rows.append(dict(width=width, step=k, step_depends_on_header=True,
                         first_different_load=2, traces=[[list(e) for e in trace] for trace in two]))
    return rows


def audit_unit_steps():
    summaries = []
    for q in (4, 8):
        # Visit every safe RAM image at width two. At width three cover all
        # images supported on the two input cells, with the exterior blank.
        cells = q if q == 4 else 2
        alphabet = (0, *range(2, q))
        examined = maximum = 0
        for memory in product(alphabet, repeat=cells):
            left = lambda a: memory[a] if a < cells else 0
            edit = (left(1)+1) % q
            right = lambda a: edit if a == 1 else left(a)
            for count, (x, y) in enumerate(zip(alss_xp(left, q, 1), alss_xp(right, q, 1)), 1):
                assert count <= 2*q*(q+1)+q+1
                if x != y:
                    assert x == (1, left(1)) and y == (1, edit)
                    break
            maximum = max(maximum, count)
            examined += 1
        summaries.append(dict(modulus=q, variable_cells=cells, examined=examined,
                              maximum_first_different_load=maximum))
    return summaries


def schedule_matrix():
    results = {
        "alssPX": (("LOAD", "cursor STORE", "raw STORE", "ALU"), "PR #4 runtime exclusion"),
        "alssXP": (("LOAD", "raw STORE", "cursor STORE", "ALU"), "Batch 12 pair delay and unit-step read"),
        "aslsLSAS": (("LOAD", "cursor STORE", "ALU", "raw STORE"), "PR #4 runtime exclusion"),
        "aslsSLSA": (("raw STORE", "LOAD", "cursor STORE", "ALU"), "open in this matrix"),
    }
    return [
        dict(operand_key=[order if order.startswith("alss") else "asls", "p", "c",
                          alu_left, alu_right, opcode], schedule=order, execution_order=sequence,
             scope="D=1, zero marker, p=x=0 initially, fixed negative step magnitude k>0",
             status=status, runtime_excluded=order in ("alssPX", "aslsLSAS"),
             correctness_excluded=False,
             pair_distinguishing_read=("quadratic at k=1" if order == "alssXP" else None))
        for order, (sequence, status) in results.items()
        for alu_left, alu_right, opcode in (("x", "c", "sub"), ("c", "x", "rsub"))
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lean 4.19.0 Lake executable")
    parser.add_argument("--evidence", type=Path, help="write schema-v2 JSON to this path")
    args = parser.parse_args()
    start = monotonic()
    version, reports = verify(args.lake, ((MODULE, LEAN),), THEOREMS)
    audit_dimacs()
    native = audit_native()
    toy = audit_unit_steps()
    print("Matched 12 native traces to the triangular pass formula for 4,096 LOADs each.")
    print(f"Replayed three native two-LOAD witnesses and {sum(r['examined'] for r in toy)} finite unit-step pairs.")
    if args.evidence:
        files = [*(ROOT / "lean" / f"{name}.lean" for name in SOURCES),
                 LEAN, Path(__file__), Path(__file__).with_name("check_six_slot_native_carry.py")]
        evidence = {
            "schema_version": 2, "upstream_revision": UPSTREAM, "base": BASE,
            "scope": "unary x-c p/c, zero marker, native width",
            "working_open_correctness_entries": 104,
            "runtime_seconds": round(monotonic() - start, 3),
            "sorrys": 0, "custom_axioms": 0,
            "tool_versions": {"lean": version, "python": platform.python_version()},
            "source_sha256": {str(p.resolve().relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in files},
            "lean_theorems": {name: reports[name] for name in THEOREMS},
            "schedule_matrix": schedule_matrix(),
            "finite_native": native, "finite_unit_step": toy,
            "reproduction_commands": ["python3 tools/check_alss_xp.py --evidence /tmp/alss-xp.json"],
            "final_evidence_classification": {
                "alssXP_runtime_excluded": False, "alssXP_correctness_excluded": False,
                "verified": "quadratic lower bound on pair delay for fixed positive k; quadratic first distinguishing LOAD at k=1",
                "open": "uniform reachability for k>1, correctness as a general SAT decider",
            },
        }
        args.evidence.write_text(json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    main()
