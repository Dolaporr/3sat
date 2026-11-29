#!/usr/bin/env python3
"""
Executable audit for excluding the two read-only two-load OPEN six-instruction classes:
  - L2S0A2B2 C:ALAL (720 labeled, 8 fine classes)
  - L2S0A2B2 C:AALL (1,440 labeled, 14 fine classes)
advancing the 1,019-class six-instruction map from 1,005/0/14 to 1,007/0/12
at every fixed word-width coefficient 1 <= D < 2 (including standard D = 1).

Checks performed:
  1. Cross-check against audits/six_slot_control_classes.tsv (exact counts & remaining 12 OPEN classes).
  2. Exhaustive verification of all 15 destination partitions of (r1, r2, d1, d2) and all
     1,500,000 Partition-4 tuples and 393,216 Partition-3B tuples (0 uncovered).
  3. End-to-end DIMACS 3-CNF builder, word alignment check (every RAM word == 0 mod 4,
     all 2k private sign words at word address == 1 mod 4, all other words public), and exact
     satisfiability check (SAT iff u == v) for the 0-mod-4 equality family at k = 3, W in {4, 8}.
  4. End-to-end DIMACS 3-CNF builder, word alignment check, and exact satisfiability check
     (SAT iff u0 ^ u1 ^ u2 == 1) for the 0-mod-4 3-bit XOR family at W in {4, 8}.
  5. Exhaustive check of 3-bit XOR against all 9 * 16 = 144 two-probe Boolean functions (0 succeed),
     and randomized verification of the affine run + (s-1)-step prefix transfer identity mod 2^16.
"""

from __future__ import annotations

import csv
import itertools
import os
import random
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TSV_PATH = REPO_ROOT / "audits" / "six_slot_control_classes.tsv"


def check_tsv() -> None:
    open_rows = []
    targets = {}
    total_rows = 0
    with TSV_PATH.open("r", encoding="utf-8") as f:
        reader = csv.DictReader(f, delimiter="\t")
        for row in reader:
            total_rows += 1
            if row["status"] == "OPEN":
                open_rows.append(row)
            key = (row["allocation"], row["recurrent_parts"], row["off_cycle_data"])
            if key in {("L2S0A2B2", "C:ALAL", "-"), ("L2S0A2B2", "C:AALL", "-")}:
                targets[key] = row

    assert total_rows == 1069, f"expected 1069 total TSV rows, got {total_rows}"
    assert len(open_rows) == 14, f"expected 14 OPEN rows in fixture, got {len(open_rows)}"
    assert len(targets) == 2, f"missing target classes: {targets}"

    alal = targets[("L2S0A2B2", "C:ALAL", "-")]
    aall = targets[("L2S0A2B2", "C:AALL", "-")]
    assert int(alal["labeled_graphs"]) == 720 and int(alal["n_fine"]) == 8 and int(alal["prologue_branch_graphs"]) == 0
    assert int(aall["labeled_graphs"]) == 1440 and int(aall["n_fine"]) == 14 and int(aall["prologue_branch_graphs"]) == 0

    remaining_open = [
        (r["allocation"], r["recurrent_parts"])
        for r in open_rows
        if (r["allocation"], r["recurrent_parts"], r["off_cycle_data"]) not in targets
    ]
    assert len(remaining_open) == 12, f"expected 12 remaining OPEN classes, got {len(remaining_open)}"
    print(
        "[OK] Check 1: TSV verified — L2S0A2B2 C:ALAL (720/8) + C:AALL (1,440/14) = 2,160 labeled, "
        "0 prologue-branch; 12 OPEN classes remain (1,007/0/12)."
    )


def bell_partitions(n: int) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    out = []
    for p in bell_partitions(n - 1):
        m = max(p) + 1 if p else 0
        for c in range(m + 1):
            out.append(p + (c,))
    return out


def check_exhaustive_classification() -> None:
    parts = bell_partitions(4)
    assert len(parts) == 15
    cat_counts: dict[str, int] = {}
    for r1, r2, d1, d2 in parts:
        k = len({r1, r2, d1, d2})
        if k <= 2:
            cat = "two_reg"
        elif d1 == d2:
            cat = "same_alu_dest"
        elif r1 in (d1, d2) or r2 in (d1, d2):
            cat = "load_hits_alu"
        elif r1 == r2:
            cat = "part3b"
        else:
            cat = "part4"
        cat_counts[cat] = cat_counts.get(cat, 0) + 1
    assert cat_counts == {"two_reg": 8, "same_alu_dest": 1, "load_hits_alu": 4, "part3b": 1, "part4": 1}

    opcodes = ("ARITH", "BITWISE", "CMP", "SHROT")

    def verify_part(regs: tuple[str, ...], raws: set[str], expected_total: int) -> dict[str, int]:
        orders = [
            ("ALAL", ("A1", "L1", "A2", "L2")),
            ("ALAL", ("A1", "L2", "A2", "L1")),
            ("AALL", ("A1", "A2", "L1", "L2")),
            ("AALL", ("A1", "A2", "L2", "L1")),
            ("AALL", ("A2", "A1", "L1", "L2")),
            ("AALL", ("A2", "A1", "L2", "L1")),
        ]
        ops_space = list(regs) + ["C"]
        addrs = list(regs) + ["C"]

        def reg_supp(u: str, v: str) -> frozenset[str]:
            return frozenset(r for r in (u, v) if r in regs)

        def bounded_o_w(dest: str, op: str, u: str, v: str) -> bool:
            other = "y" if dest == "p" else "p"
            if op == "CMP":
                return True
            if op == "BITWISE":
                return other not in (u, v)
            if op == "SHROT":
                return (u == dest) or (u in raws) or (u == "C")
            return False

        def low2_closed(op1: str, u1: str, v1: str, op2: str, u2: str, v2: str) -> bool:
            if "C" in (u1, v1, u2, v2):
                return False
            if op1 == "ARITH" and op2 == "ARITH":
                return True
            if op1 == "BITWISE" and op2 == "BITWISE":
                return True
            if op1 == "BITWISE" and op2 == "ARITH":
                return "p" not in (u2, v2)
            if op1 == "ARITH" and op2 == "BITWISE":
                return "y" not in (u1, v1)
            return False

        def single_cur_low2_closed(cur: str, op: str, u: str, v: str) -> bool:
            other = "y" if cur == "p" else "p"
            return (other not in (u, v)) and ("C" not in (u, v)) and (op in ("ARITH", "BITWISE"))

        counts: dict[str, int] = {}
        for _cls, _seq in orders:
            for a1, a2 in itertools.product(addrs, addrs):
                used_cur = {a for a in (a1, a2) if a in ("p", "y")}
                for op1, u1, v1 in itertools.product(opcodes, ops_space, ops_space):
                    s1 = reg_supp(u1, v1)
                    for op2, u2, v2 in itertools.product(opcodes, ops_space, ops_space):
                        s2 = reg_supp(u2, v2)
                        if not used_cur:
                            tag = "1_no_cursor"
                        elif "p" not in s1 or "y" not in s2:
                            tag = "2_dead_reg_MQ"
                        elif not (s1 & raws) and not (s2 & raws):
                            tag = "3_public_py_3xor"
                        elif (op1 == "SHROT" and u1 == "y" and v1 == "p") or (
                            op2 == "SHROT" and u2 == "p" and v2 == "y"
                        ):
                            tag = "4_shrot_count_MwQ"
                        elif bounded_o_w("p", op1, u1, v1) or bounded_o_w("y", op2, u2, v2):
                            tag = "5_bounded_Ow_dest"
                        elif low2_closed(op1, u1, v1, op2, u2, v2):
                            tag = "6_low2_closed"
                        elif len(used_cur) == 1 and single_cur_low2_closed(
                            next(iter(used_cur)),
                            op1 if next(iter(used_cur)) == "p" else op2,
                            u1 if next(iter(used_cur)) == "p" else u2,
                            v1 if next(iter(used_cur)) == "p" else v2,
                        ):
                            tag = "7_one_cursor_low2"
                        elif (s1 == {"p"} and op2 == "ARITH" and (s2 & raws)) or (
                            s2 == {"y"} and op1 == "ARITH" and (s1 & raws)
                        ):
                            tag = "8_unary_orbit_arith"
                        else:
                            tag = "UNCOVERED"
                        counts[tag] = counts.get(tag, 0) + 1

        assert counts.get("UNCOVERED", 0) == 0, f"uncovered cases found: {counts}"
        assert sum(counts.values()) == expected_total
        return counts

    c4 = verify_part(("p", "y", "x1", "x2"), {"x1", "x2"}, 1_500_000)
    c3 = verify_part(("p", "y", "x"), {"x"}, 393_216)
    print(
        f"[OK] Check 2: All 15 destination partitions verified; Partition 4 ({sum(c4.values()):,} tuples) "
        f"and Partition 3B ({sum(c3.values()):,} tuples) have 0 uncovered cases."
    )


def base3_var_name(idx: int, width: int) -> str:
    """Encode idx >= 0 in base 3 using ONLY digits {'0','4','8'} (all 0 mod 4), with leading '4'."""
    digits = []
    n = idx
    for _ in range(width - 1):
        digits.append(("0", "4", "8")[n % 3])
        n //= 3
    assert n == 0, "width too small for idx"
    return "4" + "".join(reversed(digits))


def pad_words(text: str, W: int, mult: int = 1, end_newline: bool = False) -> bytes:
    """Pad ASCII text with spaces (and optional trailing '\\n' at the very last byte)
    to a multiple of mult * W bytes."""
    raw = text.encode("ascii")
    extra = 1 if end_newline else 0
    rem = (len(raw) + extra) % (mult * W)
    pad = 0 if rem == 0 else (mult * W - rem)
    out = raw + (b" " * pad) + (b"\n" if end_newline else b"")
    assert len(out) % (mult * W) == 0
    return out


def parse_dimacs_and_check_sat(data: bytes) -> tuple[int, list[list[int]], bool]:
    """Strict DIMACS 3-CNF parser and exact brute-force SAT solver on active variables."""
    lines = data.decode("ascii").splitlines()
    header_seen = False
    num_vars = 0
    num_clauses = 0
    clauses: list[list[int]] = []
    for line in lines:
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        toks = s.split()
        if not header_seen:
            assert toks[0] == "p" and toks[1] == "cnf" and len(toks) == 4, f"bad header: {toks}"
            num_vars = int(toks[2])
            num_clauses = int(toks[3])
            header_seen = True
        else:
            assert toks[-1] == "0", f"clause missing 0 terminator: {toks}"
            lits = [int(t) for t in toks[:-1]]
            assert len(lits) == 3, f"expected 3-clause, got {lits}"
            vars_in = [abs(x) for x in lits]
            assert len(set(vars_in)) == 3, f"duplicate var in clause: {lits}"
            assert all(1 <= v <= num_vars for v in vars_in), f"var out of range: {lits}"
            clauses.append(lits)
    assert header_seen and len(clauses) == num_clauses, (
        f"clause count mismatch: declared {num_clauses}, found {len(clauses)}"
    )

    active_vars = sorted({abs(x) for cl in clauses for x in cl})
    sat = False
    for vals in itertools.product((False, True), repeat=len(active_vars)):
        asgn = dict(zip(active_vars, vals))
        if all(any((asgn[abs(lit)] if lit > 0 else not asgn[abs(lit)]) for lit in cl) for cl in clauses):
            sat = True
            break
    return num_vars, clauses, sat


def build_mod4_equality_file(u: tuple[int, ...], v: tuple[int, ...], W: int) -> tuple[bytes, list[int]]:
    """
    Build a valid ASCII DIMACS 3-CNF file for k-bit equality (SAT iff u == v) such that:
      - Every W-byte little-endian RAM word has word % 4 == 0 (byte 0 in {'p',' ','0','4','8'}).
      - All 2k private sign words sit at word addresses == 1 (mod 4).
      - Every other word in the file is 100% independent of (u, v).
    """
    k = len(u)
    assert len(v) == k and W >= 4
    d = 3  # leading '4' + 2 base-3 digits -> up to 9 distinct vars '400'..'488' (distinct from 4, 8, 40, 44, 48)
    var_names = [base3_var_name(i, d) for i in range(k)]
    max_var_str = "8" * d  # '888', all digits 0 mod 4
    # Clauses: 8 gadget clauses forcing 4=false, 8=false (using 40, 44) + 2k pin clauses + padding to 40 clauses
    total_clauses = 40  # "40" uses only digits '4' and '0' (both 0 mod 4)
    pad_clauses = total_clauses - 8 - 2 * k
    assert pad_clauses >= 0

    # Header: multiple of 4 words
    w0 = b"p" + b" " * (W - 1)
    w1 = b" cnf" + b" " * (W - 4)
    w_hdr_rest = pad_words(f" {max_var_str} {total_clauses}", W, mult=1, end_newline=False)
    hdr = w0 + w1 + w_hdr_rest
    rem_words = (len(hdr) // W) % 4
    # Add spaces + final '\n' at last byte of word so total header words == 0 (mod 4)
    need_words = 4 - rem_words
    hdr += b" " * (need_words * W - 1) + b"\n"
    assert (len(hdr) // W) % 4 == 0

    def encode_clause_mod4_aligned(l1: str, l2: str, l3: str) -> tuple[bytes, int]:
        """Encode one 3-clause in a multiple of 4 words with l1's sign at byte 1 of word offset 1!"""
        # Word 0 (offset 0 mod 4): all spaces
        chunk = b" " * W
        # Word 1 (offset 1 mod 4): byte 0 = ' ', byte 1 = ' ' or '-', bytes 2.. = digits of l1
        sign_char = "-" if l1.startswith("-") else " "
        v1 = l1[1:] if l1.startswith("-") else l1
        body = f" {sign_char}{v1}"
        # Pad v1 to whole words, then emit l2, l3, 0 each starting on a fresh word with byte 0 = ' '
        # so NO byte 0 is ever '-'!
        c1 = pad_words(body, W, mult=1, end_newline=False)
        sign2 = "-" if l2.startswith("-") else " "
        v2 = l2[1:] if l2.startswith("-") else l2
        c2 = pad_words(f" {sign2}{v2}", W, mult=1, end_newline=False)
        sign3 = "-" if l3.startswith("-") else " "
        v3 = l3[1:] if l3.startswith("-") else l3
        c3 = pad_words(f" {sign3}{v3}", W, mult=1, end_newline=False)
        c0 = b" 0" + b" " * (W - 3) + b"\n"
        rec = chunk + c1 + c2 + c3 + c0
        rem_w = (len(rec) // W) % 4
        if rem_w != 0:
            # Move '\n' to the very end of the padded 4-word block
            rec = rec[:-1] + b" " + b" " * ((4 - rem_w) * W - 1) + b"\n"
        assert (len(rec) // W) % 4 == 0
        return rec, 1  # sign word is at word offset 1

    parts = [hdr]
    # Public gadget forcing 4=false and 8=false
    for target in ("-4", "-8"):
        for s1, s2 in itertools.product(("", "-"), ("", "-")):
            rec, _ = encode_clause_mod4_aligned(target, f"{s1}40", f"{s2}44")
            parts.append(rec)

    sign_word_addrs: list[int] = []
    # Alice's k pin clauses
    for i in range(k):
        base_word = sum(len(p) for p in parts) // W
        assert base_word % 4 == 0
        lit = f"-{var_names[i]}" if u[i] == 1 else var_names[i]
        rec, off = encode_clause_mod4_aligned(lit, "4", "8")
        sign_word_addrs.append(base_word + off)
        parts.append(rec)

    # Bob's k pin clauses
    for i in range(k):
        base_word = sum(len(p) for p in parts) // W
        assert base_word % 4 == 0
        lit = f"-{var_names[i]}" if v[i] == 1 else var_names[i]
        rec, off = encode_clause_mod4_aligned(lit, "4", "8")
        sign_word_addrs.append(base_word + off)
        parts.append(rec)

    # Public frozen positive dummy clauses on variable 48
    for _ in range(pad_clauses):
        rec, _ = encode_clause_mod4_aligned("48", "4", "8")
        parts.append(rec)

    data = b"".join(parts)
    assert len(data) % (4 * W) == 0
    return data, sign_word_addrs


def check_mod4_equality_family() -> None:
    k = 3
    for W in (4, 8):
        ref_words = None
        ref_sign_addrs = None
        for u in itertools.product((0, 1), repeat=k):
            for v in itertools.product((0, 1), repeat=k):
                data, sign_addrs = build_mod4_equality_file(u, v, W)
                n_words = len(data) // W
                words = [int.from_bytes(data[i * W : (i + 1) * W], "little") for i in range(n_words)]
                # Every RAM word must be 0 mod 4!
                assert all(w % 4 == 0 for w in words), f"non-0-mod-4 word found at W={W}"
                # Every private sign word must sit at address 1 mod 4!
                assert len(sign_addrs) == 2 * k
                assert all(a % 4 == 1 for a in sign_addrs), f"sign addr not 1 mod 4: {sign_addrs}"
                if ref_words is None:
                    ref_words = words
                    ref_sign_addrs = set(sign_addrs)
                else:
                    assert len(words) == len(ref_words)
                    assert set(sign_addrs) == ref_sign_addrs
                    # Only the 2k sign words may vary across inputs!
                    for idx, (w_cur, w_ref) in enumerate(zip(words, ref_words)):
                        if idx not in ref_sign_addrs:
                            assert w_cur == w_ref, f"public word {idx} changed!"
                _, _, sat = parse_dimacs_and_check_sat(data)
                assert sat == (u == v), f"SAT mismatch for u={u}, v={v}: got {sat}"
    print(
        "[OK] Check 3: 0-mod-4 equality family verified for k=3, W in {4, 8} (128 files): "
        "all RAM words == 0 mod 4, all 2k private sign words at == 1 mod 4, SAT iff u == v."
    )


def build_mod4_xor3_file(u: tuple[int, int, int], W: int) -> tuple[bytes, list[int]]:
    """
    Build a valid ASCII DIMACS 3-CNF file for 3-bit XOR (SAT iff u0 ^ u1 ^ u2 == 1) with
    every RAM word == 0 mod 4 and all 3 private sign words at word addresses == 1 mod 4.
    """
    assert W >= 4
    # Variables: 400, 404, 408 (the 3 XOR bits), plus 4, 8 (forced false via 40, 44), plus 48 (padding)
    # 4 clauses forbidding even parity on (400, 404, 408):
    #   (400 v 404 v 408) forbids (0,0,0)
    #   (-400 v -404 v 408) forbids (1,1,0)
    #   (-400 v 404 v -408) forbids (1,0,1)
    #   (400 v -404 v -408) forbids (0,1,1)
    # Plus 8 gadget clauses forcing 4=false, 8=false, plus 3 pin clauses (+/-400 v 4 v 8), plus 25 pad -> 40 clauses
    total_clauses = 40
    w0 = b"p" + b" " * (W - 1)
    w1 = b" cnf" + b" " * (W - 4)
    w_hdr_rest = pad_words(f" 888 {total_clauses}", W, mult=1, end_newline=False)
    hdr = w0 + w1 + w_hdr_rest
    need_words = 4 - ((len(hdr) // W) % 4)
    hdr += b" " * (need_words * W - 1) + b"\n"

    def enc(l1: str, l2: str, l3: str) -> bytes:
        chunk = b" " * W
        s1 = "-" if l1.startswith("-") else " "
        v1 = l1[1:] if l1.startswith("-") else l1
        s2 = "-" if l2.startswith("-") else " "
        v2 = l2[1:] if l2.startswith("-") else l2
        s3 = "-" if l3.startswith("-") else " "
        v3 = l3[1:] if l3.startswith("-") else l3
        rec = (
            chunk
            + pad_words(f" {s1}{v1}", W)
            + pad_words(f" {s2}{v2}", W)
            + pad_words(f" {s3}{v3}", W)
            + b" 0"
            + b" " * (W - 3)
            + b"\n"
        )
        rem_w = (len(rec) // W) % 4
        if rem_w != 0:
            rec = rec[:-1] + b" " + b" " * ((4 - rem_w) * W - 1) + b"\n"
        return rec

    parts = [hdr]
    for target in ("-4", "-8"):
        for s1, s2 in itertools.product(("", "-"), ("", "-")):
            parts.append(enc(target, f"{s1}40", f"{s2}44"))
    # Even-parity forbidding clauses on (400, 404, 408)
    parts.append(enc("400", "404", "408"))
    parts.append(enc("-400", "-404", "408"))
    parts.append(enc("-400", "404", "-408"))
    parts.append(enc("400", "-404", "-408"))

    sign_addrs: list[int] = []
    for var, bit in zip(("400", "404", "408"), u):
        base_word = sum(len(p) for p in parts) // W
        assert base_word % 4 == 0
        # bit == 1 pins var=true (positive literal), bit == 0 pins var=false (negative literal)
        lit = var if bit == 1 else f"-{var}"
        sign_addrs.append(base_word + 1)
        parts.append(enc(lit, "4", "8"))

    for _ in range(total_clauses - 8 - 4 - 3):
        parts.append(enc("48", "4", "8"))

    data = b"".join(parts)
    assert len(data) % (4 * W) == 0
    return data, sign_addrs


def check_mod4_xor3_family() -> None:
    for W in (4, 8):
        ref_words = None
        ref_signs = None
        for u in itertools.product((0, 1), repeat=3):
            data, sign_addrs = build_mod4_xor3_file(u, W)
            words = [int.from_bytes(data[i * W : (i + 1) * W], "little") for i in range(len(data) // W)]
            assert all(w % 4 == 0 for w in words)
            assert all(a % 4 == 1 for a in sign_addrs) and len(sign_addrs) == 3
            if ref_words is None:
                ref_words = words
                ref_signs = set(sign_addrs)
            else:
                assert len(words) == len(ref_words) and set(sign_addrs) == ref_signs
                for idx, (w_cur, w_ref) in enumerate(zip(words, ref_words)):
                    if idx not in ref_signs:
                        assert w_cur == w_ref
            _, _, sat = parse_dimacs_and_check_sat(data)
            assert sat == ((u[0] ^ u[1] ^ u[2]) == 1)
    print(
        "[OK] Check 4: 0-mod-4 3-bit XOR family verified for W in {4, 8} (16 files): "
        "all RAM words == 0 mod 4, all 3 private sign words at == 1 mod 4, SAT iff u0^u1^u2 == 1."
    )


def check_xor3_and_affine_prefix() -> None:
    # 5a. Exhaustive check of all 9 * 16 = 144 two-probe functions against 3-bit XOR
    successes = 0
    for i, j in itertools.product(range(3), range(3)):
        for tt in range(16):
            ok = True
            for u in itertools.product((0, 1), repeat=3):
                out = (tt >> (2 * u[i] + u[j])) & 1
                if out != (u[0] ^ u[1] ^ u[2]):
                    ok = False
                    break
            if ok:
                successes += 1
    assert successes == 0

    # 5b. Randomized verification of affine run + (s-1)-step prefix transfer mod Q = 2^16
    rng = random.Random(20261129)
    Q = 1 << 16
    for _ in range(200):
        s = rng.randint(1, 25)
        steps = [(rng.choice(("add", "sub", "revsub", "mul")), rng.randrange(0, Q, 4)) for _ in range(s)]

        def compile_run(st_list: list[tuple[str, int]]) -> tuple[int, int]:
            a, b = 1, 0
            for op, x in st_list:
                if op == "add":
                    sa, sb = 1, x
                elif op == "sub":
                    sa, sb = 1, (-x) % Q
                elif op == "revsub":
                    sa, sb = Q - 1, x
                else:
                    sa, sb = x, 0
                a = (sa * a) % Q
                b = (sa * b + sb) % Q
            return a, b

        def run_direct(st_list: list[tuple[str, int]], y: int) -> int:
            for op, x in st_list:
                if op == "add":
                    y = (y + x) % Q
                elif op == "sub":
                    y = (y - x) % Q
                elif op == "revsub":
                    y = (x - y) % Q
                else:
                    y = (y * x) % Q
            return y

        a_prev, b_prev = compile_run(steps[:-1])
        a_full, b_full = compile_run(steps)
        for _ in range(5):
            y0 = rng.randrange(0, Q, 4)
            y_prev_direct = run_direct(steps[:-1], y0)
            y_full_direct = run_direct(steps, y0)
            assert (a_prev * y0 + b_prev) % Q == y_prev_direct
            assert (a_full * y0 + b_full) % Q == y_full_direct
            assert y_prev_direct % 4 == 0 and y_full_direct % 4 == 0

    print(
        "[OK] Check 5: All 144 two-probe functions fail 3-bit XOR (0 succeed); "
        "affine run + (s-1)-step prefix transfer verified on 200 random mod-2^16 runs (all outputs == 0 mod 4)."
    )


def main() -> None:
    check_tsv()
    check_exhaustive_classification()
    check_mod4_equality_family()
    check_mod4_xor3_family()
    check_xor3_and_affine_prefix()
    print("\nALL 5 CHECKS PASSED.")


if __name__ == "__main__":
    main()
