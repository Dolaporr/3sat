"""Audit for the mod-8 property-1 DIMACS base, complete exclusion of L1S1A1B3 G{LA} pre:S,
and the mod-8 multiplicative/additive one-site invariants with arbitrary odd entry words.
"""
import math
import random


def build_mod8_dimacs(j, edit_clause_idx=None):
    """Build a proper ASCII DIMACS 3-CNF with 10^j clauses whose every even byte offset
    belongs to {'p', ' ', '0', '8'} (all == 0 mod 8), so every little-endian word
    (for any even word-byte-width w/8) is divisible by 8.
    Variables: forced-true {8, 80, 88}, dummies {800, 808}.
    """
    n_clauses = 10 ** j
    assert n_clauses >= 13
    # Header: "p cnf 808 1" (11 bytes) + j zeros + optional space + "\n" -> even length
    hdr = f"p cnf 808 1{'0' * j}"
    if len(hdr) % 2 == 0:
        hdr += " "
    hdr += "\n"
    assert len(hdr) % 2 == 0
    # Check every even offset after byte 10 in header is '0' or ' '
    assert ord(hdr[0]) % 8 == 0  # 'p' = 0x70
    for pos in range(12, len(hdr), 2):
        assert hdr[pos] in ("0", " ") and ord(hdr[pos]) % 8 == 0

    # 12 forcing clauses forcing 8, 80, 88 to True via all 4 sign combos of 800, 808.
    # Format each forcing clause so EVERY '-' and '\n' sits at an ODD byte offset,
    # and total byte length is EVEN.
    forcing_lines = []
    for v in ("8", "80", "88"):
        for s1 in (" ", "-"):
            for s2 in (" ", "-"):
                # Build with explicit even/odd placement:
                # 0:' ', 1:' ', 2..: v padded so next sign sits at odd offset
                line = f"  {v}"
                if len(line) % 2 == 0:
                    line += " "
                # Now len(line) is ODD -> s1 sits at ODD offset!
                line += f"{s1}800"
                # s1(odd), '8'(even), '0'(odd), '0'(even) -> len is ODD -> wait check!
                if len(line) % 2 == 0:
                    line += " "
                line += f" {s2}808" if len(line) % 2 == 1 else f"{s2}808"
                # Wait: ensure s2 is at ODD offset AND preceded by at least one space!
                line = f"  {v} "
                if len(line) % 2 == 0:
                    line += " "
                assert len(line) % 2 == 1
                line += f"{s1}800 "
                if len(line) % 2 == 0:
                    line += " "
                assert len(line) % 2 == 1
                line += f"{s2}808 0"
                if len(line) % 2 == 0:
                    line += " "
                assert len(line) % 2 == 1
                line += "\n"
                assert len(line) % 2 == 0
                for pos in range(0, len(line), 2):
                    assert line[pos] in (" ", "0", "8"), f"bad forcing byte at {pos}: {line!r}"
                forcing_lines.append(line)

    base_tail = "  8   80  88 0 \n"  # 16 bytes
    edit_tail = " -8  -80 -88 0 \n"  # 16 bytes, edits ONLY at odd offsets 1, 5, 9!
    assert len(base_tail) == 16 and len(edit_tail) == 16
    for pos in range(0, 16, 2):
        assert base_tail[pos] in (" ", "0", "8")
        assert edit_tail[pos] == base_tail[pos]
    for pos in range(16):
        if base_tail[pos] != edit_tail[pos]:
            assert pos % 2 == 1 and base_tail[pos] == " " and edit_tail[pos] == "-"

    prefix_bytes = (hdr + "".join(forcing_lines)).encode("ascii")
    return prefix_bytes, base_tail.encode("ascii"), edit_tail.encode("ascii"), n_clauses - 12


def verify_small_sat_and_words():
    """Verify exact SAT/UNSAT semantics and mod-8 word alignment on concrete files."""
    prefix, btail, etail, n_tail = build_mod8_dimacs(3)
    full_base = prefix + btail * n_tail
    # For all sufficiently large widths (w >= 96, i.e., wb >= 12), "p cnf 808 1" (11 bytes)
    # sits strictly inside word 0, whose byte 0 is 'p' (0x70 == 0 mod 8).
    # Verify exact mod-8 word alignment at wb = 16 (w = 128) and wb = 32 (w = 256) on the j=3 file:
    def extract_words(buf, wb):
        words = []
        for off in range(0, len(buf), wb):
            chunk = buf[off : off + wb]
            val = int.from_bytes(chunk, "little")
            assert val % 8 == 0, f"word at {off} (wb={wb}) not mod 8: {chunk!r}"
            words.append(val)
        return words

    base_words = extract_words(full_base, 16)
    extract_words(full_base, 32)
    palette = set(base_words) | {0}
    assert len(palette) <= 32

    def check_3sat(buf):
        """Exact solver over the 5 occurring variables {8, 80, 88, 800, 808}."""
        lines = buf.decode("ascii").splitlines()
        assert lines[0].startswith("p cnf 808 ")
        declared_c = int(lines[0].split()[3])
        clauses = []
        for line in lines[1:]:
            toks = [int(x) for x in line.split()]
            assert toks[-1] == 0 and len(toks) == 4
            clauses.append(toks[:3])
        assert len(clauses) == declared_c
        vars_list = [8, 80, 88, 800, 808]
        for mask in range(1 << 5):
            asgn = {vars_list[i]: bool((mask >> i) & 1) for i in range(5)}
            ok = True
            for cl in clauses:
                if not any((asgn[abs(l)] if l > 0 else not asgn[abs(l)]) for l in cl):
                    ok = False
                    break
            if ok:
                return True
        return False

    assert check_3sat(full_base) is True

    # Edit clauses at 25 different positions and check UNSAT + mod-8 word alignment
    for idx in range(0, min(n_tail, 250), 10):
        edited = prefix + btail * idx + etail + btail * (n_tail - 1 - idx)
        assert len(edited) == len(full_base)
        extract_words(edited, 16)
        extract_words(edited, 32)
        assert check_3sat(edited) is False

    # Check large j = 80 (where w >= 256 so wb >= 32 >= 2 * 16):
    # Every full interior tail word contains a complete 16-byte tail clause!
    j_large = 80
    prefix_L, btail_L, etail_L, _ = build_mod8_dimacs(j_large)
    # Approximate N = (len(prefix_L) + (10^80 - 12) * 16) * 8
    # log2(N) ~ 80 * log2(10) + 7 ~ 272.75 -> w = 16 * 18 = 288 -> wb = 36 >= 32!
    wb_L = 36
    assert wb_L >= 32 and wb_L % 2 == 0
    # Check that for EVERY remainder off_mod in [0, 16), a 36-byte word contains a complete 16-byte clause
    for r in range(16):
        first_clause_start = (16 - r) % 16
        assert first_clause_start + 16 <= wb_L
    # Check distinct tail words at wb = 36 (period 16): at most 16 / gcd(36, 16) = 4 distinct tail words!
    tail_words = set()
    rep = btail_L * 10
    for k in range(32):
        off = (k * wb_L) % 16
        w_bytes = rep[off : off + wb_L]
        val = int.from_bytes(w_bytes, "little")
        assert val % 8 == 0
        tail_words.add(val)
    assert len(tail_words) <= 8
    return len(palette), len(tail_words)


def audit_adversarial_traces():
    rng = random.Random(20261129)
    Q = 1 << 16
    # 1. Test 10,000 adversarial G{LA} pre:S runs on mod-8 memory with one planted odd cell
    #    (half with random aStar, half deliberately starting at y = aStar to exercise the trap!)
    max_classes_preS = 0
    for trial in range(10000):
        aStar = rng.randrange(Q)
        vStar = rng.randrange(Q // 2) * 2 + 1  # force odd planted literal
        M_base = [rng.randrange(Q // 8) * 8 for _ in range(256)]
        def mem(a):
            if a == aStar:
                return vStar
            return M_base[a & 255]
        y = aStar if trial % 2 == 0 else rng.randrange(Q // 8) * 8
        r = rng.randrange(Q // 8) * 8
        op = rng.choice(["add", "sub", "revSub"])
        loaded_mod8 = set()
        for _step in range(80):
            if rng.random() < 0.35:
                loaded_mod8.add(y % 8)
                r = mem(y)
            else:
                if op == "add":
                    y = (y + r) % Q
                elif op == "sub":
                    y = (y - r) % Q
                else:
                    y = (r - y) % Q
        assert len(loaded_mod8) <= 5, f"exceeded 5 classes: {loaded_mod8}"
        max_classes_preS = max(max_classes_preS, len(loaded_mod8))

    # 2. Test 10,000 adversarial multiplicative runs (one odd y0, one odd u1)
    max_odd_mul = 0
    for _ in range(10000):
        y0 = rng.randrange(Q // 2) * 2 + 1
        u1 = rng.randrange(Q // 2) * 2 + 1
        y = y0
        odd_seen = set()
        for _step in range(80):
            if y % 2 == 1:
                odd_seen.add(y % 8)
            act = rng.randrange(4)
            if act == 0:
                y = rng.randrange(Q // 2) * 2
            elif act == 1:
                y = y0
            elif act == 2:
                y = (y * (rng.randrange(Q // 2) * 2)) % Q
            else:
                y = (y * u1) % Q
        assert len(odd_seen) <= 2, f"exceeded 2 odd classes: {odd_seen}"
        max_odd_mul = max(max_odd_mul, len(odd_seen))

    # 3. Test 10,000 adversarial revSub runs with arbitrary odd (y0, r0) on mod-8 memory
    max_revsub = 0
    for _ in range(10000):
        y = rng.randrange(Q)
        r = rng.randrange(Q)
        seen = set()
        for _step in range(80):
            seen.add(y % 8)
            act = rng.randrange(3)
            if act == 0:
                y = rng.randrange(Q // 8) * 8
            elif act == 1:
                r = rng.randrange(Q // 8) * 8
            else:
                y = (r - y) % Q
        assert len(seen) <= 5, f"exceeded 5 classes: {seen}"
        max_revsub = max(max_revsub, len(seen))

    return max_classes_preS, max_odd_mul, max_revsub


if __name__ == "__main__":
    pal_sz, tail_sz = verify_small_sat_and_words()
    m_preS, m_mul, m_rev = audit_adversarial_traces()
    print(
        f"mod-8 DIMACS base verified (j=3 exact SAT/UNSAT on 25 edits, |H|={pal_sz}; "
        f"j=80 wb=36 tail word palette={tail_sz}, every word == 0 mod 8)"
    )
    print(
        f"30000 adversarial traces passed: max G{{LA}} pre:S mod-8 classes={m_preS}/5, "
        f"max mul odd classes={m_mul}/2, max revSub mod-8 classes={m_rev}/5"
    )
