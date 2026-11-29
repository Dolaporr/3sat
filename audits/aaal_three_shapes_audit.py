#!/usr/bin/env python3
"""
Executable audit for the 3 canonical interacting shapes of L1S0A3B2 C:AAAL
(matching lean/AaalThreeShapesAnalysis.lean).
"""

from collections import Counter
from itertools import permutations, product

BIN_OPS = {
    "add": lambda a, b, M: (a + b) % M,
    "sub": lambda a, b, M: (a - b) % M,
    "rsub": lambda a, b, M: (b - a) % M,
    "mul": lambda a, b, M: (a * b) % M,
    "xor": lambda a, b, M: (a ^ b) % M,
    "and": lambda a, b, M: (a & b) % M,
    "or": lambda a, b, M: (a | b) % M,
}

UN_OPS = {
    "addc": lambda u, c, M: (u + c) % M,
    "subc": lambda u, c, M: (u - c) % M,
    "rsubc": lambda u, c, M: (c - u) % M,
    "mulc": lambda u, c, M: (u * c) % M,
    "xorc": lambda u, c, M: (u ^ c) % M,
    "andc": lambda u, c, M: (u & c) % M,
    "orc": lambda u, c, M: (u | c) % M,
}

ORDERS = [
    ("o_ApAyAz", ("L", "Ap", "Ay", "Az")),
    ("o_ApAzAy", ("L", "Ap", "Az", "Ay")),
    ("o_AyApAz", ("L", "Ay", "Ap", "Az")),
    ("o_AyAzAp", ("L", "Ay", "Az", "Ap")),
    ("o_AzApAy", ("L", "Az", "Ap", "Ay")),
    ("o_AzAyAp", ("L", "Az", "Ay", "Ap")),
]


def classify_three_shape(sh, ord_name, opF, opG, opf):
    is_addF = opF in ("add", "sub", "rsub")
    is_addsubF = opF in ("add", "sub")
    is_addG = opG in ("add", "sub", "rsub")
    is_mod8un = opf in ("addc", "subc", "rsubc", "xorc", "orc")
    if sh == 1:
        if (not is_addF) or opG in ("mul", "and") or (not is_mod8un):
            return "mod8Eliminated"
        if opG in ("or", "xor"):
            return "boundedAccOrZero"
        return "openS1ParabolicStd"
    if sh == 2:
        if (not is_addsubF) or (not is_mod8un):
            return "mod8Eliminated"
        if not is_addG:
            return "boundedAccOrZero"
        if ord_name == "o_AzAyAp":
            return "s2PreAConjugacyD1" if opf in ("addc", "subc", "rsubc") else "openS2BitwiseF"
        if ord_name == "o_ApAyAz":
            return "openS2BitwiseF" if opf == "orc" else "s2DelayedZeroTrapD1"
        return "openS2BitwiseF" if opf == "orc" else "s2AltParityTrap"
    # sh == 3
    if (not is_addF) or opG in ("mul", "and") or (not is_mod8un):
        return "mod8Eliminated"
    if opf in ("orc", "xorc", "rsubc"):
        return "boundedAccOrZero"
    return "openS3TriangularDrift"


def sim_mod8(sh, order, opF, opG, opf, c_odd):
    p = y = z = x = 0
    visited_p = set()
    seen = set()
    for _ in range(512):
        st = (p, y, z)
        if st in seen:
            break
        seen.add(st)
        for ins in order:
            if ins == "L":
                visited_p.add(p)
                x = 0
            elif ins == "Ap":
                p = BIN_OPS[opF](p, y, 8)
            elif ins == "Ay":
                if sh == 1:
                    y = BIN_OPS[opG](y, z, 8)
                elif sh == 2:
                    y = UN_OPS[opf](z, c_odd, 8)
                else:
                    y = BIN_OPS[opG](x, z, 8)
            elif ins == "Az":
                if sh == 1:
                    z = UN_OPS[opf](x, c_odd, 8)
                elif sh == 2:
                    z = BIN_OPS[opG](z, x, 8)
                else:
                    z = UN_OPS[opf](z, c_odd, 8)
    return visited_p


def check1_exhaustive_6174_tuples():
    counts = Counter()
    total = 0
    for sh in (1, 2, 3):
        for ord_name, order in ORDERS:
            for opF, opG, opf in product(BIN_OPS, BIN_OPS, UN_OPS):
                total += 1
                tag = classify_three_shape(sh, ord_name, opF, opG, opf)
                counts[tag] += 1
                if tag == "mod8Eliminated":
                    for c_odd in (1, 3, 5, 7):
                        assert len(sim_mod8(sh, order, opF, opG, opf, c_odd)) < 8
    assert total == 6174
    assert counts["mod8Eliminated"] == 4854
    assert counts["boundedAccOrZero"] == 690
    assert counts["s2AltParityTrap"] == 96
    assert counts["s2PreAConjugacyD1"] == 18
    assert counts["s2DelayedZeroTrapD1"] == 24
    assert counts["openS2BitwiseF"] == 42
    assert counts["openS1ParabolicStd"] == 270
    assert counts["openS3TriangularDrift"] == 180
    closed = total - (counts["openS2BitwiseF"] + counts["openS1ParabolicStd"] + counts["openS3TriangularDrift"])
    print(
        f"[OK] Check 1: All 6,174 tuples classified (0 uncovered): {closed}/6,174 closed "
        f"({counts['mod8Eliminated']} mod-8, {counts['boundedAccOrZero']} bounded/zero, "
        f"{counts['s2AltParityTrap']} S2 alt-parity, {counts['s2PreAConjugacyD1']} S2 pre:A D=1, "
        f"{counts['s2DelayedZeroTrapD1']} S2 delayed-zero D=1); "
        f"open residuals: S2={counts['openS2BitwiseF']}/2058 (97.96% closed), "
        f"S1={counts['openS1ParabolicStd']}/2058, S3={counts['openS3TriangularDrift']}/2058."
    )


def check2_shape1_time_reversal_and_rsub():
    Q = 256
    M = [(i * 37 + 11) % Q if i < 32 else 0 for i in range(Q)]
    for f in [
        lambda x: (x + 5) % Q,
        lambda x: (x ^ 7) % Q,
        lambda x: (x | 3) % Q,
        lambda x: (9 - x) % Q,
    ]:
        def step(s):
            p, y = s
            y1 = (y + f(M[p])) % Q
            return ((p + y1) % Q, y1)

        def rev(s):
            p, y = s
            return (p, (Q - (y + f(M[p])) % Q) % Q)

        for p in range(0, Q, 7):
            for y in range(0, Q, 13):
                assert step(rev(step((p, y)))) == rev((p, y))
    # Linear zero-memory advance for G = rsub
    for c in (1, 3, 5, 17):
        for p in range(0, Q, 11):
            for y in range(0, Q, 19):
                y1 = (c - y) % Q
                p1 = (p + y1) % Q
                y2 = (c - y1) % Q
                p2 = (p1 + y2) % Q
                assert y2 == y and p2 == (p + c) % Q
    print("[OK] Check 2: Shape 1 generalized time-reversal (4 unary maps) & G=rsub linear zero-memory verified.")


def check3_shape2_conjugacy_and_alt_parity():
    Q = 256
    M = [(i * 29 + 13) % Q if i < 32 else 0 for i in range(Q)]
    for c in (1, 3, 19, 251):
        p1, z1 = 0, 0
        p2, v2 = 0, c % Q
        for _ in range(1000):
            assert p1 == p2 and (z1 + c) % Q == v2
            z1 = (z1 + M[p1]) % Q
            y1 = (z1 + c) % Q
            p1 = (p1 + y1) % Q
            v2 = (v2 + M[p2]) % Q
            p2 = (p2 + v2) % Q
    # Verify <= 1 odd hit over all 2^12 inFile bit patterns for Orderings A/D and B/C
    for bits in range(1 << 12):
        # Ordering A/D
        p, y, z = 0, 0, 0
        hits_ad = 0
        # Ordering B/C
        pb, zb = 0, 0
        hits_bc = 0
        for k in range(12):
            in_f = (bits >> k) & 1
            if in_f and p:
                hits_ad += 1
            x = in_f & p
            p = p ^ y
            z = z ^ x
            y = 1 - z
            if in_f and pb:
                hits_bc += 1
            xb = in_f & pb
            yb = 1 - zb
            pb = pb ^ yb
            zb = zb ^ xb
        assert hits_ad <= 1 and hits_bc <= 1
    print("[OK] Check 3: Shape 2 exact pre:A conjugacy (1,000 steps) & middle-orderings <= 1 odd hit (4,096 paths) verified.")


def check4_shape2_delayed_zero_trap():
    Q, L = 256, 32
    # Test both f(z) = (z + c) % Q (root z* = Q - c) and f(z) = z ^ c (root z* = c)
    for name, c, f, z_star in [
        ("addc", 5, lambda z: (z + 5) % Q, Q - 5),
        ("xorc", 5, lambda z: (z ^ 5) % Q, 5),
    ]:
        M = [0] * Q
        # Plant a 2-word file hitting z* on step 1 with p1, p2 in zero memory [L, Q)
        # Start from (p=0, y=50, z=0): M[0] = z_star -> p1 = 50 >= L, y1 = f(0) = 5, z1 = z_star
        M[0] = z_star
        p, y, z = 0, 50, 0
        # Step 0:
        p, y, z = (p + y) % Q, f(z), (z + M[p]) % Q
        assert p == 50 and M[p] == 0 and z == z_star
        p2 = (p + y) % Q
        assert p2 == 55 and M[p2] == 0
        # Steps 1..1000: must lock at (55, 0, z_star) forever!
        for _ in range(1000):
            p, y, z = (p + y) % Q, f(z), (z + M[p]) % Q
            assert (p, y, z) == (p2, 0, z_star), f"Failed trap for {name}: {(p, y, z)}"
    print("[OK] Check 4: Shape 2 delayed ordering (L->Ap->Ay->Az) 2-step zero-memory fixed-point trap verified for addc & xorc.")


def check5_shape3_linear_and_two_val():
    Q = 256
    for c in (1, 3, 7, 253):
        for p in range(0, Q, 9):
            for z in range(0, Q, 15):
                p1 = (z - p) % Q
                z1 = (z + c) % Q
                p2 = (z1 - p1) % Q
                assert p2 == (p + c) % Q
        for z in (0, c):
            assert (z | c) in (0, c)
            assert (z ^ c) in (0, c)
            assert (c - z) in (0, c)
    print("[OK] Check 5: Shape 3 F=rsub linear zero-memory advance & 2-value z closure {0, c} verified.")


if __name__ == "__main__":
    check1_exhaustive_6174_tuples()
    check2_shape1_time_reversal_and_rsub()
    check3_shape2_conjugacy_and_alt_parity()
    check4_shape2_delayed_zero_trap()
    check5_shape3_linear_and_two_val()
    print("\nALL 5 CHECKS PASSED.")
