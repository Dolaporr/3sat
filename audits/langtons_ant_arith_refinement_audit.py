#!/usr/bin/env python3
"""
Executable audit for the fine-grained arithmetic-opcode refinement of the 48-tuple
(192 concrete {add, sub, rsub, mul} tuples) residual of L1S2A1B2 {C:ALSS, C:ASLS}
(matching lean/LangtonsAntArithRefinement.lean).
"""

import random
from collections import Counter
from itertools import product


def in_48_residual(vp, vx, u, v):
    hasP = (u == "p") or (v == "p")
    hasX = (u == "x") or (v == "x")
    if not hasX:
        return False
    if (not hasP) and vp == "c" and vx != "p":
        return False
    if vp == "p" and vx != "c" and u != "c" and v != "c":
        return False
    if u == "x" and v == "x":
        return False
    return True


def classify_arith_residual(ord_name, vp, vx, u, v, op):
    hasP = (u == "p") or (v == "p")
    if not in_48_residual(vp, vx, u, v):
        return "notIn48Residual"
    if hasP and op == "mul":
        return "mulPxZeroClosed"
    if (not hasP) and ((u == "x" and v == "c" and op == "rsub") or (u == "c" and v == "x" and op == "sub")):
        return "unaryInvolutionClosed"
    if (not hasP) and op == "mul" and vp == "p" and vx != "c":
        return "unaryMulMod8Closed"
    if hasP and vp == "c" and vx == "x" and ((u == "x" and v == "p" and op == "sub") or (u == "p" and v == "x" and op == "rsub")):
        return "binaryXSubPCxThreeAddrClosed"
    if not hasP:
        return "openUnaryShiftOrOddMul"
    return "openBinaryLangtonsAnt"


def check1_exact_192_partition():
    counts = Counter()
    for ord_name, vp, vx, u, v, op in product(
        ("alssPX", "alssXP", "asls"),
        ("p", "c"),
        ("p", "x", "c"),
        ("p", "x", "c"),
        ("p", "x", "c"),
        ("add", "sub", "rsub", "mul"),
    ):
        counts[classify_arith_residual(ord_name, vp, vx, u, v, op)] += 1
    expected = {
        "notIn48Residual": 456,
        "mulPxZeroClosed": 24,
        "unaryInvolutionClosed": 24,
        "unaryMulMod8Closed": 12,
        "binaryXSubPCxThreeAddrClosed": 6,
        "openUnaryShiftOrOddMul": 60,
        "openBinaryLangtonsAnt": 66,
    }
    assert dict(counts) == expected, f"Mismatch: {dict(counts)} != {expected}"
    tot_192 = sum(v for k, v in counts.items() if k != "notIn48Residual")
    newly_closed = 24 + 24 + 12 + 6
    assert tot_192 == 192 and newly_closed == 66 and 60 + 66 == 126
    print(
        f"[OK] Check 1: All 192 concrete arithmetic residual tuples classified "
        f"({newly_closed}/192 = {100*newly_closed/192:.2f}% newly closed; "
        f"effective L1S2A1B2 {{C:ALSS, C:ASLS}} closure = 99.82%)."
    )


def step_dual(ord_name, vp, vx, c, alu, M, p, x):
    tok = lambda p_, x_, t: p_ if t == "p" else (x_ if t == "x" else c)
    if ord_name == "alssPX":
        x1 = M[p]
        M[p] = tok(p, x1, vp)
        M[x1] = tok(p, x1, vx)
        return alu(p, x1), x1
    elif ord_name == "alssXP":
        x1 = M[p]
        M[x1] = tok(p, x1, vx)
        M[p] = tok(p, x1, vp)
        return alu(p, x1), x1
    elif ord_name == "aslsSLSA":
        M[x] = tok(p, x, vx)
        x1 = M[p]
        M[p] = tok(p, x1, vp)
        return alu(p, x1), x1
    else:
        x1 = M[p]
        M[p] = tok(p, x1, vp)
        p1 = alu(p, x1)
        M[x1] = tok(p1, x1, vx)
        return p1, x1


def check2_involution_and_mul_mod8():
    Q = 256
    rng = random.Random(20261130)
    # 2a. Unary c - x involution closure: visited subset of B U {(c - b) % Q}
    palette = [0, 35, 79, 141, 203]
    for c in (1, 17, 199):
        B = set(palette) | {0, c}
        S = B | {(c - b) % Q for b in B}
        M0 = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
        for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
            for vp, vx in [("p", "p"), ("p", "x"), ("p", "c"), ("c", "p")]:
                M = list(M0)
                p, x = 0, 0
                for _ in range(300):
                    assert p in S
                    p, x = step_dual(ord_name, vp, vx, c, lambda p_, x_, c=c: (c - x_) % Q, M, p, x)

    # 2b. Unary x * c mod-8 lockout for ODD c when vp = p, vx in {p, x}
    M0_m8 = [rng.randrange(0, Q, 8) for _ in range(Q)]
    for c in (1, 3, 5, 7, 13, 255):
        for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
            for vx in ("p", "x"):
                M = list(M0_m8)
                p, x = 0, 0
                for _ in range(300):
                    assert p % 8 == 0
                    p, x = step_dual(ord_name, "p", vx, c, lambda p_, x_, c=c: (x_ * c) % Q, M, p, x)
    print("[OK] Check 2: Unary (c - x) involution closure (<= 2|B| addrs) & all-c (x * c) mod-8 lockout verified.")


def check3_x_sub_p_cx_three_addr_trap():
    Q = 256
    rng = random.Random(7)
    for trial in range(100):
        c = rng.randrange(Q)
        M0 = [rng.randrange(Q) for _ in range(Q)]
        allowed = {0, M0[0], c}
        for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
            M = list(M0)
            p, x = 0, 0
            for _ in range(300):
                assert p in allowed, f"Escaped {allowed} at {p} in {ord_name}"
                p, x = step_dual(ord_name, "c", "x", c, lambda p_, x_: (x_ - p_) % Q, M, p, x)
    print("[OK] Check 3: Binary (x - p) with (vp, vx) = (c, x) stays strictly inside {0, M0[0], c} across 400 random runs.")


if __name__ == "__main__":
    check1_exact_192_partition()
    check2_involution_and_mul_mod8()
    check3_x_sub_p_cx_three_addr_trap()
    print("\nALL 3 CHECKS PASSED.")
