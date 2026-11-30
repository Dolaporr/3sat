#!/usr/bin/env python3
"""
Executable audit for the omniscient-oracle collapse of the 4,680-tuple
L1S1A1B3 G{LSA} adaptive writable core (matching lean/BicyclicGlsaAdaptiveCore.lean).
"""

import random
from collections import Counter
from itertools import product

MEMS = ("both", "only0", "only1")
TOKS = ("p", "x", "c")
OPS = ("arith", "bitwise", "cmp", "shrot")


def classify_glsa_refined(mL, mS, mA, aL, aS, vS, op, u, v):
    hasP = (u == "p") or (v == "p")
    hasX = (u == "x") or (v == "x")
    degen = (mL, mS, mA) in {("both", "both", "both"), ("only0", "only0", "only0"), ("only1", "only1", "only1")}
    if degen or aL == "c" or (not hasP and not hasX) or op == "cmp" or (aS in ("x", "c") and vS in ("x", "c")):
        return "priorClosedBatch13"
    if aL == "p" and hasP and not hasX:
        return "stutteredLocalOrScratchQuad" if aS in ("p", "c") else "conditionalCrossedScanBatch18"
    if op == "bitwise":
        return "oracleBitwiseBitEqClosed"
    if op == "shrot":
        return "oracleShrotOrbitClosed"
    if vS != "c" and u != "c" and v != "c":
        return "oracleArithLiteralFreeMod8Closed"
    if vS == "c" and not hasP:
        return "oracleArithUnaryConstStoreClosed"
    return "openGlsaArithAdaptiveCore"


def check1_exact_26244_partition():
    counts = Counter()
    for mL, mS, mA, aL, aS, vS, op, u, v in product(MEMS, MEMS, MEMS, TOKS, TOKS, TOKS, OPS, TOKS, TOKS):
        counts[classify_glsa_refined(mL, mS, mA, aL, aS, vS, op, u, v)] += 1
    expected = {
        "priorClosedBatch13": 20484,
        "stutteredLocalOrScratchQuad": 864,
        "conditionalCrossedScanBatch18": 216,
        "oracleBitwiseBitEqClosed": 1560,
        "oracleShrotOrbitClosed": 1560,
        "oracleArithLiteralFreeMod8Closed": 672,
        "oracleArithUnaryConstStoreClosed": 144,
        "openGlsaArithAdaptiveCore": 744,
    }
    assert dict(counts) == expected, f"Mismatch: {dict(counts)} != {expected}"
    newly_closed = 1560 + 1560 + 672 + 144
    assert newly_closed == 3936
    assert newly_closed + 744 == 4680
    total_closed = 20484 + newly_closed
    assert total_closed == 24420
    print(
        f"[OK] Check 1: All 26,244 G{{LSA}} configs verified (3,936/4,680 = 84.10% of adaptive core newly closed; "
        f"total G{{LSA}} = {total_closed:,}/26,244 = {100*total_closed/26244:.2f}% closed, "
        f"{total_closed+864:,}/26,244 = {100*(total_closed+864)/26244:.2f}% closed or quadratic)."
    )


def run_oracle_events(aL, aS, vS, c, alu_fn, M0, events):
    M = list(M0)
    p, x = 0, 0
    tok = lambda t: p if t == "p" else (x if t == "x" else c)
    visited = set()
    for ev in events:
        visited.add(p)
        visited.add(x)
        if ev == "load":
            x = M[tok(aL) % len(M)]
        elif ev == "store":
            M[tok(aS) % len(M)] = tok(vS)
        else:
            p = alu_fn(p, x) % len(M)
    visited.add(p)
    visited.add(x)
    return M, p, x, visited


def check2_oracle_bitwise_and_shrot_lockouts():
    w = 8
    Q = 1 << w
    rng = random.Random(20261130)
    events = [rng.choice(["load", "store", "alu"]) for _ in range(300)]

    # 2a. Bitwise two-equal-bits lockout with c = 255 (-1)
    c, j, k = 255, 0, 1
    valid_words = [v for v in range(Q) if ((v >> j) & 1) == ((v >> k) & 1)]
    M0 = [rng.choice(valid_words) for _ in range(Q)]
    bit_ops = {"band": lambda a, b: a & b, "bor": lambda a, b: a | b, "bxor": lambda a, b: a ^ b}
    for op_fn in bit_ops.values():
        for aL in ("p", "x"):
            for aS, vS in [("p", "p"), ("p", "x"), ("p", "c"), ("x", "p"), ("c", "p")]:
                for u, v in [("p", "x"), ("x", "c"), ("x", "x")]:
                    alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                        p_ if u == "p" else (x_ if u == "x" else c),
                        p_ if v == "p" else (x_ if v == "x" else c),
                    )
                    M, p, x, vis = run_oracle_events(aL, aS, vS, c, alu, M0, events)
                    for a in vis:
                        assert ((a >> j) & 1) == ((a >> k) & 1)

    # 2b. Shift/rotate O_P(w) orbit bound
    palette = [0, 37, 83, 149, 211]
    c2 = 13
    max_orbit = (len(set(palette) | {0, c2})) * w + 1
    M0_pal = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
    rotl = lambda val, s: ((val << (s % w)) | (val >> (w - (s % w)))) & (Q - 1)
    sh_ops = {"shr": lambda a, b: a >> b, "shl": lambda a, b: (a << b) & (Q - 1), "rol": rotl}
    worst = 0
    for op_fn in sh_ops.values():
        for aL in ("p", "x"):
            for aS, vS in [("p", "p"), ("p", "x"), ("p", "c"), ("x", "p"), ("c", "p")]:
                for u, v in [("p", "x"), ("x", "c"), ("c", "x")]:
                    alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                        p_ if u == "p" else (x_ if u == "x" else c2),
                        p_ if v == "p" else (x_ if v == "x" else c2),
                    )
                    _, _, _, vis = run_oracle_events(aL, aS, vS, c2, alu, M0_pal, events)
                    assert len(vis) <= max_orbit
                    worst = max(worst, len(vis))
    print(f"[OK] Check 2: Omniscient-oracle bitwise bitEq (c=255) & shrot orbit bounds verified (max visited = {worst} <= {max_orbit}).")


def check3_oracle_arith_mod8_and_const_store_palette():
    Q = 256
    rng = random.Random(7)
    events = [rng.choice(["load", "store", "alu"]) for _ in range(400)]
    arith_ops = {
        "add": lambda a, b: (a + b) % Q,
        "sub": lambda a, b: (a - b) % Q,
        "rsub": lambda a, b: (b - a) % Q,
        "mul": lambda a, b: (a * b) % Q,
    }
    # 3a. Literal-free mod-8 lockout (including aS = c, vS = p!)
    M0_m8 = [rng.randrange(0, Q, 8) for _ in range(Q)]
    for op_fn in arith_ops.values():
        for aL in ("p", "x"):
            for aS, vS in [("p", "p"), ("p", "x"), ("x", "p"), ("c", "p")]:
                for u, v in [("p", "x"), ("x", "p"), ("x", "x")]:
                    alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                        p_ if u == "p" else x_,
                        p_ if v == "p" else x_,
                    )
                    _, _, _, vis = run_oracle_events(aL, aS, vS, 13, alu, M0_m8, events)
                    assert all(a % 8 == 0 for a in vis)

    # 3b. Unary const-store bounded palette (vS = c, !hasP)
    palette = [0, 40, 80, 120, 160]
    c = 1
    B = set(palette) | {0, c}
    M0_pal = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
    for op_fn in arith_ops.values():
        for aL in ("p", "x"):
            for u, v in [("x", "x"), ("x", "c"), ("c", "x")]:
                alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                    x_ if u == "x" else c,
                    x_ if v == "x" else c,
                )
                _, _, _, vis = run_oracle_events(aL, "p", "c", c, alu, M0_pal, events)
                assert len(vis) <= 2 * len(B) + 1
    print("[OK] Check 3: Omniscient-oracle literal-free arith mod-8 lockout & unary const-store palette closure verified.")


if __name__ == "__main__":
    check1_exact_26244_partition()
    check2_oracle_bitwise_and_shrot_lockouts()
    check3_oracle_arith_mod8_and_const_store_palette()
    print("\nALL 3 CHECKS PASSED.")
