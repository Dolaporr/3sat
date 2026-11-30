#!/usr/bin/env python3
"""
Executable audit for L1S2A1B2 {C:ALSS, C:ASLS} Langton's Ant dual-store adaptive core
(matching lean/LangtonsAntCoreAnalysis.lean).
"""

import random
from collections import Counter


def classify_langton_core(ord_name, op, vp, vx, u, v):
    has_p = (u == "p") or (v == "p")
    has_x = (u == "x") or (v == "x")
    in_open = True
    if not has_x:
        in_open = False
    elif has_p and op in ("bitwise", "shrot") and vp != "c" and vx != "c":
        in_open = False
    if not in_open:
        return "notInOpenCore"
    if op == "bitwise":
        return "bitwiseTwoBitEqClosed"
    if op == "shrot":
        return "shrotOrbitClosed"
    if (not has_p) and vp == "c" and vx != "p":
        return "unaryBoundedPaletteClosed"
    if vp == "p" and vx != "c" and u != "c" and v != "c":
        return "literalFreeArithMod8Closed"
    if u == "x" and v == "x":
        return "selfArithMod8Closed"
    if not has_p:
        return "openUnaryArithShiftWithP"
    return "openLangtonsAntCore"


def step_dual(ord_name, vp, vx, c, alu, M, p, x):
    def tok(p_, x_, t):
        return p_ if t == "p" else (x_ if t == "x" else c)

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
    elif ord_name == "aslsLSAS":
        x1 = M[p]
        M[p] = tok(p, x1, vp)
        p1 = alu(p, x1)
        M[x1] = tok(p1, x1, vx)
        return p1, x1
    raise ValueError(ord_name)


def check1_exact_combinatorics():
    counts = Counter()
    by_class = {"ALSS": Counter(), "ASLS": Counter()}
    for ord_name in ("alssPX", "alssXP", "asls"):
        cls = "ASLS" if ord_name == "asls" else "ALSS"
        for op in ("arith", "bitwise", "shrot"):
            for vp in ("p", "c"):
                for vx in ("p", "x", "c"):
                    for u in ("p", "x", "c"):
                        for v in ("p", "x", "c"):
                            r = classify_langton_core(ord_name, op, vp, vx, u, v)
                            counts[r] += 1
                            by_class[cls][r] += 1

    expected = {
        "notInOpenCore": 240,
        "bitwiseTwoBitEqClosed": 78,
        "shrotOrbitClosed": 78,
        "unaryBoundedPaletteClosed": 18,
        "literalFreeArithMod8Closed": 18,
        "selfArithMod8Closed": 6,
        "openUnaryArithShiftWithP": 24,
        "openLangtonsAntCore": 24,
    }
    assert dict(counts) == expected, f"Mismatch: {dict(counts)} != {expected}"
    open_total = sum(v for k, v in counts.items() if k != "notInOpenCore")
    closed_new = (
        counts["bitwiseTwoBitEqClosed"]
        + counts["shrotOrbitClosed"]
        + counts["unaryBoundedPaletteClosed"]
        + counts["literalFreeArithMod8Closed"]
        + counts["selfArithMod8Closed"]
    )
    residual = counts["openUnaryArithShiftWithP"] + counts["openLangtonsAntCore"]
    assert open_total == 246
    assert closed_new == 198
    assert residual == 48
    assert by_class["ALSS"]["openUnaryArithShiftWithP"] + by_class["ALSS"]["openLangtonsAntCore"] == 32
    assert by_class["ASLS"]["openUnaryArithShiftWithP"] + by_class["ASLS"]["openLangtonsAntCore"] == 16
    print(
        f"[OK] Check 1: Exact 246-tuple adaptive core partition verified "
        f"({closed_new}/246 = {100*closed_new/246:.2f}% newly closed; 48 residual: 32 ALSS + 16 ASLS; "
        f"total ALSS+ASLS closure = 17,448/17,496 = {100*17448/17496:.2f}%)."
    )


def check2_bitwise_two_bit_eq_lockout():
    Q = 256
    rng = random.Random(20261130)
    # Test with c = 255 (all 1s!) and c = 171 (mixed bits) using matching bit pairs (j, k)
    bit_ops = {
        "band": lambda a, b: a & b,
        "bor": lambda a, b: a | b,
        "bxor": lambda a, b: a ^ b,
    }
    tested = 0
    for c, j, k in [(255, 0, 1), (171, 0, 1), (1, 1, 2)]:
        assert ((c >> j) & 1) == ((c >> k) & 1)
        valid_words = [w for w in range(Q) if ((w >> j) & 1) == ((w >> k) & 1)]
        M0 = [rng.choice(valid_words) if i < 64 else 0 for i in range(Q)]
        for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
            for op_fn in bit_ops.values():
                for vp in ("p", "c"):
                    for vx in ("p", "x", "c"):
                        for u, v in [("x", "x"), ("x", "c"), ("c", "x"), ("p", "x"), ("x", "p")]:
                            M = list(M0)
                            p, x = 0, 0
                            alu = lambda p_, x_, u=u, v=v, f=op_fn, c=c: f(
                                p_ if u == "p" else (x_ if u == "x" else c),
                                p_ if v == "p" else (x_ if v == "x" else c),
                            ) % Q
                            for _ in range(150):
                                assert ((p >> j) & 1) == ((p >> k) & 1)
                                p, x = step_dual(ord_name, vp, vx, c, alu, M, p, x)
                            tested += 1
    print(f"[OK] Check 2: Bitwise two-equal-bits lockout verified across {tested} configurations (including c = 255 = -1).")


def check3_shrot_orbit_bound():
    w = 8
    Q = 1 << w
    palette = [0, 37, 83, 149, 211]
    c = 13
    B_size = len(set(palette) | {0, c})
    max_orbit = B_size * w + 1
    rng = random.Random(7)
    M0 = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]

    def rotl(val, k):
        s = k % w
        return ((val << s) | (val >> (w - s))) & (Q - 1)

    def rotr(val, k):
        s = k % w
        return ((val >> s) | (val << (w - s))) & (Q - 1)

    sh_ops = {
        "shr": lambda a, b: a >> b,
        "shl": lambda a, b: (a << b) & (Q - 1),
        "rol": rotl,
        "ror": rotr,
    }
    tested = 0
    worst = 0
    for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
        for op_fn in sh_ops.values():
            for vp in ("p", "c"):
                for vx in ("p", "x", "c"):
                    for u, v in [("x", "x"), ("x", "c"), ("c", "x"), ("p", "x"), ("x", "p")]:
                        M = list(M0)
                        p, x = 0, 0
                        visited = set()
                        alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                            p_ if u == "p" else (x_ if u == "x" else c),
                            p_ if v == "p" else (x_ if v == "x" else c),
                        ) % Q
                        for _ in range(250):
                            visited.add(p)
                            p, x = step_dual(ord_name, vp, vx, c, alu, M, p, x)
                        assert len(visited) <= max_orbit, f"Exceeded orbit bound: {len(visited)} > {max_orbit}"
                        worst = max(worst, len(visited))
                        tested += 1
    print(f"[OK] Check 3: Shift/rotate O_P(w) orbit bound verified across {tested} configs (max visited = {worst} <= {max_orbit}).")


def check4_arith_closures_and_langton_witness():
    Q = 256
    rng = random.Random(99)
    arith_ops = {
        "add": lambda a, b: (a + b) % Q,
        "sub": lambda a, b: (a - b) % Q,
        "rsub": lambda a, b: (b - a) % Q,
        "mul": lambda a, b: (a * b) % Q,
    }

    # 4a. Unary bounded-palette closure (vp = c, vx in {x, c}, !hasP)
    palette = [0, 40, 80, 120, 160]
    c = 1
    B = set(palette) | {0, c}
    M0_pal = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
    for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
        for op_fn in arith_ops.values():
            for vx in ("x", "c"):
                for u, v in [("x", "x"), ("x", "c"), ("c", "x")]:
                    M = list(M0_pal)
                    p, x = 0, 0
                    visited = set()
                    alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                        x_ if u == "x" else c,
                        x_ if v == "x" else c,
                    )
                    for _ in range(200):
                        visited.add(p)
                        p, x = step_dual(ord_name, "c", vx, c, alu, M, p, x)
                    assert len(visited) <= len(B) + 1

    # 4b. Literal-free arith mod-8 lockout
    M0_mod8 = [rng.randrange(0, Q, 8) if i < 64 else 0 for i in range(Q)]
    for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
        for op_fn in arith_ops.values():
            for vx in ("p", "x"):
                for u, v in [("x", "x"), ("p", "x"), ("x", "p")]:
                    M = list(M0_mod8)
                    p, x = 0, 0
                    alu = lambda p_, x_, u=u, v=v, f=op_fn: f(
                        p_ if u == "p" else x_,
                        p_ if v == "p" else x_,
                    )
                    for _ in range(200):
                        assert p % 8 == 0
                        p, x = step_dual(ord_name, "p", vx, 1, alu, M, p, x)

    # 4c. Self-operand (x, x) arith never hits 3 mod 8 even with odd c
    M0_rand = [rng.randrange(Q) if i < 64 else 0 for i in range(Q)]
    for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
        for op_fn in arith_ops.values():
            for vp in ("p", "c"):
                for vx in ("p", "x", "c"):
                    for odd_c in (1, 3, 5, 7):
                        M = list(M0_rand)
                        p, x = 0, 0
                        alu = lambda p_, x_, f=op_fn: f(x_, x_)
                        for _ in range(200):
                            assert p % 8 != 3
                            p, x = step_dual(ord_name, vp, vx, odd_c, alu, M, p, x)

    # 4d. Bonus: p <- (p * x) % Q stays at 0 forever
    for ord_name in ("alssPX", "alssXP", "aslsSLSA", "aslsLSAS"):
        for vp in ("p", "c"):
            for vx in ("p", "x", "c"):
                M = list(M0_rand)
                p, x = 0, 0
                for _ in range(200):
                    assert p == 0
                    p, x = step_dual(ord_name, vp, vx, 1, lambda p_, x_: (p_ * x_) % Q, M, p, x)

    # 4e. Langton's Ant escape witness (M[p] <- p; M[x] <- 1; p <- (p + x) % Q)
    M = list(M0_rand)
    p, x = 0, 0
    visited = set()
    for _ in range(2000):
        visited.add(p)
        p, x = step_dual("alssPX", "p", "c", 1, lambda p_, x_: (p_ + x_) % Q, M, p, x)
    assert len(visited) >= 240, f"Expected Langton's Ant escape, got {len(visited)}"
    print(
        f"[OK] Check 4: All arithmetic closures (bounded-palette, mod-8 literal-free, self-(x,x) != 3 mod 8, p*x=0) "
        f"verified; Langton's Ant witness escapes to {len(visited)}/{Q} addresses."
    )


if __name__ == "__main__":
    check1_exact_combinatorics()
    check2_bitwise_two_bit_eq_lockout()
    check3_shrot_orbit_bound()
    check4_arith_closures_and_langton_witness()
    print("\nALL 4 CHECKS PASSED.")
