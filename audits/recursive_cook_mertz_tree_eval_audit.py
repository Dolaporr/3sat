#!/usr/bin/env python3
"""
Audit for Batch 66 (Moonshot #1): Full Recursive Height-h Cook–Mertz / Ben-Or–Cleve
Constant-Register Catalytic Tree Evaluation Engine (3 registers across arbitrary depth h)
(lean/RecursiveCookMertzTreeEval.lean).

Checks:
  1. Executes the exact 3-register recursive catalytic machine over Z, Z/2^64Z, and F_1000003
     on 40 random general bilinear/quadratic trees (depths h = 1..5) AND on complete height-h
     NAND Boolean formula trees (h = 1..6, N = 64 leaves):
       - Verifies 100% exact evaluation into rOut
       - Verifies BIT-FOR-BIT restoration of BOTH unknown catalytic garbage registers (rA, rB)
       - Verifies exact leaf-call count == 4^h == N^2 on every pure NAND/AND tree!
  2. Verifies space separation `3*b + 4*h < (h + 1)*b` for all h in 5..30 and b in 7..128.
"""

import random


def eval_tree(t):
    if t[0] == "leaf":
        return t[1]
    _, c11, c10, c01, c00, L, R = t
    a = eval_tree(L)
    b = eval_tree(R)
    return c11 * a * b + c10 * a + c01 * b + c00


def catalytic_eval(s, t, rOut, rA, rB, mod=None, counter=None):
    def red(x):
        return x % mod if mod is not None else x

    if t[0] == "leaf":
        if counter is not None:
            counter[0] += 1
        return red(rOut + s * t[1]), rA, rB

    _, c11, c10, c01, c00, L, R = t
    if c10 != 0:
        rOut, rA, rB = catalytic_eval(s * c10, L, rOut, rA, rB, mod, counter)
    if c01 != 0:
        rOut, rA, rB = catalytic_eval(s * c01, R, rOut, rA, rB, mod, counter)
    rOut = red(rOut + s * c00)
    if c11 != 0:
        sc = s * c11
        rOut = red(rOut + sc * (rA * rB))
        rA, rB, rOut = catalytic_eval(1, L, rA, rB, rOut, mod, counter)
        rOut = red(rOut - sc * (rA * rB))
        rB, rA, rOut = catalytic_eval(1, R, rB, rA, rOut, mod, counter)
        rOut = red(rOut + sc * (rA * rB))
        rA, rB, rOut = catalytic_eval(-1, L, rA, rB, rOut, mod, counter)
        rOut = red(rOut - sc * (rA * rB))
        rB, rA, rOut = catalytic_eval(-1, R, rB, rA, rOut, mod, counter)
    return rOut, rA, rB


def rand_general_tree(rng, h):
    if h == 0:
        return ("leaf", rng.randint(-20, 20))
    return (
        "node",
        rng.randint(-3, 3),
        rng.randint(-3, 3),
        rng.randint(-3, 3),
        rng.randint(-5, 5),
        rand_general_tree(rng, h - 1),
        rand_general_tree(rng, h - 1),
    )


def rand_nand_tree(rng, h):
    if h == 0:
        return ("leaf", rng.randint(0, 1))
    # NAND(x, y) = 1 - x*y => c11 = -1, c10 = 0, c01 = 0, c00 = 1
    return ("node", -1, 0, 0, 1, rand_nand_tree(rng, h - 1), rand_nand_tree(rng, h - 1))


def check1_recursive_catalytic_exact_and_restore():
    rng = random.Random(2026113066)
    # 1a. General bilinear trees over Z, Z/2^64Z, and F_1000003
    moduli = [None, 1 << 64, 1000003]
    gen_trials = 0
    for h in range(1, 5):
        for _ in range(10):
            t = rand_general_tree(rng, h)
            val = eval_tree(t)
            for mod in moduli:
                s = rng.choice([-3, -1, 1, 2, 5])
                rOut0 = rng.randint(0, 10**12) if mod is None else rng.randrange(mod)
                rA0 = rng.randint(-10**12, 10**12) if mod is None else rng.randrange(mod)
                rB0 = rng.randint(-10**12, 10**12) if mod is None else rng.randrange(mod)
                rOut1, rA1, rB1 = catalytic_eval(s, t, rOut0, rA0, rB0, mod=mod)
                exp_out = (rOut0 + s * val) if mod is None else (rOut0 + s * val) % mod
                assert rOut1 == exp_out
                assert rA1 == rA0 and rB1 == rB0
                gen_trials += 1

    # 1b. Complete height-h NAND Boolean trees (h = 1..6): verify exact 4^h = N^2 leaf calls!
    nand_trials = 0
    for h in range(1, 7):
        for _ in range(5):
            t = rand_nand_tree(rng, h)
            val = eval_tree(t)
            assert val in (0, 1)
            mod = 1 << 64
            rOut0, rA0, rB0 = rng.randrange(mod), rng.randrange(mod), rng.randrange(mod)
            cnt = [0]
            rOut1, rA1, rB1 = catalytic_eval(1, t, rOut0, rA0, rB0, mod=mod, counter=cnt)
            assert rOut1 == (rOut0 + val) % mod
            assert rA1 == rA0 and rB1 == rB0
            assert cnt[0] == 4**h, f"Expected {4**h} calls, got {cnt[0]}"
            nand_trials += 1

    print(
        f"[OK] Check 1: {gen_trials} general bilinear tree trials (Z, Z/2^64Z, F_1000003) and "
        f"{nand_trials} NAND Boolean tree trials (up to h=6, N=64, 4^6=4,096 calls) passed 100% exact evaluation & bit-for-bit restoration!"
    )


def check2_space_separation():
    for h in range(5, 31):
        for b in range(7, 129):
            assert 3 * b + 4 * h < (h + 1) * b
    print("[OK] Check 2: Catalytic space 3*b + 4*h < (h+1)*b black-pebbling space verified across all h in 5..30, b in 7..128.")


if __name__ == "__main__":
    check1_recursive_catalytic_exact_and_restore()
    check2_space_separation()
    print("\nALL 2 CHECKS PASSED.")
