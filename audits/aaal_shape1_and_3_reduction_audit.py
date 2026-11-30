#!/usr/bin/env python3
"""
Executable audit for L1S0A3B2 C:AAAL Shape 1 (G = rsub, F in {add, sub}) 2k-step
public stride-c scan + 1-accumulator reduction, and Shape 3 (F = rsub, G = add)
exact 2-step triangular-counter cancellation (matching lean/AaalShape1And3Reduction.lean).
"""

import random


def check1_shape1_rsub_add_2k_public_scan_and_header_offset():
    Q = 4096
    L = 64
    rng = random.Random(20261130)
    # Place public header M[0] = Q // 2 and small file words in {0, 2, 4, 6} on [1, L)
    # so EVERY odd step stays deep inside zero memory [L, Q) across the ENTIRE lap!
    for c in (1, 3, 5, 7):
        M = [0] * Q
        M[0] = Q // 2
        for i in range(1, L):
            M[i] = rng.choice([0, 2, 4, 6])
        f = lambda x, c=c: (x + c) % Q
        p, y = 0, 0
        odd_in_zero = 0
        for k in range(L):
            assert p == (k * c) % Q, f"Even step {2*k} deviated: {p} != {(k*c)%Q}"
            # Step 2k -> 2k+1
            y1 = (f(M[p]) - y) % Q
            p1 = (p + y1) % Q
            assert L <= p1 < Q and M[p1] == 0, f"Odd step {2*k+1} hit file at {p1}!"
            odd_in_zero += 1
            # Step 2k+1 -> 2k+2
            y2 = (f(M[p1]) - y1) % Q
            p2 = (p1 + y2) % Q
            assert y2 == (y + (c - f(M[p]))) % Q
            p, y = p2, y2
        assert odd_in_zero == L
    print("[OK] Check 1: Shape 1 (G=rsub, F=add) with M[0]=Q/2 keeps 100% of odd steps in [L, Q) and reduces even steps to public stride-c 1-accum scan.")


def check2_shape1_rsub_sub_two_step_cancel():
    Q = 256
    rng = random.Random(42)
    for c in (1, 3, 5, 17):
        f = lambda x, c=c: (x ^ c) % Q  # arbitrary f with f(0) = c!
        assert f(0) == c
        for _ in range(200):
            M = [rng.randrange(Q) for _ in range(Q)]
            p = rng.randrange(Q)
            y = rng.randrange(Q)
            y1 = (f(M[p]) - y) % Q
            p1 = (p - y1) % Q
            M[p1] = 0
            y2 = (f(M[p1]) - y1) % Q
            p2 = (p1 - y2) % Q
            assert p2 == (p - c) % Q
    print("[OK] Check 2: Shape 1 (G=rsub, F=sub) exact 2-step -c cancellation verified across 800 random states.")


def check3_shape3_rsub_add_z_cancellation():
    Q = 512
    rng = random.Random(7)
    for c in (1, 3, 5, 9):
        M = [rng.randrange(8) if i < 64 else 0 for i in range(Q)]
        for _ in range(200):
            p = rng.randrange(Q)
            z = rng.randrange(Q)
            p1 = (z + M[p] - p) % Q
            z1 = (z + c) % Q
            p2 = (z1 + M[p1] - p1) % Q
            expected = (p + c + M[p1] - M[p]) % Q
            assert p2 == expected
    print("[OK] Check 3: Shape 3 (F=rsub, G=add, f=addc) exact 2-step cancellation of triangular counter z verified across 800 states.")


if __name__ == "__main__":
    check1_shape1_rsub_add_2k_public_scan_and_header_offset()
    check2_shape1_rsub_sub_two_step_cancel()
    check3_shape3_rsub_add_z_cancellation()
    print("\nALL 3 CHECKS PASSED.")
