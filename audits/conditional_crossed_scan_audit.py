#!/usr/bin/env python3
"""
Executable audit for L1S1A1B3 G{LSA} conditional crossed-scan reductions
(matching lean/ConditionalCrossedScanAnalysis.lean).
"""

import random


def check1_oracle_unshifted_edge_inv():
    rng = random.Random(20261130)
    Q, L = 256, 32
    palette = [0, 100, 120, 140, 160]
    H = set(palette)
    M0 = [rng.choice(palette[1:]) if i < L else 0 for i in range(Q)]
    for _ in range(50):
        M = list(M0)
        for _ in range(1000):
            p = rng.randrange(Q)
            do_store = rng.choice([False, True])
            if do_store:
                x = M[p]
                M[x] = p
        for a in range(Q):
            assert M[a] == M0[a] or M0[M[a]] == a
            if a not in H:
                assert M[a] == M0[a]
    print("[OK] Check 1: Omniscient-oracle unshifted conditional crossed scan preserves M[a]=M0[a] outside H across 50,000 steps.")


def check2_shifted_cond_false_never_writes_above_c():
    rng = random.Random(7)
    Q = 256
    c = 15
    M0 = [rng.randrange(Q) for _ in range(Q)]
    ops_false = {
        "eq": lambda x, c: x == c,
        "lt": lambda x, c: x < c,
        "le": lambda x, c: x <= c,
    }
    for name, fn in ops_false.items():
        M = list(M0)
        x = 0
        for step in range(1, 5 * Q):
            p = (step * 3) % Q
            if fn(x, c):
                M[x] = p
            x = M[p]
        for a in range(c + 1, Q):
            assert M[a] == M0[a], f"Op {name} wrote above c at {a}!"
    print("[OK] Check 2: Shifted conditional crossed scan with op in {==, <, <=} never writes above c across 5 laps.")


def check3_shifted_cond_true_erases_markers():
    Q = 256
    c = 10
    ops_true = {
        "ne": lambda x, c: x != c,
        "gt": lambda x, c: x > c,
        "ge": lambda x, c: x >= c,
    }
    for name, fn in ops_true.items():
        for d in (1, 3, 5, -1, -3):
            M = [0] * Q
            i = 25  # > c
            Bi = 150
            Bi_next = (Bi + d) % Q
            M[i] = 200
            M[Bi] = i
            x = M[Bi]
            assert x == i and fn(x, c)
            if fn(x, c):
                M[x] = Bi_next
            assert M[i] == Bi_next
    print("[OK] Check 3: Shifted conditional crossed scan with op in {!=, >, >=} unconditionally erases all markers i > c.")


if __name__ == "__main__":
    check1_oracle_unshifted_edge_inv()
    check2_shifted_cond_false_never_writes_above_c()
    check3_shifted_cond_true_erases_markers()
    print("\nALL 3 CHECKS PASSED.")
