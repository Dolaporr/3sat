#!/usr/bin/env python3
"""
Executable audit for the branch-steered adaptive cursor lower bound
(`if cond: y <- y + c else: p <- p + y` and XOR variant `p <- p ^ y`,
matching lean/BranchSteeredAdaptiveLowerBound.lean).
"""

import random


def check1_displacement_bound_and_tightness():
    rng = random.Random(20261130)
    for c in (1, 3, 5):
        # Exact tightness: T//2 y-increments then T//2 p-advances hits 4*disp == c*T^2!
        for T in (20, 64, 100):
            y = 0
            disp = 0
            for _ in range(T // 2):
                y += c
            for _ in range(T // 2):
                disp += y
            assert 4 * disp == c * T * T
        # Random branch traces satisfy 4*disp <= c*T^2
        for _ in range(100):
            T = rng.randint(10, 120)
            y = 0
            disp = 0
            for _ in range(T):
                if rng.choice([False, True]):
                    y += c
                else:
                    disp += y
            assert 4 * disp <= c * T * T
    print("[OK] Check 1: Displacement bound `4 * totalDisp <= c * T^2` and exact AM-GM tightness verified.")


def check2_crossing_bound_and_d1_wraparound_witness():
    # Verify wrap-to-crossing arithmetic and D=1 tightness witness (`y = L//2`)
    Q = 4096
    L = 256
    half = L // 2  # Alice: [0, 128), Bob: [128, 256)
    c = 1
    # Pump y up to half (= 128), then advance p by +y repeatedly to generate crossings!
    p = 0
    y = 0
    steps = 0
    disp = 0
    crossings = 0
    prev_own = 0  # 0: Alice (< half), 1: Bob/rest (>= half)
    for _ in range(half):
        y += c
        steps += 1
    # Run 400 p-advances
    for _ in range(400):
        p = (p + y) % Q
        disp += y
        steps += 1
        own = 0 if p < half else 1
        if own != prev_own:
            crossings += 1
            prev_own = own
    wraps = disp // Q
    assert wraps * Q <= disp
    assert crossings <= 2 * wraps + 2
    assert 4 * disp <= c * steps * steps
    # Check lower-bound inequality for k = 100, B0 = 0, B = 8
    k, B0, B = 100, 0, 8
    if k <= B0 + crossings * B:
        assert 2 * ((k - B0) * Q) <= (4 * Q + c * steps * steps) * B
    print(
        f"[OK] Check 2: Wraparound crossing bound verified (T={steps}, wraps={wraps}, "
        f"crossings={crossings} <= 2*wraps+2={2*wraps+2}, 4*disp={4*disp} <= c*T^2={c*steps*steps})."
    )


def check3_xor_msb_barrier():
    for r in range(1, 9):
        lim = 1 << r
        for p in range(0, lim, max(1, lim // 17)):
            for y in range(0, lim, max(1, lim // 19)):
                assert (p ^ y) < lim
    # Trace `if cond: y <- y + c else: p <- p ^ y`: cannot reach >= 2^r while y < 2^r
    r = 6
    lim = 1 << r
    c = 3
    p, y = 0, 0
    steps = 0
    while y + c < lim:
        y += c
        p ^= y
        steps += 1
        assert p < lim
    assert steps == (lim - 1) // c
    print("[OK] Check 3: XOR branch-steered MSB barrier (`p < 2^r` while `y < 2^r`) verified across r=1..8.")


if __name__ == "__main__":
    check1_displacement_bound_and_tightness()
    check2_crossing_bound_and_d1_wraparound_witness()
    check3_xor_msb_barrier()
    print("\nALL 3 CHECKS PASSED.")
