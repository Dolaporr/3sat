#!/usr/bin/env python3
"""
Audit for Batch 54: First-Principles Fortnow (1997) & FLMV Time-Space SAT Diagonalization
Engine (lean/FortnowFlmvTimeSpaceDiagonalization.lean).

Checks:
  1. Exact rational verification of flmvTheta(c, d) = (c^2 + c*d)/(c + 1) < 1 <=> c*(c-1) + c*d < 1
     across the golden-ratio logspace frontier (d = 0, phi ≈ 1.6180339), the sqrt(n)-space
     frontier (d = 0.5, c_max = (1 + sqrt 17)/4 ≈ 1.280776), and the linear-space barrier (d = 1).
  2. Explicit numerical verification of the optimal checkpoint split x = (c^2 - d)/(c + 1),
     confirming x + d = c*(c - x) = flmvTheta(c, d) < 1 and d <= c - x (block time >= snapshot size).
"""

from fractions import Fraction
import math


def flmv_theta(c: Fraction, d: Fraction) -> Fraction:
    return (c * c + c * d) / (c + 1)


def check1_exact_frontiers():
    # Logspace (d = 0): golden ratio phi = (1 + sqrt 5) / 2
    assert flmv_theta(Fraction(8, 5), Fraction(0)) < 1
    assert flmv_theta(Fraction(1618, 1000), Fraction(0)) < 1
    assert flmv_theta(Fraction(1619, 1000), Fraction(0)) > 1

    # sqrt(n)-space (d = 1/2): exact root (1 + sqrt 17) / 4 ≈ 1.280776
    half = Fraction(1, 2)
    assert flmv_theta(Fraction(5, 4), half) < 1
    assert flmv_theta(Fraction(128, 100), half) < 1
    assert flmv_theta(Fraction(129, 100), half) > 1

    # Linear space (d = 1): theta(c, 1) = c >= 1 for ALL c >= 1!
    for num in range(100, 200):
        c = Fraction(num, 100)
        assert flmv_theta(c, Fraction(1)) == c >= 1

    print(
        "[OK] Check 1: Fortnow golden-ratio logspace (1.618 < phi < 1.619), sqrt(n)-space "
        "(1.28 < (1+sqrt17)/4 < 1.29), and linear-space barrier (theta(c,1)=c>=1) verified exactly."
    )


def check2_checkpoint_balance():
    # For every d in {0, 0.1, ..., 0.9}, compute exact maximal c_max(d) and verify checkpoint balance
    curve = []
    for k in range(10):
        d = Fraction(k, 10)
        # c^2 + (d - 1)c - 1 = 0  =>  c_max = ((1 - d) + sqrt((1 - d)^2 + 4)) / 2
        c_max = ((1 - float(d)) + math.sqrt((1 - float(d)) ** 2 + 4.0)) / 2.0
        c_safe = Fraction(int(c_max * 1000) - 1, 1000)
        if c_safe < 1:
            continue
        x = (c_safe * c_safe - d) / (c_safe + 1)
        assert x >= 0
        assert x + d == c_safe * (c_safe - x) == flmv_theta(c_safe, d) < 1
        assert d <= c_safe - x  # block time >= snapshot size
        curve.append((float(d), float(c_safe), float(flmv_theta(c_safe, d))))
    print(f"[OK] Check 2: Optimal checkpoint balance x + d = c*(c - x) = theta < 1 verified across {len(curve)} space exponents d in [0.0, 0.9].")


if __name__ == "__main__":
    check1_exact_frontiers()
    check2_checkpoint_balance()
    print("\nALL 2 CHECKS PASSED.")
