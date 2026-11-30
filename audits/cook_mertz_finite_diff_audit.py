#!/usr/bin/env python3
"""
Executable audit for Moonshot #1: General-degree Cook–Mertz (STOC 2024) catalytic
polynomial evaluation via exact k-th forward finite differences
(matching lean/CookMertzFiniteDifferenceCatalytic.lean).
"""

import math
import random


def exec_finite_diff_cat(pos, a, f, k, reg):
    r_out, r_a = reg
    if k == 0:
        return (r_out + f(r_a) if pos else r_out - f(r_a), r_a)
    s1 = exec_finite_diff_cat(not pos, a, f, k - 1, (r_out, r_a))
    s2 = (s1[0], s1[1] + a)
    s3 = exec_finite_diff_cat(pos, a, f, k - 1, s2)
    return (s3[0], s3[1] - a)


def check1_general_degree_garbage_cancellation():
    rng = random.Random(20261130)
    for deg in range(1, 7):
        for _ in range(25):
            # Arbitrary polynomial P(x) = sum_{i <= deg} c_i x^i
            coeffs = [rng.randint(-15, 15) for _ in range(deg + 1)]
            P = lambda x, cs=coeffs: sum(c * (x ** i) for i, c in enumerate(cs))
            a = rng.randint(-10, 10)
            out0 = rng.randint(-1000, 1000)
            A0 = rng.randint(-1000, 1000)
            out_res, A_res = exec_finite_diff_cat(True, a, P, deg, (out0, A0))
            expected_delta = math.factorial(deg) * coeffs[deg] * (a ** deg)
            assert A_res == A0, f"Catalytic register not restored: {A_res} != {A0}"
            assert out_res == out0 + expected_delta
            # Also verify degree + 1 difference vanishes identically!
            out_z, A_z = exec_finite_diff_cat(True, a, P, deg + 1, (out0, A0))
            assert A_z == A0 and out_z == out0
    print("[OK] Check 1: General-degree Cook–Mertz finite-difference catalytic engine verified across degrees 1..6 (exact k!*c_k*a^k & bit-for-bit A0 restoration).")


def check2_modular_field_extraction_over_Fp():
    # Over a prime field F_p with p > deg, dividing by (deg!)^{-1} mod p recovers c_deg * a^deg cleanly!
    p = 1000003
    rng = random.Random(7)
    for deg in (2, 3, 4, 5):
        inv_fact = pow(math.factorial(deg), p - 2, p)
        for _ in range(20):
            coeffs = [rng.randrange(p) for _ in range(deg + 1)]
            P = lambda x, cs=coeffs: sum(c * pow(x, i, p) for i, c in enumerate(cs)) % p
            a = rng.randrange(p)
            A0 = rng.randrange(p)
            out0 = rng.randrange(p)
            out_res, A_res = exec_finite_diff_cat(True, a, P, deg, (out0, A0))
            assert A_res == A0
            extracted = ((out_res - out0) * inv_fact) % p
            assert extracted == (coeffs[deg] * pow(a, deg, p)) % p
    print("[OK] Check 2: Exact modular F_p recovery of c_d * a^d (dividing out d! mod p) verified across degrees 2..5.")


if __name__ == "__main__":
    check1_general_degree_garbage_cancellation()
    check2_modular_field_extraction_over_Fp()
    print("\nALL 2 CHECKS PASSED.")
