#!/usr/bin/env python3
"""
Audit for Batch 45: Randomized Schwartz–Zippel Offline RAM Memory Checking
& Exact `AM` vs. Deterministic `Sigma_3` Separation
(lean/SchwartzZippelRamMemoryChecking.lean).

Checks:
  1. Constructive Ruffini division & Fundamental Root-Counting Theorem over prime fields
     F_p (p = 97, 257, 1009): verifies p(x) = (x - r)*q(x) + p(r) and #roots <= deg(p)
     on 100 random nonzero polynomials.
  2. Exhaustive BEGKN offline RAM memory-checking completeness & soundness over F_257 and F_1009:
       - Valid RAM traces (W and R are permutations): 100% acceptance across ALL p challenges.
       - Forged RAM traces (even a single forged read tag in R != W): exact number of
         false-accept challenges z in F_p is ALWAYS <= T - 1 < T (soundness error <= T / p).
"""

import random


def eval_poly_mod(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def div_linear_mod(coeffs, r, p):
    """Exact mirror of Lean's `divLinear` synthetic division by (X - r) mod p."""
    if len(coeffs) <= 1:
        return []
    q = div_linear_mod(coeffs[1:], r, p)
    return [eval_poly_mod(coeffs[1:], r, p)] + q


def eval_prod_mod(tags, z, p):
    acc = 1
    for w in tags:
        acc = (acc * ((z - w) % p)) % p
    return acc


def check1_ruffini_and_root_counting():
    rng = random.Random(2026113045)
    tested = 0
    for p in (97, 257, 1009):
        for _ in range(35):
            deg = rng.randint(0, 15)
            coeffs = [rng.randrange(p) for _ in range(deg)] + [rng.randrange(1, p)]
            r = rng.randrange(p)
            q = div_linear_mod(coeffs, r, p)
            assert len(q) == deg
            pr = eval_poly_mod(coeffs, r, p)
            for _ in range(10):
                x = rng.randrange(p)
                lhs = eval_poly_mod(coeffs, x, p)
                rhs = (((x - r) % p) * eval_poly_mod(q, x, p) + pr) % p
                assert lhs == rhs
            roots = sum(1 for x in range(p) if eval_poly_mod(coeffs, x, p) == 0)
            assert roots <= deg, f"Root bound violated: {roots} > {deg}"
            tested += 1
    print(f"[OK] Check 1: Constructive Ruffini remainder identity & root-counting bound (#roots <= deg) verified across {tested} polynomials over F_97, F_257, F_1009.")


def check2_begkn_ram_memory_checking():
    rng = random.Random(202611304599)
    max_bad_ratio = 0.0
    total_forged = 0
    for p in (257, 1009):
        for T in (8, 16, 32):
            # 1. Valid trace completeness: R is an arbitrary permutation of W
            W = [rng.randrange(p) for _ in range(T)]
            R_valid = list(W)
            rng.shuffle(R_valid)
            for z in range(p):
                assert eval_prod_mod(W, z, p) == eval_prod_mod(R_valid, z, p)

            # 2. Forged traces: mutate 1 or more tags so R != W as multisets
            for _ in range(25):
                W = [rng.randrange(p) for _ in range(T)]
                R_forged = list(W)
                idx = rng.randrange(T)
                new_tag = (R_forged[idx] + rng.randrange(1, p)) % p
                R_forged[idx] = new_tag
                rng.shuffle(R_forged)
                assert sorted(W) != sorted(R_forged)

                bad = sum(1 for z in range(p) if eval_prod_mod(W, z, p) == eval_prod_mod(R_forged, z, p))
                assert bad <= T - 1 < T, f"Soundness violated: {bad} >= {T}"
                max_bad_ratio = max(max_bad_ratio, bad / p)
                total_forged += 1

    print(
        f"[OK] Check 2: BEGKN offline RAM memory checking verified over F_257 and F_1009: "
        f"100% completeness on valid traces; across {total_forged} forged traces, false-accept challenges "
        f"ALWAYS <= T - 1 < T (max observed error {max_bad_ratio:.4f})."
    )


if __name__ == "__main__":
    check1_ruffini_and_root_counting()
    check2_begkn_ram_memory_checking()
    print("\nALL 2 CHECKS PASSED.")
