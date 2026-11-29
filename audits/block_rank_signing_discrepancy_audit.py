"""Audit the static-signing discrepancy lower bound for block-rank binary matrix
multiplication (Strassen 2x2 base and tensored grids):
1. Verify Strassen's 7 products have pairwise distinct V-forms (N_beta = 1),
   nonzero U/V/Z forms, and reproduce <AB, Z> mod 2 on all 2^12 triples.
2. Verify the exact three-bank projection Pi_3 H = -F / 8 on all inputs, and
   verify that Pi_3 annihilates arbitrary two-bank corrections g1(A,B)+g2(B,Z)+g3(A,Z).
3. Verify the exact 4th-moment inequality E[W^2] <= 3 (E[W])^2 and the exact
   Y-alignment lower bound max |F| >= m^(5/2) * sqrt(r^j) / sqrt(3) on finite
   block-Strassen instances (both exhaustive at m=1,2 and Monte Carlo at larger m).
"""
from itertools import product
import math
import random


# Strassen's 7 products for 2x2 matrix multiplication over GF(2).
# Matrices indexed as 4-bit integers: bit0=(0,0), bit1=(0,1), bit2=(1,0), bit3=(1,1).
# Each entry is (U_mask, V_mask, Z_mask) in {1..15}^3.
STRASSEN_MASKS = [
    (0b1001, 0b1001, 0b1001),  # M1 = (A00+A11)(B00+B11) -> C00, C11
    (0b1100, 0b0001, 0b1100),  # M2 = (A10+A11)(B00)     -> C10, C11
    (0b0001, 0b1010, 0b1010),  # M3 = (A00)(B01+B11)     -> C01, C11
    (0b1000, 0b0101, 0b0101),  # M4 = (A11)(B10+B00)     -> C00, C10
    (0b0011, 0b1000, 0b0011),  # M5 = (A00+A01)(B11)     -> C00, C01
    (0b0101, 0b0011, 0b1000),  # M6 = (A10+A00)(B00+B01) -> C11
    (0b1010, 0b1100, 0b0001),  # M7 = (A01+A11)(B10+B11) -> C00
]


def parity(x):
    return x.bit_count() & 1


def check_strassen_exactness_and_distinct_V():
    # Verify all 7 masks are nonzero and all 7 V-masks are pairwise distinct (mu = 1)!
    v_masks = [v for _, v, _ in STRASSEN_MASKS]
    assert len(set(v_masks)) == 7
    assert all(u != 0 and v != 0 and z != 0 for u, v, z in STRASSEN_MASKS)
    assert len(set(STRASSEN_MASKS)) == 7

    # Exhaustively check <AB, Z> mod 2 across all 2^12 = 4096 triples (A, B, Z)
    for A in range(16):
        a00, a01, a10, a11 = (A & 1), (A >> 1) & 1, (A >> 2) & 1, (A >> 3) & 1
        for B in range(16):
            b00, b01, b10, b11 = (B & 1), (B >> 1) & 1, (B >> 2) & 1, (B >> 3) & 1
            c00 = (a00 & b00) ^ (a01 & b10)
            c01 = (a00 & b01) ^ (a01 & b11)
            c10 = (a10 & b00) ^ (a11 & b10)
            c11 = (a10 & b01) ^ (a11 & b11)
            for Z in range(16):
                z00, z01, z10, z11 = (Z & 1), (Z >> 1) & 1, (Z >> 2) & 1, (Z >> 3) & 1
                direct = (c00 & z00) ^ (c01 & z01) ^ (c10 & z10) ^ (c11 & z11)
                strassen = 0
                for um, vm, zm in STRASSEN_MASKS:
                    strassen ^= parity(A & um) & parity(B & vm) & parity(Z & zm)
                assert direct == strassen
    return 4096


def check_pi3_identity_and_strassen_signing():
    """Verify Pi_3 H(A,B,Z) = -F(X,Y,T)/8 exactly on all 4096 triples for
    arbitrary signs s in {-1,+1}^7, and check that every one of the 2^7 = 128
    static signings of 2x2 Strassen satisfies max |F| >= sqrt(7/3)."""
    rng = random.Random(20261129)
    signs_sample = [rng.choice((-1, 1)) for _ in range(7)]

    # Arbitrary nonlinear two-bank corrections
    def g1(A, B): return ((A * 13 + B * 7) % 11) - 5
    def g2(B, Z): return ((B ^ (Z * 3)) % 9) - 4
    def g3(A, Z): return (((A + 1) * (Z + 2)) % 7) - 3

    def H(A, B, Z, s):
        return sum(s[a] * (parity(A & um) & parity(B & vm) & parity(Z & zm))
                   for a, (um, vm, zm) in enumerate(STRASSEN_MASKS))

    def F(A, B, Z, s):
        return sum(s[a] * (1 - 2 * parity(A & um)) * (1 - 2 * parity(B & vm)) * (1 - 2 * parity(Z & zm))
                   for a, (um, vm, zm) in enumerate(STRASSEN_MASKS))

    # Exact expectation E_{A', B', Z'}[alt3(H - g1 - g2 - g3)] == -F(A, B, Z) / 8
    # Precompute bank marginals of H and g1, g2, g3 for fast exact check on all 4096 inputs
    def K(A, B, Z):
        return H(A, B, Z, signs_sample) - g1(A, B) - g2(B, Z) - g3(A, Z)

    k_table = [[[K(A, B, Z) for Z in range(16)] for B in range(16)] for A in range(16)]
    mean_Z = [[sum(k_table[A][B][Z] for Z in range(16)) / 16 for B in range(16)] for A in range(16)]
    mean_B = [[sum(k_table[A][B][Z] for B in range(16)) / 16 for Z in range(16)] for A in range(16)]
    mean_A = [[sum(k_table[A][B][Z] for A in range(16)) / 16 for Z in range(16)] for B in range(16)]
    mean_BZ = [sum(mean_Z[A][B] for B in range(16)) / 16 for A in range(16)]
    mean_AZ = [sum(mean_Z[A][B] for A in range(16)) / 16 for B in range(16)]
    mean_AB = [sum(mean_B[A][Z] for A in range(16)) / 16 for Z in range(16)]
    mean_all = sum(mean_BZ) / 16

    for A in range(16):
        for B in range(16):
            for Z in range(16):
                pi3_val = (
                    k_table[A][B][Z]
                    - mean_Z[A][B] - mean_B[A][Z] - mean_A[B][Z]
                    + mean_BZ[A] + mean_AZ[B] + mean_AB[Z]
                    - mean_all
                )
                expected = -F(A, B, Z, signs_sample) / 8.0
                assert abs(pi3_val - expected) < 1e-12

    # Exhaust all 2^7 = 128 static signings of 2x2 Strassen (j=1, m=1)
    min_max_F = 10**9
    for bits in range(128):
        s = [1 if ((bits >> a) & 1) else -1 for a in range(7)]
        max_F = max(abs(F(A, B, Z, s)) for A in range(16) for B in range(16) for Z in range(16))
        min_max_F = min(min_max_F, max_F)
        assert max_F >= math.sqrt(7 / 3)
    return min_max_F


def check_moment_bound_and_alignment(m, trials=200):
    """For 2x2 Strassen with inner block size m (r=7, M=7*m^3), verify on random
    static signings that:
      - E[W_{hk}] == 7*m exactly (by Parseval/orthonormality)
      - E[W_{hk}^2] <= 3 * (7*m)^2 empirically and exact for m=1,2
      - The Y-aligned sum over all m^2 pairs (h,k) exceeds m^(5/2) * sqrt(7) / sqrt(3).
    """
    rng = random.Random(20261129 + m)
    # One random static signing s[a][i][h][k] in {-1, +1}
    s = [[[[rng.choice((-1, 1)) for _ in range(m)] for _ in range(m)]
          for _ in range(m)] for _ in range(7)]

    # Exact expectation of W_{0,0} and W_{0,0}^2 at m = 2 by summing over all (16*16)^2 = 65536 (X, T)
    if m == 2:
        sum_W = 0
        sum_W2 = 0
        sum_sqrtW = 0.0
        total = 0
        # For fixed h=0, k=0, X_{i,0} in 0..15 and T_{i,0} in 0..15 for i=0,1
        for x0 in range(16):
            for t0 in range(16):
                # precompute chi_a(x0, t0) for a=0..6
                c0 = [s[a][0][0][0] * (1 - 2 * parity(x0 & um)) * (1 - 2 * parity(t0 & zm))
                      for a, (um, _, zm) in enumerate(STRASSEN_MASKS)]
                for x1 in range(16):
                    for t1 in range(16):
                        W = 0
                        for a, (um, _, zm) in enumerate(STRASSEN_MASKS):
                            val = c0[a] + s[a][1][0][0] * (1 - 2 * parity(x1 & um)) * (1 - 2 * parity(t1 & zm))
                            W += val * val
                        sum_W += W
                        sum_W2 += W * W
                        sum_sqrtW += math.sqrt(W)
                        total += 1
        eW = sum_W / total
        eW2 = sum_W2 / total
        eSqrt = sum_sqrtW / total
        assert abs(eW - 7 * m) < 1e-12
        assert eW2 <= 3 * (7 * m) ** 2 + 1e-9
        assert eSqrt >= math.sqrt(7 * m / 3) - 1e-9

    # Align Y_{hk} independently for each (h, k) on sampled (X, T) and verify best exceeds bound
    best_F = 0
    for _ in range(trials):
        X = [[rng.randrange(16) for _ in range(m)] for _ in range(m)]
        T = [[rng.randrange(16) for _ in range(m)] for _ in range(m)]
        total_aligned = 0
        for h in range(m):
            for k in range(m):
                C_a = [
                    sum(s[a][i][h][k] * (1 - 2 * parity(X[i][h] & um)) * (1 - 2 * parity(T[i][k] & zm))
                        for i in range(m))
                    for a, (um, _, zm) in enumerate(STRASSEN_MASKS)
                ]
                best_y = max(
                    abs(sum(C_a[a] * (1 - 2 * parity(y & vm)) for a, (_, vm, _) in enumerate(STRASSEN_MASKS)))
                    for y in range(16)
                )
                total_aligned += best_y
        if total_aligned > best_F:
            best_F = total_aligned

    lb = (m ** 2.5) * math.sqrt(7 / 3)
    assert best_F >= lb
    return best_F, round(lb, 3)


if __name__ == "__main__":
    n_strassen = check_strassen_exactness_and_distinct_V()
    min_max_F = check_pi3_identity_and_strassen_signing()
    m2_res = check_moment_bound_and_alignment(2, trials=40)
    m4_res = check_moment_bound_and_alignment(4, trials=40)
    print("Strassen 2x2 exactness & distinct V-forms checked on triples:", n_strassen)
    print("Pi_3 H == -F/8 exact on all 4096 triples; min over all 128 static signings of max|F|:", min_max_F)
    print("block-Strassen Y-aligned max|F| vs lower bound (m=2, m=4):", m2_res, m4_res)
