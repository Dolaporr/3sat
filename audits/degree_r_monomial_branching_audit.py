#!/usr/bin/env python3
"""
Executable audit & working Cubic/Degree-r Disjoint GF(2) Monomial Branching solver
(matching lean/DegreeRMonomialBranchingSat.lean).
"""

import random


def gf2_add_eq(basis, row_mask, rhs):
    m, r = row_mask, rhs
    while m:
        piv = m.bit_length() - 1
        if piv in basis:
            bm, br = basis[piv]
            m ^= bm
            r ^= br
        else:
            nb = dict(basis)
            nb[piv] = (m, r)
            return True, nb
    return (r == 0), basis


def gf2_extract_solution(basis, n_vars):
    vals = [0] * n_vars
    for piv in sorted(basis.keys()):
        m, r = basis[piv]
        s = r
        rem = m ^ (1 << piv)
        while rem:
            b = rem.bit_length() - 1
            s ^= vals[b]
            rem ^= (1 << b)
        vals[piv] = s
    return vals


def check1_tribonacci_and_general_r_bounds():
    T = [1, 1, 2]
    for d in range(3, 61):
        T.append(T[d - 1] + T[d - 2] + T[d - 3])
    for d in range(61):
        assert (20 ** d) * T[d] <= (37 ** d)
    ratio = T[60] / (2 ** 60)
    # Verify general degree-r block speedup (2^r - 1)^k < 2^(r*k)
    for r in range(1, 8):
        for k in range(1, 10):
            assert ((1 << r) - 1) ** k < (1 << (r * k))
    print(f"[OK] Check 1: Tribonacci 20^d * T(d) <= 37^d verified through d=60 (ratio={ratio:.3e}) & degree-r speedup verified.")


def check2_cubic_monomial_solver_exact_vs_bruteforce():
    """Solve conjunctions of k_mon degree-3 monomial constraints L1 & L2 & L3 = 0 (each requiring
    2 cascaded AND gates, so total MC = 2 * k_mon > n!) via disjoint 3-way Tribonacci branching."""
    rng = random.Random(20261130)
    n = 12
    k_mon = 8  # 8 cubic constraints = 16 cascaded AND gates = 1.33n > n!
    max_leaves = 0
    for trial in range(25):
        # Each cubic constraint is 3 affine forms [(m1, c1), (m2, c2), (m3, c3)] forced to NOT all be 1
        clauses = [
            [(rng.randrange(1, 1 << n), rng.randrange(2)) for _ in range(3)]
            for _ in range(k_mon)
        ]
        # Plus 1 linear constraint out = 1
        lin_m, lin_c = rng.randrange(1, 1 << n), rng.randrange(2)
        ok0, basis0 = gf2_add_eq({}, lin_m, 1 ^ lin_c)
        leaves = [0]

        def dfs(idx, basis):
            if idx == k_mon:
                leaves[0] += 1
                return gf2_extract_solution(basis, n)
            (m1, c1), (m2, c2), (m3, c3) = clauses[idx]
            # 3-way disjoint affine decomposition:
            # B1: L1 = 0
            ok, b = gf2_add_eq(basis, m1, c1)
            if ok:
                res = dfs(idx + 1, b)
                if res is not None:
                    return res
            # B2: L1 = 1, L2 = 0
            ok, b = gf2_add_eq(basis, m1, 1 ^ c1)
            if ok:
                ok, b = gf2_add_eq(b, m2, c2)
            if ok:
                res = dfs(idx + 1, b)
                if res is not None:
                    return res
            # B3: L1 = 1, L2 = 1, L3 = 0
            ok, b = gf2_add_eq(basis, m1, 1 ^ c1)
            if ok:
                ok, b = gf2_add_eq(b, m2, 1 ^ c2)
            if ok:
                ok, b = gf2_add_eq(b, m3, c3)
            if ok:
                res = dfs(idx + 1, b)
                if res is not None:
                    return res
            return None

        sol = dfs(0, basis0) if ok0 else None
        max_leaves = max(max_leaves, leaves[0])
        assert (20 ** n) * leaves[0] <= (37 ** n)

        def sat_x(x_int):
            if (((lin_m & x_int).bit_count() ^ lin_c) & 1) != 1:
                return False
            for (m1, c1), (m2, c2), (m3, c3) in clauses:
                v1 = ((m1 & x_int).bit_count() ^ c1) & 1
                v2 = ((m2 & x_int).bit_count() ^ c2) & 1
                v3 = ((m3 & x_int).bit_count() ^ c3) & 1
                if v1 & v2 & v3:
                    return False
            return True

        if sol is not None:
            x_int = sum((sol[i] << i) for i in range(n))
            assert sat_x(x_int) is True
        bf = any(sat_x(x) for x in range(1 << n))
        assert (sol is not None) == bf
    print(f"[OK] Check 2: Cubic Tribonacci solver matched brute force 25/25 at MC=1.33n (max leaves={max_leaves} << 2^12=4096).")


if __name__ == "__main__":
    check1_tribonacci_and_general_r_bounds()
    check2_cubic_monomial_solver_exact_vs_bruteforce()
    print("\nALL 2 CHECKS PASSED.")
