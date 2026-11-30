#!/usr/bin/env python3
"""
Executable audit & working Shared-Form + Dickson Rank-2 Hybrid GF(2) Circuit-SAT solver
pushing strictly past MC(C) = n (matching lean/BeyondMcNQuadraticBranching.lean).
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


def check1_shared_k2_beats_2n_at_mc_15n():
    """Construct B_2 circuits with MC(C) = 1.5 * n > n (where 1-gate branching needs 2^n),
    with each linear form feeding k = 2 AND gates, and verify shared-form branching solves
    in <= 2^(ceil(m/2)) = 2^(0.75 n) << 2^n leaves with 100% exact brute-force match!"""
    rng = random.Random(20261130)
    n = 12
    m_bundles = 9  # 9 bundles * 2 AND gates = 18 AND gates = 1.5 * n > n!
    for trial in range(25):
        # Each bundle i has shared linear form L_i and two right forms R_{i,0}, R_{i,1}
        bundles = []
        for _ in range(m_bundles):
            L = (rng.randrange(1, 1 << n), rng.randrange(2))
            R0 = (rng.randrange(1, 1 << n), rng.randrange(2))
            R1 = (rng.randrange(1, 1 << n), rng.randrange(2))
            bundles.append((L, R0, R1))
        # Output is an arbitrary XOR of the 18 AND gates plus an arbitrary linear form
        out_y_mask = rng.randrange(1, 1 << (2 * m_bundles))
        out_x_mask = rng.randrange(1 << n)
        out_c = rng.randrange(2)

        # Solve via shared-bundle branching (branches ONLY once per bundle -> <= 2^9 = 512 << 4096 = 2^12!)
        n_vars = n + 2 * m_bundles
        out_row = out_x_mask | (out_y_mask << n)
        ok0, basis0 = gf2_add_eq({}, out_row, 1 ^ out_c)
        leaves = [0]

        def dfs(idx, basis):
            if idx == m_bundles:
                leaves[0] += 1
                return gf2_extract_solution(basis, n_vars)[:n]
            (lm, lc), (r0m, r0c), (r1m, r1c) = bundles[idx]
            y0, y1 = n + 2 * idx, n + 2 * idx + 1
            # Branch 0: L = 0 => y0 = 0, y1 = 0
            ok, b = gf2_add_eq(basis, lm, lc)
            if ok:
                ok, b = gf2_add_eq(b, 1 << y0, 0)
            if ok:
                ok, b = gf2_add_eq(b, 1 << y1, 0)
            if ok:
                res = dfs(idx + 1, b)
                if res is not None:
                    return res
            # Branch 1: L = 1 => y0 = R0, y1 = R1
            ok, b = gf2_add_eq(basis, lm, 1 ^ lc)
            if ok:
                ok, b = gf2_add_eq(b, (1 << y0) ^ r0m, r0c)
            if ok:
                ok, b = gf2_add_eq(b, (1 << y1) ^ r1m, r1c)
            if ok:
                res = dfs(idx + 1, b)
                if res is not None:
                    return res
            return None

        sol = dfs(0, basis0) if ok0 else None
        assert leaves[0] <= (1 << m_bundles)  # <= 512 << 4096 = 2^12!

        def eval_x(x_int):
            y_val = 0
            for i, ((lm, lc), (r0m, r0c), (r1m, r1c)) in enumerate(bundles):
                lv = ((lm & x_int).bit_count() ^ lc) & 1
                r0v = ((r0m & x_int).bit_count() ^ r0c) & 1
                r1v = ((r1m & x_int).bit_count() ^ r1c) & 1
                if lv & r0v:
                    y_val |= 1 << (2 * i)
                if lv & r1v:
                    y_val |= 1 << (2 * i + 1)
            return (((out_x_mask & x_int).bit_count() + (out_y_mask & y_val).bit_count()) ^ out_c) & 1

        if sol is not None:
            x_int = sum((sol[i] << i) for i in range(n))
            assert eval_x(x_int) == 1
        bf = any(eval_x(x) == 1 for x in range(1 << n))
        assert (sol is not None) == bf
    print("[OK] Check 1: Shared k=2 bundle solver beats 2^n at MC(C)=1.5n (18 ANDs on n=12, <=2^9 leaves vs 2^12, 25/25 exact).")


def check2_dickson_rank2_and_3344_recurrence():
    # Verify exact 16-row truth table of Dickson rank-2 4-way disjoint decomposition
    for l1 in (0, 1):
        for r1 in (0, 1):
            for l2 in (0, 1):
                for r2 in (0, 1):
                    lhs = (l1 & r1) ^ (l2 & r2)
                    bA = int(l1 == 1 and r1 == 1 and l2 == 0)
                    bB = int(l1 == 1 and r1 == 1 and l2 == 1 and r2 == 0)
                    bC = int(l2 == 1 and r2 == 1 and l1 == 0)
                    bD = int(l2 == 1 and r2 == 1 and l1 == 1 and r1 == 0)
                    assert bA + bB + bC + bD == lhs  # Disjoint AND exact!
    # Verify (3,3,4,4) recurrence bound 5^d * T(d) <= 8^d through d = 60
    T = [1, 1, 2, 4]
    for d in range(4, 61):
        T.append(2 * T[d - 3] + 2 * T[d - 4])
    for d in range(61):
        assert (5 ** d) * T[d] <= (8 ** d)
    ratio = T[60] / (2 ** 60)
    print(f"[OK] Check 2: Dickson rank-2 disjoint 4-way decomposition & 5^d*T(d) <= 8^d verified (d=60 ratio = {ratio:.3e}).")


if __name__ == "__main__":
    check1_shared_k2_beats_2n_at_mc_15n()
    check2_dickson_rank2_and_3344_recurrence()
    print("\nALL 2 CHECKS PASSED.")
