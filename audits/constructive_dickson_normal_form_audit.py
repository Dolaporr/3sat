#!/usr/bin/env python3
"""
Audit for Batch 42: Constructive F_2 Symplectic / Dickson Normal Form Algorithm
& Dense Quadratic Circuit-SAT Solver (lean/ConstructiveDicksonNormalFormSat.lean).

Checks:
  1. Constructive Dickson reduction matches dense quadratic forms pointwise on ALL 2^n
     assignments across 60 random dense F_2 quadratic polynomials (n = 4..10), with 2*r <= n.
  2. Exact rank-r Dickson model-counting theorem verified exhaustively for r = 1..5:
     #(D_r = 1) = 2^{r-1} (2^r - 1), #(D_r = 0) = 2^{r-1} (2^r + 1).
  3. Working Dickson-Normal-Form + GF(2) Gaussian Elimination SAT solver for systems of
     dense quadratic F_2 equations (up to C(n,2) monomials per equation!) audited 30/30
     exact against brute force at n = 12 with huge leaf-count speedup over 2^n.
"""

import random


def eval_quad_dict(n, pairs, lin, const, x):
    acc = const
    for i in range(n):
        if lin[i] and x[i]:
            acc ^= 1
    for i in range(n):
        if x[i]:
            for j in range(i + 1, n):
                if pairs[i][j] and x[j]:
                    acc ^= 1
    return acc


def dickson_reduce(n, pairs_in, lin_in, const_in):
    """Exact mirror of Lean's `dicksonExact` symplectic peeling algorithm."""
    active = list(range(n))
    pairs = [row[:] for row in pairs_in]
    lin = lin_in[:]
    const = const_in
    dickson_pairs = []  # list of ((vars_L, const_L), (vars_R, const_R))
    lin_terms = []

    while active:
        p = active[0]
        rest = active[1:]
        q_idx = None
        for idx, u in enumerate(rest):
            if pairs[p][u]:
                q_idx = idx
                break
        if q_idx is None:
            if lin[p]:
                lin_terms.append(p)
            active = rest
        else:
            q = rest[q_idx]
            rem = rest[:q_idx] + rest[q_idx + 1 :]
            cA = lin[p]
            cB = lin[q]
            a_vec = {u: pairs[p][u] for u in rem}
            b_vec = {u: pairs[q][u] for u in rem}

            L_vars = [p] + [u for u in rem if b_vec[u]]
            R_vars = [q] + [u for u in rem if a_vec[u]]
            dickson_pairs.append(((L_vars, cB), (R_vars, cA)))

            # Update residue on rem
            for i_idx, u in enumerate(rem):
                lin[u] ^= (a_vec[u] & b_vec[u]) ^ (cA & b_vec[u]) ^ (cB & a_vec[u])
                for v in rem[i_idx + 1 :]:
                    delta = (a_vec[u] & b_vec[v]) ^ (b_vec[u] & a_vec[v])
                    pairs[u][v] ^= delta
                    pairs[v][u] ^= delta
            const ^= cA & cB
            active = rem

    return dickson_pairs, (lin_terms, const)


def eval_affine(form, x):
    vs, c = form
    acc = c
    for v in vs:
        acc ^= x[v]
    return acc


def eval_dickson(dickson_pairs, lin_part, x):
    acc = eval_affine(lin_part, x)
    for L, R in dickson_pairs:
        acc ^= eval_affine(L, x) & eval_affine(R, x)
    return acc


def check1_constructive_dickson_exact():
    rng = random.Random(2026113042)
    tested = 0
    for n in range(4, 11):
        trials = 10 if n <= 8 else 5
        for _ in range(trials):
            pairs = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    b = rng.randint(0, 1)
                    pairs[i][j] = b
                    pairs[j][i] = b
            lin = [rng.randint(0, 1) for _ in range(n)]
            const = rng.randint(0, 1)
            dpairs, lpart = dickson_reduce(n, pairs, lin, const)
            assert 2 * len(dpairs) <= n, f"Rank bound violated: 2*{len(dpairs)} > {n}"
            for mask in range(1 << n):
                x = [(mask >> i) & 1 for i in range(n)]
                q_val = eval_quad_dict(n, pairs, lin, const, x)
                d_val = eval_dickson(dpairs, lpart, x)
                assert q_val == d_val, f"Pointwise mismatch at n={n}, mask={mask}"
            tested += 1
    print(f"[OK] Check 1: {tested} random dense F_2 quadratic forms (n=4..10) matched Dickson normal form on 100% of 2^n points with 2*r <= n.")


def check2_dickson_exact_counts():
    for r in range(1, 6):
        t_cnt = 0
        f_cnt = 0
        for mask in range(1 << (2 * r)):
            val = 0
            for t in range(r):
                u = (mask >> (2 * t)) & 1
                v = (mask >> (2 * t + 1)) & 1
                val ^= u & v
            if val:
                t_cnt += 1
            else:
                f_cnt += 1
        exp_t = (1 << (r - 1)) * ((1 << r) - 1)
        exp_f = (1 << (r - 1)) * ((1 << r) + 1)
        assert t_cnt == exp_t and f_cnt == exp_f
        assert t_cnt + f_cnt == (1 << (2 * r))
        assert 2 * t_cnt < (1 << (2 * r))
    print("[OK] Check 2: Exact rank-r Dickson solution counts verified exhaustively for r=1..5: #(D_r=1)=2^(r-1)(2^r-1), #(D_r=0)=2^(r-1)(2^r+1).")


# --- GF(2) Affine Basis & Dense Quadratic System Solver via Dickson Reduction ---

def reduce_vec(mask, rhs, basis):
    for piv in sorted(basis.keys(), reverse=True):
        if (mask >> piv) & 1:
            bmask, brhs = basis[piv]
            mask ^= bmask
            rhs ^= brhs
    return mask, rhs


def add_affine_eq(mask, rhs, basis):
    """Returns new basis dict or None if inconsistent."""
    mask, rhs = reduce_vec(mask, rhs, basis)
    if mask == 0:
        return None if rhs else basis
    piv = mask.bit_length() - 1
    nb = dict(basis)
    nb[piv] = (mask, rhs)
    return nb


def form_to_mask(vs, c):
    m = 0
    for v in vs:
        m ^= 1 << v
    return m, c


def solve_dense_quad_system(n, eqs):
    """
    Each equation in `eqs` is (pairs, lin, const) representing Q(x) = 0 (mod 2).
    Uses Dickson reduction on each equation + GF(2) Gaussian elimination + symplectic branching!
    Returns (solution_or_None, leaf_count).
    """
    leaves = 0

    def substitute_and_dickson(pairs, lin, const, basis):
        # Express each variable as affine combination of free vars using basis (back-substituted)
        # First fully back-substitute basis so each pivot depends only on free vars
        full = {}
        for piv in sorted(basis.keys()):
            m, r = basis[piv]
            m_no_piv = m ^ (1 << piv)
            # substitute any smaller pivots already in full
            out_m = 0
            out_r = r
            for b in range(n):
                if (m_no_piv >> b) & 1:
                    if b in full:
                        fm, fr = full[b]
                        out_m ^= fm
                        out_r ^= fr
                    else:
                        out_m ^= 1 << b
            full[piv] = (out_m, out_r)

        def var_expr(v):
            if v in full:
                return full[v]
            return (1 << v, 0)

        new_pairs = [[0] * n for _ in range(n)]
        new_lin = [0] * n
        new_const = const

        # Linear terms
        for i in range(n):
            if lin[i]:
                m, r = var_expr(i)
                new_const ^= r
                for b in range(n):
                    if (m >> b) & 1:
                        new_lin[b] ^= 1

        # Quadratic terms
        for i in range(n):
            for j in range(i + 1, n):
                if pairs[i][j]:
                    mi, ri = var_expr(i)
                    mj, rj = var_expr(j)
                    new_const ^= ri & rj
                    if ri:
                        for b in range(n):
                            if (mj >> b) & 1:
                                new_lin[b] ^= 1
                    if rj:
                        for b in range(n):
                            if (mi >> b) & 1:
                                new_lin[b] ^= 1
                    for a in range(n):
                        if (mi >> a) & 1:
                            for b in range(n):
                                if (mj >> b) & 1:
                                    if a == b:
                                        new_lin[a] ^= 1
                                    else:
                                        u, v = (a, b) if a < b else (b, a)
                                        new_pairs[u][v] ^= 1
                                        new_pairs[v][u] ^= 1

        return dickson_reduce(n, new_pairs, new_lin, new_const)

    def dfs(basis):
        nonlocal leaves
        # Reduce all equations under current affine subspace
        while True:
            best_eq = None
            best_rank = 10**9
            progressed = False
            for pairs, lin, const in eqs:
                dpairs, (lvars, lconst) = substitute_and_dickson(pairs, lin, const, basis)
                r = len(dpairs)
                if r == 0:
                    m, c = form_to_mask(lvars, lconst)
                    # Need m*x ^ c = 0  <=>  m*x = c
                    nb = add_affine_eq(m, c, basis)
                    if nb is None:
                        leaves += 1
                        return None
                    if len(nb) > len(basis):
                        basis = nb
                        progressed = True
                        break
                elif r == 1 and not lvars and lconst == 1:
                    # (L && R) ^ 1 = 0  <=>  L = 1 and R = 1 (0 branching, drop 2!)
                    (L, R) = dpairs[0]
                    mL, cL = form_to_mask(*L)
                    mR, cR = form_to_mask(*R)
                    nb = add_affine_eq(mL, cL ^ 1, basis)
                    if nb is None:
                        leaves += 1
                        return None
                    nb = add_affine_eq(mR, cR ^ 1, nb)
                    if nb is None:
                        leaves += 1
                        return None
                    basis = nb
                    progressed = True
                    break
                else:
                    if r < best_rank:
                        best_rank = r
                        best_eq = dpairs
            if not progressed:
                break

        if best_eq is None:
            # All equations satisfied! Construct witness by setting all free vars = 0
            leaves += 1
            x = [0] * n
            for piv in sorted(basis.keys()):
                m, r = basis[piv]
                val = r
                for b in range(piv):
                    if (m >> b) & 1:
                        val ^= x[b]
                x[piv] = val
            return x

        # Branch on first Dickson pair (L, R): L = 0 vs L = 1 (eliminates L && R cleanly!)
        (L, _R) = best_eq[0]
        mL, cL = form_to_mask(*L)
        for val_L in (0, 1):
            nb = add_affine_eq(mL, cL ^ val_L, basis)
            if nb is not None:
                res = dfs(nb)
                if res is not None:
                    return res
        return None

    sol = dfs({})
    return sol, leaves


def check3_dense_quadratic_sat_solver():
    rng = random.Random(202611304299)
    n = 12
    m = 10
    total_leaves = 0
    sat_count = 0
    for trial in range(30):
        eqs = []
        # Plant a solution on half the instances (m=10); make the other half overconstrained (m=16) for UNSAT!
        planted = [rng.randint(0, 1) for _ in range(n)] if trial % 2 == 0 else None
        cur_m = m if planted is not None else 16
        for _ in range(cur_m):
            pairs = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    b = 1 if rng.random() < 0.35 else 0
                    pairs[i][j] = b
                    pairs[j][i] = b
            lin = [rng.randint(0, 1) for _ in range(n)]
            const = rng.randint(0, 1)
            if planted is not None:
                val = eval_quad_dict(n, pairs, lin, const, planted)
                const ^= val
            eqs.append((pairs, lin, const))

        # Brute-force reference
        bf_sat = False
        for mask in range(1 << n):
            x = [(mask >> i) & 1 for i in range(n)]
            if all(eval_quad_dict(n, p, l, c, x) == 0 for p, l, c in eqs):
                bf_sat = True
                break

        sol, leaves = solve_dense_quad_system(n, eqs)
        total_leaves += leaves
        if bf_sat:
            sat_count += 1
            assert sol is not None, f"Solver missed SAT on trial {trial}"
            assert all(eval_quad_dict(n, p, l, c, sol) == 0 for p, l, c in eqs)
        else:
            assert sol is None, f"Solver returned invalid witness on UNSAT trial {trial}"

    avg_leaves = total_leaves / 30.0
    print(
        f"[OK] Check 3: Dickson-Normal-Form + GF(2) solver 30/30 exact against brute force on dense "
        f"n={n}, m={m} quadratic systems ({sat_count} SAT / {30 - sat_count} UNSAT; avg {avg_leaves:.1f} leaves vs 2^{n}={1<<n})."
    )


if __name__ == "__main__":
    check1_constructive_dickson_exact()
    check2_dickson_exact_counts()
    check3_dense_quadratic_sat_solver()
    print("\nALL 3 CHECKS PASSED.")
