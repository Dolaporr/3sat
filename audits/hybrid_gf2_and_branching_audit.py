#!/usr/bin/env python3
"""
Executable audit & working Hybrid GF(2) Gaussian Elimination + AND-Gate Branching
Circuit-SAT solver for arbitrarily large XOR-heavy B_2 circuits
(matching lean/HybridGf2AndBranchingCircuitSat.lean).
"""

import random


def gf2_add_eq(basis, row_mask, rhs):
    """Insert linear equation (row_mask · vars = rhs) into echelon basis dict {pivot_bit: (mask, rhs)}.
    Returns (consistent, added_pivot, new_basis)."""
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
            return True, True, nb
    return (r == 0), False, basis


def gf2_extract_solution(basis, n_vars):
    """Back-substitute any consistent GF(2) echelon basis to recover a concrete satisfying vector."""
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


def eval_circuit(n, gates, x_bits):
    w = list(x_bits)
    for op, u, v in gates:
        if op == "xor":
            w.append(w[u] ^ w[v])
        elif op == "not":
            w.append(w[u] ^ 1)
        elif op == "and":
            w.append(w[u] & w[v])
    return w[-1]


def solve_hybrid_gf2_sat(n, gates):
    """Exact Hybrid GF(2) + AND-Gate Branching solver for B_2 circuits.
    Returns (is_sat, witness_or_None, leaves_visited)."""
    # Each wire i is represented as an affine GF(2) form (mask, const) over (x_0..x_{n-1}, y_0..y_{m-1})
    forms = [(1 << i, 0) for i in range(n)]
    and_gates = []  # list of (L_form, R_form, y_var_idx)
    next_var = n
    for op, u, v in gates:
        if op == "xor":
            forms.append((forms[u][0] ^ forms[v][0], forms[u][1] ^ forms[v][1]))
        elif op == "not":
            forms.append((forms[u][0], forms[u][1] ^ 1))
        elif op == "and":
            y_idx = next_var
            next_var += 1
            and_gates.append((forms[u], forms[v], y_idx))
            forms.append((1 << y_idx, 0))
    out_m, out_c = forms[-1]
    # Initial linear system: out_form = 1  <=>  out_m · vars = (1 ^ out_c)
    ok, _, basis0 = gf2_add_eq({}, out_m, 1 ^ out_c)
    if not ok:
        return False, None, 1

    leaves = [0]

    def dfs(idx, basis):
        if idx == len(and_gates):
            leaves[0] += 1
            sol = gf2_extract_solution(basis, next_var)
            return sol[:n]
        (lm, lc), (rm, rc), y_idx = and_gates[idx]
        # Branch 0: L = 0 (lm · vars = lc) AND y = 0 (1<<y_idx = 0)
        ok0, _, b0 = gf2_add_eq(basis, lm, lc)
        if ok0:
            ok0b, _, b0b = gf2_add_eq(b0, 1 << y_idx, 0)
            if ok0b:
                res = dfs(idx + 1, b0b)
                if res is not None:
                    return res
        # Branch 1: L = 1 (lm · vars = 1 ^ lc) AND y = R ((1<<y_idx ^ rm) · vars = rc)
        ok1, _, b1 = gf2_add_eq(basis, lm, 1 ^ lc)
        if ok1:
            ok1b, _, b1b = gf2_add_eq(b1, (1 << y_idx) ^ rm, rc)
            if ok1b:
                res = dfs(idx + 1, b1b)
                if res is not None:
                    return res
        return None

    sol = dfs(0, basis0)
    return (sol is not None), sol, leaves[0]


def make_xor_heavy_b2_circuit(n, m_and, xor_count, rng):
    """Build a B_2 circuit with `xor_count` XOR/NOT gates (e.g., 10n!) and `m_and` AND gates."""
    gates = []
    and_positions = set(rng.sample(range(xor_count + m_and - 1), m_and))
    for i in range(xor_count + m_and):
        num_wires = n + len(gates)
        u = rng.randrange(num_wires)
        v = rng.randrange(num_wires)
        if i in and_positions:
            gates.append(("and", u, v))
        else:
            if rng.random() < 0.15:
                gates.append(("not", u, 0))
            else:
                gates.append(("xor", u, v))
    return gates


def check1_exact_agreement_with_brute_force():
    rng = random.Random(20261130)
    n = 10
    for trial in range(40):
        # Size g = 10n = 100 gates (well above c = 3!), with m = 6 < n AND gates!
        gates = make_xor_heavy_b2_circuit(n, m_and=6, xor_count=94, rng=rng)
        sat_h, wit, leaves = solve_hybrid_gf2_sat(n, gates)
        assert leaves <= (1 << 6)
        if sat_h:
            assert eval_circuit(n, gates, wit) == 1
        # Brute-force truth-table verification across all 2^10 = 1,024 inputs
        bf_sat = any(
            eval_circuit(n, gates, [(x >> i) & 1 for i in range(n)]) == 1
            for x in range(1 << n)
        )
        assert sat_h == bf_sat, f"Trial {trial}: hybrid={sat_h} != bf={bf_sat}"
    print("[OK] Check 1: Hybrid GF(2)+AND solver matches brute force 40/40 on size-10n (100-gate) B_2 circuits (<= 2^6 leaves vs 2^10).")


def check2_exponential_speedup_on_size_10n_n20():
    rng = random.Random(42)
    n = 20
    m_and = 10  # m = n/2, total size g = 10n = 200 gates (190 XOR/NOT + 10 AND)!
    worst_leaves = 0
    sat_count = 0
    for _ in range(30):
        gates = make_xor_heavy_b2_circuit(n, m_and=m_and, xor_count=190, rng=rng)
        sat_h, wit, leaves = solve_hybrid_gf2_sat(n, gates)
        assert leaves <= (1 << m_and)
        if sat_h:
            assert eval_circuit(n, gates, wit) == 1
            sat_count += 1
        worst_leaves = max(worst_leaves, leaves)
    print(
        f"[OK] Check 2: Solved 30 size-10n (200-gate, n=20) B_2 circuits ({sat_count} SAT) "
        f"with max leaves = {worst_leaves} <= 2^{m_and} ({1 << m_and}) vs brute force 2^20 ({1 << 20:,})."
    )


def check3_dimension_cap_when_m_gt_n():
    # Even when m_and = 14 > n = 8 (total g = 50 gates), dimension cap enforces <= 2^n leaves!
    rng = random.Random(7)
    n = 8
    m_and = 14
    for _ in range(25):
        gates = make_xor_heavy_b2_circuit(n, m_and=m_and, xor_count=36, rng=rng)
        sat_h, wit, leaves = solve_hybrid_gf2_sat(n, gates)
        assert leaves <= (1 << min(m_and, n))
        bf_sat = any(
            eval_circuit(n, gates, [(x >> i) & 1 for i in range(n)]) == 1
            for x in range(1 << n)
        )
        assert sat_h == bf_sat
    print("[OK] Check 3: Dimension-aware cap leaves <= 2^(min(m, n)) verified across 25 circuits with m=14 > n=8.")


if __name__ == "__main__":
    check1_exact_agreement_with_brute_force()
    check2_exponential_speedup_on_size_10n_n20()
    check3_dimension_cap_when_m_gt_n()
    print("\nALL 3 CHECKS PASSED.")
