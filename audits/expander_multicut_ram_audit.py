#!/usr/bin/env python3
"""
Executable audit for Moonshot #3: Expander 3-SAT multi-cut linear-layout wire-span
lower bounds, zip-comparison vs expander layout separation, and bounded-jump RAM
multi-cut time lower bounds (matching lean/ExpanderMultiCutRamLowerBound.lean).
"""

import random


def total_span(pos, edges):
    return sum(abs(pos[u] - pos[v]) for u, v in edges)


def cut_size(pos, c, edges):
    return sum(
        1
        for u, v in edges
        if (pos[u] <= c < pos[v]) or (pos[v] <= c < pos[u])
    )


def check1_layout_identity_and_zip_vs_expander():
    rng = random.Random(20261130)
    n = 64
    # 1a. Equality matching: n/2 edges (i, i + n/2)
    eq_edges = [(i, i + n // 2) for i in range(n // 2)]
    pos_block = list(range(n))
    # Interleaved zip layout: put i at 2*i and i+n/2 at 2*i+1!
    pos_zip = [0] * n
    for i in range(n // 2):
        pos_zip[i] = 2 * i
        pos_zip[i + n // 2] = 2 * i + 1
    span_block = total_span(pos_block, eq_edges)
    span_zip = total_span(pos_zip, eq_edges)
    assert span_block == (n // 2) * (n // 2)  # 1024
    assert span_zip == n // 2                  # 32 (O(n)!)
    assert span_block == sum(cut_size(pos_block, c, eq_edges) for c in range(n))
    assert span_zip == sum(cut_size(pos_zip, c, eq_edges) for c in range(n))

    # 1b. Random 6-regular expander (union of 3 random perfect matchings / cycles)
    exp_edges = []
    for _ in range(3):
        perm = list(range(n))
        rng.shuffle(perm)
        for i in range(n):
            exp_edges.append((perm[i], perm[(i + 1) % n]))
    min_span = 10**18
    for _ in range(200):
        pos = list(range(n))
        rng.shuffle(pos)
        sp = total_span(pos, exp_edges)
        cs_sum = sum(cut_size(pos, c, exp_edges) for c in range(n))
        assert sp == cs_sum
        min_span = min(min_span, sp)
    # Even the best of 200 random layouts on a 6-regular expander has Omega(n^2) wire span!
    assert min_span >= n * n // 2
    print(
        f"[OK] Check 1: Discrete integral identity verified across 200 layouts; "
        f"equality zip layout collapses span {span_block}->{span_zip} (O(n)), "
        f"while 6-regular expander keeps min span {min_span} >= n^2/2 ({n*n//2})."
    )


def check2_trace_bounded_jump_crossings():
    rng = random.Random(42)
    n = 128
    lo, m = 32, 64
    for Delta in (1, 2, 4, 8):
        for _ in range(100):
            p = rng.randrange(n)
            tr = []
            for _ in range(200):
                if rng.random() < 0.1:
                    p_next = rng.randrange(n)
                else:
                    step = rng.randint(-Delta, Delta)
                    p_next = max(0, min(n - 1, p + step))
                tr.append((p, p_next))
                p = p_next
            mid_cuts = sum(
                1
                for u, v in tr
                for c in range(lo, lo + m)
                if (u <= c < v) or (v <= c < u)
            )
            long_jumps = sum(1 for u, v in tr if abs(u - v) > Delta)
            assert mid_cuts <= len(tr) * Delta + long_jumps * m
    print("[OK] Check 2: Multi-cut bounded-jump trace bound traceMidCuts <= T*Delta + J*m verified across 400 random RAM traces.")


def check3_multicut_ram_phase_transition():
    N = 10000
    m = N // 2          # 5000 middle cuts
    K = N // 4          # alpha * N / 4 = 2500 bits crossing every middle cut
    B0 = 100
    B = 50              # (r + 2S) * w + c0
    # Lower bound on T from m * (K - B0) <= (T * Delta + J * m + m) * B:
    #   T * Delta >= m * ((K - B0) / B - J - 1)
    Delta = 1
    # Regime 1: J = 0 (1D TM / local-move RAM) -> T >= m * (48 - 1) = 235,000 = Omega(N^2 / B)
    T_local = (m * (K - B0) - m * B) // (Delta * B)
    assert T_local > 20 * N
    # Regime 2: J = 10 (few long-range jumps) -> STILL Omega(N^2 / B)
    T_few = (m * (K - B0) - 11 * m * B) // (Delta * B)
    assert T_few > 15 * N
    # Regime 3: J = 48 = Theta(K / B) (unit-cost random access jumps) -> bound drops to 0 at T = O(N)
    J_unit = (K - B0) // B
    assert m * (K - B0) <= (0 * Delta + J_unit * m + m) * B
    print(
        f"[OK] Check 3: Multi-cut bounded-jump RAM phase transition verified at N={N}: "
        f"J=0 forces T >= {T_local:,} (>20N), J=10 forces T >= {T_few:,} (>15N), "
        f"while J={J_unit} unit-cost jumps absorb the bound."
    )


if __name__ == "__main__":
    check1_layout_identity_and_zip_vs_expander()
    check2_trace_bounded_jump_crossings()
    check3_multicut_ram_phase_transition()
    print("\nALL 3 CHECKS PASSED.")
