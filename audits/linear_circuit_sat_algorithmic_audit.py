#!/usr/bin/env python3
"""
Executable audit for Moonshot #2: Williams' algorithmic-to-lower-bound method for
linear-size general Boolean circuits, variable-degree pigeonhole, Fibonacci branching
speedup, and the c = 3 B_2 XOR zero-cascade gate-elimination barrier
(matching lean/LinearCircuitSatAlgorithmicMethod.lean).
"""

import random


def var_degrees(n, gates):
    deg = [0] * n
    for u, v in gates:
        if u < n:
            deg[u] += 1
        if v < n:
            deg[v] += 1
    return deg


def check1_variable_degree_pigeonhole_and_tight_3n():
    rng = random.Random(20261130)
    for n in (12, 24, 50):
        # g = 2n - 1 => min_deg <= 3
        for _ in range(100):
            gates = [(rng.randrange(n + i), rng.randrange(n + i)) for i in range(2 * n - 1)]
            degs = var_degrees(n, gates)
            assert sum(degs) <= 2 * len(gates)
            assert min(degs) <= 3
        # g = 3n - 1 => min_deg <= 5
        for _ in range(100):
            gates = [(rng.randrange(n + i), rng.randrange(n + i)) for i in range(3 * n - 1)]
            degs = var_degrees(n, gates)
            assert sum(degs) <= 2 * len(gates)
            assert min(degs) <= 5
        # Tight g = 3n construction where EVERY input variable has exact degree 6!
        # 3n gates each take 2 input variables: pair (i, (i + shift) % n) for shift in (1, 2, 3)
        tight_gates = []
        for shift in (1, 2, 3):
            for i in range(n):
                tight_gates.append((i, (i + shift) % n))
        assert len(tight_gates) == 3 * n
        degs = var_degrees(n, tight_gates)
        assert all(d == 6 for d in degs), f"Expected all degree 6, got {set(degs)}"
    print("[OK] Check 1: Variable-degree pigeonhole verified across 600 random circuits + tight 6-regular g=3n barrier witness.")


def check2_fibonacci_branching_speedup():
    fibs = [1, 1]
    for _ in range(160):
        fibs.append(fibs[-1] + fibs[-2])
    for k in range(1, 31):
        assert fibs[5 * k] <= 12 ** k
        assert 10 * fibs[5 * k + 1] <= 17 * (12 ** k)
        assert 12 ** k < 32 ** k
    ratio = fibs[150] / (2 ** 150)
    print(
        f"[OK] Check 2: Exact (1,2)-branching Fibonacci bound fib(5k) <= 12^k < 32^k verified through k=30 "
        f"(n=150 savings ratio = {ratio:.3e})."
    )


def check3_xor_zero_cascade_vs_and_cascade():
    # Build a 2-layer size-3n circuit on n=16 variables:
    # Layer 1 (2n gates): op(x_i, x_{(i+s)%n}) for s in (1, 2)
    # Layer 2 (n gates):  op(L1[i], L1[n + i])
    # Measure how many downstream Layer-2 gates collapse to a constant when setting ONE input variable x_0 = 0
    n = 16
    layer1 = [(i, (i + 1) % n) for i in range(n)] + [(i, (i + 2) % n) for i in range(n)]
    layer2 = [(n + i, n + n + i) for i in range(n)]

    def count_constant_after_fix(gate_op, val0):
        # Track wire status: None = non-constant, False/True = forced constant
        status = [None] * (n + 3 * n)
        status[0] = val0
        forced_l1 = 0
        forced_l2 = 0
        for idx, (u, v) in enumerate(layer1):
            su, sv = status[u], status[v]
            if gate_op == "xor":
                # XOR is constant iff BOTH inputs are constant!
                out = (su ^ sv) if (su is not None and sv is not None) else None
            else:
                # AND is constant False if EITHER input is False!
                if su is False or sv is False:
                    out = False
                elif su is True and sv is True:
                    out = True
                else:
                    out = None
            status[n + idx] = out
            if out is not None:
                forced_l1 += 1
        for idx, (u, v) in enumerate(layer2):
            su, sv = status[u], status[v]
            if gate_op == "xor":
                out = (su ^ sv) if (su is not None and sv is not None) else None
            else:
                if su is False or sv is False:
                    out = False
                elif su is True and sv is True:
                    out = True
                else:
                    out = None
            status[3 * n + idx] = out
            if out is not None:
                forced_l2 += 1
        return forced_l1, forced_l2

    xor_f0 = count_constant_after_fix("xor", False)
    xor_f1 = count_constant_after_fix("xor", True)
    and_f0 = count_constant_after_fix("and", False)
    assert xor_f0 == (0, 0) and xor_f1 == (0, 0)
    assert and_f0[0] == 4 and and_f0[1] == 3
    print(
        f"[OK] Check 3: B_2 XOR zero-cascade barrier verified (XOR fixing x0=0/1 forces {xor_f0}/{xor_f1} constant gates; "
        f"AND fixing x0=0 cascades to {and_f0[0]} L1 + {and_f0[1]} L2 constant gates)."
    )


if __name__ == "__main__":
    check1_variable_degree_pigeonhole_and_tight_3n()
    check2_fibonacci_branching_speedup()
    check3_xor_zero_cascade_vs_and_cascade()
    print("\nALL 3 CHECKS PASSED.")
