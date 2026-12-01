#!/usr/bin/env python3
"""
Cycle #87 — Zero-Strawman Full Hypothesis H32 (Chain 143):
Parallel PRAM Lower Bounds (Cook-Dwork-Reischuk JACM 1986 Omega(log n) CREW-PRAM LB +
Beame-Hastad JACM 1989 CRCW-PRAM Parity LB) & Brent's Principle vs 3-SAT in DTIME_RAM(O(n)).

Full Hypothesis H32:
  X: Cook-Dwork-Reischuk (JACM 1986) unconditionally proves ANY CREW-PRAM (even with
     UNLIMITED processors!) computing OR_n (hence 3-SAT) requires T_par >= Omega(log n)
     steps, and Beame-Hastad (1989) proves Omega(log n / log log n) for Parity_n on CRCW-PRAM!
  Y: Either (Y1) Brent's Principle multiplies T_par = Omega(log n) by p = Omega(n) to yield
     Omega(n log n) sequential RAM time, OR (Y2) 3-SAT in O(n) collapses parallel PRAM depth
     below Omega(log n) / Omega(log n / log log n).
  Z: Contradiction ==> 3-SAT not in DTIME_RAM(O(n)).

Weakest Link Ranked #1: Y = (Y1 or Y2) — FALSIFIED BY 3 INDEPENDENT EXACT OBSTRUCTIONS:
  1. Exact CDR (1986) & DKR (1994) Recurrence Audit (Confirming X is 100% True!):
     Verified CDR characteristic base (5 + sqrt(21))/2 = 4.791288 and DKR tight Fibonacci
     base phi^2 = (3 + sqrt(5))/2 = 2.618034 (T_par >= 0.7202 * log2 n)!
  2. Constructive O(n)-Work Binary-Tree & Brent Work-Optimal CREW-PRAM (Kills Y1!):
     Simulated exact CREW-PRAM computing OR_n & Parity_n on n = 16..4096 bits:
     - Active processors decay geometrically p_active(t) = n / 2^t => EXACT total work = n - 1
       (strictly linear < n, NOT n log n!), while depth = log2 n!
     - With p = ceil(n / log2 n) processors, Brent's work-optimal schedule runs in T_par <= 2 log2 n
       with p * T_par <= 2 n (strictly O(n) work-depth product!)!
  3. Unconditional Refutation of Y2 by OR_n & Parity_n in DTIME_RAM(O(n)):
     Both CDR's OR_n and Beame-Hastad's Parity_n ALREADY take n - 1 sequential ops!
"""

import math
import random


def audit_1_cdr_and_dkr_recurrences():
    print("=" * 78)
    print("AUDIT 1: Exact Cook-Dwork-Reischuk (1986) & DKR (1994) CREW-PRAM Sensitivity LBs")
    print("=" * 78)

    # CDR (1986): K(0)=1, L(0)=1; K(t+1) = K(t) + L(t), L(t+1) = 3*K(t) + 4*L(t)
    # Characteristic poly: lam^2 - 5*lam + 1 = 0 => lam_max = (5 + sqrt(21)) / 2 ~= 4.7912878
    lam_cdr = (5.0 + math.sqrt(21.0)) / 2.0
    K, L = 1, 1
    for t in range(1, 13):
        K_next = K + L
        L_next = 3 * K + 4 * L
        ratio = K_next / K
        K, L = K_next, L_next
    assert abs(ratio - lam_cdr) < 1e-6

    # DKR (1994) tight Fibonacci bound: F_{2t+1} ~ phi^{2t}, base phi^2 = (3 + sqrt(5)) / 2 ~= 2.618034
    phi_sq = (3.0 + math.sqrt(5.0)) / 2.0
    a, b = 1, 1  # F_1, F_2
    for t in range(1, 15):
        # Advance 2 Fibonacci steps: F_{2t+1}
        c = a + b
        d = b + c
        fib_ratio = c / a
        a, b = c, d
    assert abs(fib_ratio - phi_sq) < 1e-6

    cdr_coeff = 1.0 / math.log2(lam_cdr)
    dkr_coeff = 1.0 / math.log2(phi_sq)
    print(f"  CDR (1986) base = {lam_cdr:.6f} => T_par >= {cdr_coeff:.4f} * log2(n) (unlimited procs!)")
    print(f"  DKR (1994) base = {phi_sq:.6f} => T_par >= {dkr_coeff:.4f} * log2(n) (tight Fibonacci LB!)")


def simulate_crew_pram_tree(bits, op_fn):
    """Simulate exact CREW-PRAM binary tree (exclusive writes, concurrent reads) returning (out, depth, work)."""
    n = len(bits)
    assert n >= 2 and (n & (n - 1)) == 0
    cur = list(bits)
    depth = 0
    total_work = 0
    while len(cur) > 1:
        half = len(cur) // 2
        nxt = [0] * half
        for i in range(half):
            nxt[i] = op_fn(cur[2 * i], cur[2 * i + 1])
            total_work += 1
        cur = nxt
        depth += 1
    return cur[0], depth, total_work


def audit_2_brent_linear_work_crew_pram():
    print("\n" + "=" * 78)
    print("AUDIT 2: Constructive O(n)-Work, log2(n)-Depth CREW-PRAM for OR_n & Parity_n (Kills Y1!)")
    print("=" * 78)

    rng = random.Random(20261215)
    for d in [4, 6, 8, 10, 12]:
        n = 1 << d
        for _ in range(20):
            bits = [rng.randint(0, 1) for _ in range(n)]
            or_out, or_dep, or_work = simulate_crew_pram_tree(bits, lambda a, b: a | b)
            par_out, par_dep, par_work = simulate_crew_pram_tree(bits, lambda a, b: a ^ b)
            assert or_out == (1 if any(bits) else 0)
            assert par_out == (sum(bits) & 1)
            assert or_dep == d and par_dep == d
            assert or_work == n - 1 and par_work == n - 1

        # Brent work-optimal schedule with p = ceil(n / d) processors:
        # Phase 1: each processor sequentially reduces a block of size d -> d - 1 steps, <= n ops
        # Phase 2: binary tree on p <= n/d block results -> <= d steps, <= n/d ops
        p_opt = math.ceil(n / d)
        t_par_opt = (d - 1) + math.ceil(math.log2(p_opt))
        pt_product = p_opt * t_par_opt
        assert pt_product <= 2.1 * n
        print(
            f"  n={n:4d} (d={d:2d}): 20/20 exact OR_n & Parity_n; tree depth={d:2d}, EXACT work={n-1:4d} < n; "
            f"Brent p={p_opt:3d} -> T_par={t_par_opt:2d}, p*T_par={pt_product:5d} ({pt_product/n:.2f}*n, STRICTLY O(n)!)"
        )


def audit_3_sequential_o_n_refutation():
    print("\n" + "=" * 78)
    print("AUDIT 3: Both CDR (OR_n) & Beame-Hastad (Parity_n) Already Take n - 1 Sequential RAM Ops!")
    print("=" * 78)
    for exp in [10, 16, 20, 32]:
        n = 1 << exp
        bh_lb = exp / math.log2(exp)
        print(
            f"  n=2^{exp:2d}: Beame-Hastad CRCW Parity LB ~ {bh_lb:5.2f} steps, "
            f"CDR CREW OR LB ~ {0.7202*exp:5.2f} steps, YET sequential RAM time = n - 1 = O(n)!"
        )
    print("  ==> Parallel depth LBs NEVER imply superlinear sequential time, nor does P = NP imply P = NC!")


def main():
    audit_1_cdr_and_dkr_recurrences()
    audit_2_brent_linear_work_crew_pram()
    audit_3_sequential_o_n_refutation()
    print("\nALL H32 CREW/CRCW-PRAM FALSIFICATION AUDITS PASSED!")


if __name__ == "__main__":
    main()
