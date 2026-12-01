#!/usr/bin/env python3
"""
CYCLE #67 — FULL-HYPOTHESIS -> FALSIFY-WEAKEST-LINK #12 (`H12` / Chain 118 — ZERO-STRAWMAN!):
  Hypothesis H12: "Unrestricted-workspace 3-SAT !in DTIME_RAM(O(n)) (even at tw = Theta(n))
    because of:
      X: Allender-Koucky (JACM 2010) r-round self-reducibility amplification applied to
         O(n log^4 n) B_2 circuits either (a) shrinks size below o(n) / 3.1 n, OR
         (b) compresses depth into O(1)-depth TC^0 of size n^{1 + eps}.
      Y: Unconditional B_2 (>= 3.1 n, Li-Yang) & TC^0 (IPS97: Omega(n^{1 + c^{-d}})) lower bounds.
      Z: X + Y contradict 3-SAT in DTIME_RAM(O(n))!"

  Weakest Link Ranking:
    #1: Link X (Exact r-round Allender-Koucky size & depth laws on B_2 circuits!).
    #2: Link Z (valid logical deduction).
    #3: Link Y (100% UNCONDITIONALLY TRUE!).

  Ruthless Quantitative Falsification of Link X:
    1. Exact Depth Invariance / e*ln(n) Floor (Blocks O(1)-Depth TC^0 Completely!):
       - If base circuit has depth D(b) = log2(b) (NC^1): r * D(n^{1/r}) = r * (log2(n)/r) = log2(n)
         (100% INVARIANT in r -> NEVER O(1) depth!).
       - If base circuit has depth D(b) = b (RAM circuit!): min_r (r * n^{1/r}) = e * ln(n) = Theta(log n)
         (NEVER O(1) depth -> NEVER enters TC^0!).
    2. Size Floor & Non-Associativity of 3-SAT:
       - Even for associative S_5 Word Problem (where S(b) = c*b*log^4(b) shrinks to (n-1)*S(2) = O(n)
         at r = log2(n)), S_r(n) >= c * n ALWAYS (NEVER o(n)), AND S_5 Word Problem ALREADY has an
         unconditional O(n) B_2 circuit (zero contradiction!).
       - Meanwhile 3-SAT is NON-associative: partitioning a 3-CNF into n/b blocks of b clauses
         leaves Theta(b) shared variables across blocks (verified on random 3-CNFs: boundary width
         = Theta(b), destroying O(1)-output block reduction!).
"""

import math
import random


def audit_h12_allender_koucky():
    print("[1] Exact r-Round Allender-Koucky (2010) Depth Laws on B_2 Circuits (Blocks TC^0 Completely!):")
    for exp_n in [16, 32, 64, 128]:
        log2_n = float(exp_n)
        ln_n = exp_n * math.log(2.0)
        # Case A: NC^1 base depth D(b) = log2(b) = log2(n) / r => D_r = r * (log2(n)/r) = log2(n) EXACT!
        for r in [2, 4, 8, 16]:
            d_nc1 = r * (log2_n / r)
            assert abs(d_nc1 - log2_n) < 1e-12
        # Case B: RAM base depth D(b) = b = n^{1/r} => min_{r >= 1} r * n^{1/r} >= e * ln(n)!
        best_r = None
        best_d = float("inf")
        for r in range(1, 200):
            d_ram = r * (2.0 ** (exp_n / r))
            if d_ram < best_d:
                best_d = d_ram
                best_r = r
        assert best_d >= math.e * ln_n - 1e-6
        print(
            f"    n=2^{exp_n:3d}: NC^1 depth D_r={log2_n:5.1f} (100% INVARIANT!) | "
            f"RAM depth min_r(r*n^{{1/r}})={best_d:6.2f} at r*={best_r:2d} (= {best_d/ln_n:.4f} * ln n >= e*ln n -> NEVER O(1)!)"
        )

    print("\n[2] Exact Size Floor of r-Round Allender-Koucky on Associative S_5 (S(b) = 4*b*(log2 b)^4):")
    # Even for an associative problem where block output = O(1) bits:
    # S_r(n) = sum_{j=1}^r (n / b^j) * S(b) with b = n^{1/r} >= 2 => S_r(n) >= (n - 1) * S(2) / 2 = Omega(n)!
    exp_n = 64
    for r in [1, 2, 4, 8, 16, 32, 64]:
        log2_b = exp_n / r  # b = 2^{64/r} >= 2
        b = 2.0 ** log2_b
        # sum_{j=1}^r b^{-j} * b = sum_{j=0}^{r-1} b^{-j} = (1 - b^{-r}) / (1 - b^{-1})
        geom = (1.0 - (2.0 ** (-exp_n))) / (1.0 - 1.0 / b)
        s_over_n = 4.0 * (log2_b ** 4) * geom
        assert s_over_n >= 4.0  # strictly >= 4*n ALWAYS (NEVER o(n)!)
        print(f"    r={r:2d} (b=2^{log2_b:4.1f}): S_r(n) / n = {s_over_n:12.2f} (ALWAYS >= 4.0 -> NEVER o(n)!)")

    print("\n[3] Non-Associativity of 3-SAT (Boundary Variable Width Across b-Clause Blocks = Theta(b)!):")
    rng = random.Random(20261206)
    n_vars = 512
    m_clauses = 4 * n_vars  # random 3-CNF at m = 4n
    clauses = [tuple(rng.sample(range(n_vars), 3)) for _ in range(m_clauses)]
    for b in [16, 32, 64, 128]:
        # Take first block of b clauses vs remaining clauses; count shared boundary variables!
        block_vars = {v for c in clauses[:b] for v in c}
        rest_vars = {v for c in clauses[b:] for v in c}
        boundary = len(block_vars & rest_vars)
        ratio = boundary / b
        assert ratio >= 1.5, f"Expected Theta(b) shared boundary vars, got {ratio:.2f}*b"
        print(
            f"    b={b:3d}-clause block: {len(block_vars):3d} block vars, "
            f"{boundary:3d} shared with rest ({ratio:.2f} * b = Theta(b) -> NON-ASSOCIATIVE!)"
        )

    print("  VERDICT ON H12: LINK X FALSIFIED! Allender-Koucky requires BOTH constant depth D(b)=O(1)")
    print("  (RAM/NC^1 hit exact log n / e*ln n depth floors!) AND O(1)-interface associativity")
    print("  (3-SAT has Theta(b) boundary variables per b-clause block; associative S_5 is already O(n))!")


if __name__ == "__main__":
    print("=" * 88)
    print("CYCLE #67 — H12 (Chain 118 — ZERO-STRAWMAN!): Allender-Koucky (JACM 2010)")
    print("            Self-Reducibility Amplification on SIZE(O(n log^4 n))")
    print("=" * 88)
    audit_h12_allender_koucky()
    print("\nALL CYCLE #67 CHECKS PASSED!")
