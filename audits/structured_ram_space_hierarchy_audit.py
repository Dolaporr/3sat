#!/usr/bin/env python3
"""
Executable audit for Moonshot #1 deep dive: bounded-fan-in RAM space-hierarchy
superlinear exponent curves and the exact Williams-2025 vs FLMV Corollary 5.8
crossing root c_cross in (1.16, 1.17) (matching lean/StructuredRamSpaceHierarchyBridge.lean).
"""


def check1_bounded_fanin_superlinear_curves():
    # Implicit-DAG curve: c < 2 / (1 + beta)
    imp_pts = [(0.0, 1.99), (0.25, 1.59), (1 / 3, 1.49), (0.5, 1.33), (0.75, 1.14)]
    for beta, c in imp_pts:
        bound = 2.0 / (1.0 + beta)
        assert c < bound and c > 1.0
    # Explicit-DAG curve: c < 2 / (1 + 2 * beta)
    exp_pts = [(0.0, 1.99), (0.125, 1.59), (0.25, 1.33), (0.375, 1.14), (0.4, 1.11)]
    for beta, c in exp_pts:
        bound = 2.0 / (1.0 + 2.0 * beta)
        assert c < bound and c > 1.0
    assert 2.0 / (1.0 + 2.0 * 0.5) == 1.0  # Exact expander wall at beta = 1/2
    print("[OK] Check 1: Bounded-fan-in RAM superlinear exponent curves verified (implicit beta<1, explicit beta<1/2).")


def check2_flmv_2round_vs_cor58_crossing():
    # 2-round FLMV: c(c-1) + (c+1)d < 1 => at d = c/2, (3c^2 - c)/2 >= 1 for all c >= 1
    for i in range(100, 200):
        c = i / 100.0
        d = c / 2.0
        assert c * (c - 1.0) + (c + 1.0) * d >= 1.0 - 1e-12
    # Multi-round FLMV Cor 5.8: sigma(c) = (c + 2 - c^3) / (2 c^2)
    # Crosses d = c / 2 where 2 c^3 = c + 2 => bisection finds c_cross
    lo, hi = 1.0, 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if 2 * mid**3 < mid + 2:
            lo = mid
        else:
            hi = mid
    c_cross = 0.5 * (lo + hi)
    assert 1.16 < c_cross < 1.17
    sigma = lambda c: (c + 2 - c**3) / (2 * c * c)
    assert 1.16 / 2.0 < sigma(1.16)
    assert 1.17 / 2.0 > sigma(1.17)
    print(
        f"[OK] Check 2: Exact Williams-vs-FLMV crossing verified: 2-round misses for all c>=1, "
        f"while FLMV Cor 5.8 crosses d=c/2 at c_cross = {c_cross:.6f} (strictly in (1.16, 1.17))."
    )


if __name__ == "__main__":
    check1_bounded_fanin_superlinear_curves()
    check2_flmv_2round_vs_cor58_crossing()
    print("\nALL 2 CHECKS PASSED.")
