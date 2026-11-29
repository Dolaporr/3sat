"""Audit for the polynomial-exponent alternation dichotomy (Open Strengthening #2 of
alternation-dichotomy-for-dimacs-sat.md):
1. Checks the exact iterated clock recursion H_j, T_k = P^(c^k) * L^((3c+a)*G_c(k)) across
   rational c in {1, 3/2, 2, 5/2, 3}, a in {0, 1/2, 1}, and k = 1..4.
2. Checks the width ratio w(W, N_DIMACS) <= R * w(W, n) and the 2^(ceil(eps * L))-way
   radix-trie host memory footprint inside standard Model R (W = 12) for quadratic SAT
   (c=2, k=1,2,3) and cubic SAT (c=3, k=1,2) and arbitrary Model R_W (W = ceil(tau) + 2).
3. Verifies exact integer binary-search computation of the truncation budget P in O(polylog n)
   word operations without floating-point arithmetic.
"""
from fractions import Fraction
import math


def geom_sum(c, k):
    s = Fraction(0)
    p = Fraction(1)
    for _ in range(k):
        s += p
        p *= c
    return s


def audit_clock_recursion():
    checked = 0
    for c in [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]:
        for a in [Fraction(0), Fraction(1, 2), Fraction(1)]:
            A = 3 * c + a
            for k in range(1, 5):
                # Iterative computation of exponents (exp_P, exp_L) for T_k:
                exp_P = Fraction(1)
                exp_L = Fraction(0)
                for _ in range(k):
                    exp_P = exp_P * c
                    exp_L = exp_L * c + A
                G = geom_sum(c, k)
                assert exp_P == c ** k
                assert exp_L == A * G
                if c > 1:
                    assert G == (c ** k - 1) / (c - 1)
                else:
                    assert G == k
                checked += 1
    return checked


def ceil_log2(m):
    if m <= 1:
        return 0
    return (m - 1).bit_length()


def word_width(W, m):
    return W * ceil_log2(m + 2)


def audit_width_and_trie_capacity():
    # Standard Model R (W = 12) concrete milestones:
    # Quadratic SAT (c=2, a=0): k=1 (tau=4), k=2 (tau=8), k=3 (tau=11)
    # Cubic SAT (c=3, a=0): k=1 (tau=6), k=2 (tau=11)
    milestones = [
        ("quad-k1", Fraction(2), 1, Fraction(4), 12),
        ("quad-k2", Fraction(2), 2, Fraction(8), 12),
        ("quad-k3", Fraction(2), 3, Fraction(11), 12),
        ("cubic-k1", Fraction(3), 1, Fraction(6), 12),
        ("cubic-k2", Fraction(3), 2, Fraction(11), 12),
        ("cubic-k3-W30", Fraction(3), 3, Fraction(28), 30),
    ]
    results = []
    for name, c, k, tau, W in milestones:
        assert tau > c ** k
        assert tau < W
        # Choose eps = (W - tau) / 3 so fanout F = 2^ceil(eps * L) gives (d * T + 1) * F < 2^w(W, n)
        eps = float(W - tau) / 3.0
        for logn in (20, 30, 40):
            n = 1 << logn
            L = ceil_log2(n + 2)
            w_host = word_width(W, n)
            # Maximum compiled formula length N_DIMACS <= n^(tau) * L^3 <= (n + 2)^(ceil(tau) + 1)
            R = math.ceil(float(tau)) + 1
            N_dimacs = (n ** int(math.ceil(float(tau)))) * (L ** 3)
            w_S = word_width(W, N_dimacs)
            assert w_S <= R * w_host
            # Trie fanout F = 2^b where b = max(1, ceil(eps * L))
            b = max(1, math.ceil(eps * L))
            d = math.ceil(w_S / b)
            # Constant depth independent of n: d <= ceil(W * R / eps) + 1
            assert d <= math.ceil(W * R / eps) + 2
            # Total trie words allocated over T = n^tau steps: (d * T + 1) * 2^b < 2^w_host
            T_steps = n ** int(tau)
            trie_words = (d * T_steps + 1) * (1 << b)
            assert trie_words < (1 << w_host), f"{name} logn={logn}: overflow"
        results.append((name, float(tau / (c ** k)), float((3 * c * geom_sum(c, k)) / (c ** k))))
    return results


def audit_integer_budget_binary_search():
    """Verify exact integer binary search for P = floor(gamma * n^(u/v) / L^(r/s))
    matches float formula within 1 across rational exponents.
    """
    cases = [
        (Fraction(2), 2, Fraction(8)),   # P ~ n^2 / L^(9/2)
        (Fraction(2), 3, Fraction(11)),  # P ~ n^(11/8) / L^(21/4)
        (Fraction(3), 2, Fraction(11)),  # P ~ n^(11/9) / L^4
    ]
    for c, k, tau in cases:
        A = 3 * c
        G = geom_sum(c, k)
        exp_n = tau / (c ** k)
        exp_L = (A * G) / (c ** k)
        # Common denominator D for exact integer test: P^D * L^(D*exp_L) <= floor(gamma^D) * n^(D*exp_n)
        D = math.lcm(exp_n.denominator, exp_L.denominator)
        un = int(exp_n * D)
        rL = int(exp_L * D)
        for logn in (16, 24, 32):
            n = 1 << logn
            L = ceil_log2(n + 2)
            # Use gamma = 1/2 -> rhs = (n^un) >> D
            lo, hi = 0, n ** 2
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if (mid ** D) * (L ** rL) <= (n ** un) >> D:
                    lo = mid
                else:
                    hi = mid - 1
            P_int = lo
            P_flt = 0.5 * (n ** float(exp_n)) / (L ** float(exp_L))
            assert abs(P_int - math.floor(P_flt)) <= 1
    return len(cases) * 3


if __name__ == "__main__":
    n_rec = audit_clock_recursion()
    milestones = audit_width_and_trie_capacity()
    n_bs = audit_integer_budget_binary_search()
    print(f"checked {n_rec} polynomial clock recursions (exact match)")
    print(f"checked {len(milestones)} width/radix-trie milestones (Model R W=12 & R_W) and {n_bs} integer binary-search budgets:")
    for name, p_exp, l_exp in milestones:
        print(f"  {name}: speedup threshold n^{p_exp:.4f} / L^{l_exp:.4f}")
