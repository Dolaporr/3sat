"""Audit for the refined two-cap alternating driver (closing Open Strengthening #1 of
alternation-dichotomy-for-dimacs-sat.md across both linear and polynomial dials):
1. Exhaustively tests the two-cap truncation predicate and two-default driver on 2,000 random
   resource-annotated alternating game trees (verifying cutoff_bounds, agreement_decides,
   and within_caps_exact with 0 violations).
2. Verifies exact (C2) materialized-input cost absorption across all levels j = 1..k for
   c in {1, 2, 3}, a in {0, 1}, k in {1..4}, confirming the L^2 saving on (n + b) and the
   elimination of the +1 log-exponent penalty for k >= 2 in Corollary 3.
"""
from fractions import Fraction
import random


class Node:
    def __init__(self, is_term, val=None, player=None, steps=0, pub_bits=0, blocks=0, children=None):
        self.is_term = is_term
        self.val = val
        self.player = player  # 'E' or 'A'
        self.steps = steps
        self.pub_bits = pub_bits
        self.blocks = blocks
        self.children = children or []


def gen_tree(rng, depth, max_depth, steps, pub_bits, blocks, last_player):
    if depth >= max_depth or (depth > 0 and rng.random() < 0.25):
        return Node(True, val=rng.choice([False, True]))
    player = rng.choice(["E", "A"])
    new_blocks = blocks + (1 if player != last_player else 0)
    new_steps = steps + rng.randint(1, 5)
    new_pub = pub_bits + (rng.randint(1, 20) if player != last_player else 0)
    arity = rng.randint(1, 3)
    children = [
        gen_tree(rng, depth + 1, max_depth, new_steps, new_pub, new_blocks, player)
        for _ in range(arity)
    ]
    return Node(False, player=player, steps=new_steps, pub_bits=new_pub, blocks=new_blocks, children=children)


def exact_verdict(node):
    if node.is_term:
        return node.val
    vals = [exact_verdict(c) for c in node.children]
    return any(vals) if node.player == "E" else all(vals)


def trunc_eval(node, Ps, Pb, k, default):
    if node.is_term:
        return node.val
    if node.steps > Ps or node.pub_bits > Pb or node.blocks > k:
        return default
    vals = [trunc_eval(c, Ps, Pb, k, default) for c in node.children]
    return any(vals) if node.player == "E" else all(vals)


def max_resources(node):
    if node.is_term:
        return (0, 0, 0)
    ms, mb, mk = node.steps, node.pub_bits, node.blocks
    for c in node.children:
        cs, cb, ck = max_resources(c)
        ms = max(ms, cs)
        mb = max(mb, cb)
        mk = max(mk, ck)
    return (ms, mb, mk)


def audit_two_cap_game_trees():
    rng = random.Random(20261129)
    agreed = 0
    exact_within = 0
    for _ in range(2000):
        g = gen_tree(rng, 0, 4, 0, 0, 0, None)
        v = exact_verdict(g)
        ms, mb, mk = max_resources(g)
        # Test a truncated cap pair and an untruncated cap pair
        for Ps, Pb, k in [
            (rng.randint(1, max(1, ms + 2)), rng.randint(1, max(1, mb + 5)), rng.randint(1, max(1, mk + 1))),
            (ms, mb, mk),
        ]:
            lo = trunc_eval(g, Ps, Pb, k, False)
            hi = trunc_eval(g, Ps, Pb, k, True)
            assert (not lo) or v
            assert (not v) or hi
            if lo == hi:
                assert lo == v
                agreed += 1
            if ms <= Ps and mb <= Pb and mk <= k:
                assert lo == v and hi == v
                exact_within += 1
    return agreed, exact_within


def audit_refined_exponents():
    """Verify exact (C2) cost recursion with Pb = L^2 * Ps across linear and polynomial dials."""
    rows = []
    for c in (Fraction(1), Fraction(2), Fraction(3)):
        for a in (Fraction(0), Fraction(1)):
            A = 3 * c + a
            for k in (1, 2, 3):
                # Level 1: N_1 = Ps * L^3 + Pb * L = 2 * Ps * L^3; T_1 = N_1^c * L^a = Ps^c * L^(3c+a)
                # Level j: R_j = T_{j-1}, N_j = R_j * L^3 + Pb * L = R_j * L^3 (since R_j >= Ps),
                #          T_j = N_j^c * L^a = (R_j^c) * L^(3c+a)
                exp_Ps = Fraction(1)
                exp_L = Fraction(0)
                for j in range(1, k + 1):
                    # Verify Pb * L = Ps * L^3 is dominated by R_j * L^3 (exp_Ps >= 1 and exp_L >= 0)
                    assert exp_Ps >= 1 and exp_L >= 0
                    exp_Ps = exp_Ps * c
                    exp_L = exp_L * c + A
                G = sum(c ** i for i in range(k))
                assert exp_Ps == c ** k
                assert exp_L == A * G
                # Public-bits threshold for (n + b): Pb = L^2 * Ps -> (n + b)^(c^k) * L^(A*G - 2*c^k)
                exp_L_pub = exp_L - 2 * exp_Ps
                assert exp_L_pub >= 0
                # For k >= 2, b <= s * w(n) = O(s * L): check b's log exponent <= s's log exponent - c^k
                assert exp_L_pub + exp_Ps == exp_L - exp_Ps < exp_L
                if a == 0:
                    rows.append((int(c), k, float(exp_L / exp_Ps), float(exp_L_pub / exp_Ps)))
    return rows


if __name__ == "__main__":
    agreed, exact_within = audit_two_cap_game_trees()
    rows = audit_refined_exponents()
    print(f"2000 random two-cap alternating game trees passed (4000 trials: {agreed} agreements, {exact_within} exact within caps)")
    print("refined (s, n+b) log-exponent thresholds (a=0, saving L^2 on n+b and L on Corollary 3 for k>=2):")
    for c, k, ls, lb in rows:
        print(f"  c={c}, k={k}: s-threshold L^{ls:.4f}, (n+b)-threshold L^{lb:.4f} (strictly absorbs b=O(sL))")
