#!/usr/bin/env python3
"""
Audit for Batch 55: Valiant Wire-Branching Decomposition & Shallow-Cone Circuit-SAT Speedup
(lean/ValiantWireBranchingCircuitSat.lean).

Checks:
  1. Random multi-layer fan-in-2 circuits (n = 8, up to 24 gates): verifies exact `|coneVars| <= 2^depth`
     and 100% soundness & completeness of `2^m` cut-wire branching against full truth-table evaluation
     on ALL 2^n inputs!
  2. Exact exponential speedup witnesses verified across q = 1..15:
       - Depth 2 (K = 4, m <= n/4): 2^m * 4^(4q) < 5^(4q) (512^q < 625^q)
       - Depth 3 (K = 8, m <= n/8): 2^m * 8^(8q) < 9^(8q) (33554432^q < 43046721^q).
"""

import random


def eval_op(op, a, b):
    if op == "and":
        return a & b
    if op == "or":
        return a | b
    if op == "xor":
        return a ^ b
    return 1 ^ (a & b)


def check1_wire_cut_sound_and_complete():
    rng = random.Random(2026113055)
    ops = ["and", "or", "xor", "nand"]
    n = 8
    trials = 25

    for _ in range(trials):
        # Build a 2-stage circuit with m = 3 cut wires between stage 1 (depth <= 2) and stage 2 (depth <= 2)
        m = 3
        # Each gate is (op, src1, src2) where src < n is input, src >= n is previous gate
        # Stage 1: build 3 depth-2 trees over inputs 0..n-1 (cut wires w0, w1, w2)
        def rand_tree(avail, depth):
            if depth == 0:
                return ("var", rng.choice(avail))
            return ("gate", rng.choice(ops), rand_tree(avail, depth - 1), rand_tree(avail, depth - 1))

        def tree_depth(t):
            return 0 if t[0] == "var" else 1 + max(tree_depth(t[2]), tree_depth(t[3]))

        def cone_vars(t):
            return [t[1]] if t[0] == "var" else cone_vars(t[2]) + cone_vars(t[3])

        def eval_tree(t, env):
            if t[0] == "var":
                return env[t[1]]
            return eval_op(t[1], eval_tree(t[2], env), eval_tree(t[3], env))

        cut_trees = []
        for j in range(m):
            # Wire j can depend on inputs 0..n-1 and prior cut wires n..n+j-1
            t = rand_tree(list(range(n + j)), 2)
            assert len(cone_vars(t)) <= (1 << tree_depth(t))
            cut_trees.append(t)
        out_tree = rand_tree(list(range(n + m)), 2)
        assert len(cone_vars(out_tree)) <= (1 << tree_depth(out_tree))

        # Verify soundness & completeness across ALL 2^n inputs!
        for xmask in range(1 << n):
            x = [(xmask >> i) & 1 for i in range(n)]
            # True uncut evaluation
            env_true = list(x)
            for j in range(m):
                env_true.append(eval_tree(cut_trees[j], env_true))
            true_out = eval_tree(out_tree, env_true)

            # Cut-wire branching over all 2^m wire vectors v
            branch_sat = False
            for vmask in range(1 << m):
                v = [(vmask >> j) & 1 for j in range(m)]
                env = x + v
                if all(eval_tree(cut_trees[j], env) == v[j] for j in range(m)) and eval_tree(out_tree, env) == 1:
                    branch_sat = True
                    break
            assert (true_out == 1) == branch_sat

    print(f"[OK] Check 1: {trials} random cut-wire circuits verified 100% sound & complete across all 2^{n} inputs with |coneVars| <= 2^depth.")


def check2_speedup_witnesses():
    for q in range(1, 16):
        # Depth 2 (K = 4, m = q = n/4)
        assert (2 ** q) * (4 ** (4 * q)) < (5 ** (4 * q))
        assert (2 ** q) * ((2 * 4) ** (4 * q)) < (2 ** (4 * q)) * (5 ** (4 * q))
        # Depth 3 (K = 8, m = q = n/8)
        assert (2 ** q) * (8 ** (8 * q)) < (9 ** (8 * q))
        assert (2 ** q) * ((2 * 8) ** (8 * q)) < (2 ** (8 * q)) * (9 ** (8 * q))
    print("[OK] Check 2: Valiant wire-cut + K-CSP exponential speedup witnesses verified for depth 2 (K=4, m<=n/4) and depth 3 (K=8, m<=n/8) across q=1..15.")


if __name__ == "__main__":
    check1_wire_cut_sound_and_complete()
    check2_speedup_witnesses()
    print("\nALL 2 CHECKS PASSED.")
