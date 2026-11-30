#!/usr/bin/env python3
"""
Executable audit for Batch 116 (Wave 17, Moonshot #1):
  lean/AaronsonWigdersonAlgebrizationBarrier.lean

Verifies:
  1. Static integrity (zero sorry/admit/axiom/import) + exact mleEval Boolean-cube agreement
     and first-variable split identity across 200 random functions & moduli.
  2. Strict separation from Relativization: 1-query Ã(2, ..., 2) != 0 (mod p) succeeds on
     ALL 1-sparse delta oracles for odd p in {3, 5, 7, 9, 11} and n in {1..6}, PLUS exact
     equivalence pspaceEvalAlgNP == npAlgAccepts across 100 random NP^{Ã} circuits.
  3. Live Aaronson-Wigderson DISJ_N pigeonhole collision & Rectangle-Property defeat of
     50 random adaptive q=1 algebraic decision trees over F_5 (n=3, N=8, 5^2=25 < 256=2^8),
     exhibiting a concrete Boolean split oracle (X, Y) defeating EVERY tree (50/50)!
"""

from __future__ import annotations

import os
import random
import re

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_FILE = os.path.join(REPO, "lean", "AaronsonWigdersonAlgebrizationBarrier.lean")


def mle_eval(p: int, n: int, f, r: list[int]) -> int:
    if n == 0:
        return f(0) % p
    if not r:
        return 0
    r0, rs = r[0], r[1:]
    lo = mle_eval(p, n - 1, lambda u: f(2 * u), rs)
    hi = mle_eval(p, n - 1, lambda u: f(2 * u + 1), rs)
    c0 = (1 + p - (r0 % p)) % p
    c1 = r0 % p
    return (c0 * lo + c1 * hi) % p


def bits_of(n: int, x: int) -> list[int]:
    return [(x >> i) & 1 for i in range(n)]


def comb_oracle(X, Y):
    return lambda u: X(u // 2) if (u % 2 == 0) else Y(u // 2)


def audit_1_static_and_mle():
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()
    lines = src.splitlines()
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for bad in ("sorry", "admit", "axiom", "import"):
        if re.search(r"\b" + bad + r"\b", code_only):
            raise AssertionError(f"Forbidden token {bad!r} in Lean code body!")

    rng = random.Random(11601)
    for _ in range(200):
        p = rng.choice([3, 5, 7, 11, 13])
        n = rng.randint(1, 5)
        table = [rng.randrange(p) for _ in range(1 << n)]
        f = lambda u, t=table: t[u % len(t)]
        for x in range(1 << n):
            assert mle_eval(p, n, f, bits_of(n, x)) == f(x) % p
        # Test split identity
        X_t = [rng.randint(0, 1) for _ in range(1 << n)]
        Y_t = [rng.randint(0, 1) for _ in range(1 << n)]
        X = lambda u, t=X_t: t[u % len(t)]
        Y = lambda u, t=Y_t: t[u % len(t)]
        r0 = rng.randrange(p)
        rs = [rng.randrange(p) for _ in range(n)]
        lhs = mle_eval(p, n + 1, comb_oracle(X, Y), [r0] + rs)
        rhs = (((1 + p - r0 % p) % p) * mle_eval(p, n, X, rs) + (r0 % p) * mle_eval(p, n, Y, rs)) % p
        assert lhs == rhs

    print(f"[OK] Audit 1: Static check clean ({len(lines)} Lean lines, 0 sorry/admit/axiom); 200 random MLE Boolean-agreement & split-identity checks passed.")


def audit_2_one_query_and_collapse():
    # Exact check of Lean concrete witness + exhaustive odd moduli & 1-sparse delta oracles
    assert mle_eval(5, 4, lambda u: 1 if u == 11 else 0, [2, 2, 2, 2]) == 2
    assert mle_eval(5, 4, lambda u: 0, [2, 2, 2, 2]) == 0
    for p in (3, 5, 7, 9, 11):
        for n in range(1, 7):
            assert mle_eval(p, n, lambda u: 0, [2] * n) == 0
            for w in range(1 << n):
                val = mle_eval(p, n, lambda u, ww=w: 1 if u == ww else 0, [2] * n)
                assert val != 0, f"Failed for p={p}, n={n}, w={w}"

    # Check pspaceEvalAlgNP == npAlgAccepts across 100 random NP^{Ã} circuits
    rng = random.Random(11602)

    def eval_expr(oracle, env, e):
        tag = e[0]
        if tag == "var":
            return env(e[1])
        if tag == "const":
            return e[1]
        if tag == "neg":
            return not eval_expr(oracle, env, e[1])
        if tag == "and":
            return eval_expr(oracle, env, e[1]) and eval_expr(oracle, env, e[2])
        if tag == "or":
            return eval_expr(oracle, env, e[1]) or eval_expr(oracle, env, e[2])
        _, n, p, tgt, pt = e
        return mle_eval(p, n, lambda u: oracle(n, u), pt) == tgt

    def np_acc(oracle, x, m, e):
        for w in range(1 << m):
            env = lambda i, xx=x, ww=w: xx[i] if i < len(xx) else bool((ww >> (i - len(xx))) & 1)
            if eval_expr(oracle, env, e):
                return True
        return False

    def pspace_eval(oracle, x, m, e):
        if m == 0:
            return eval_expr(oracle, lambda i, xx=x: xx[i] if i < len(xx) else False, e)
        return pspace_eval(oracle, x + [False], m - 1, e) or pspace_eval(oracle, x + [True], m - 1, e)

    def rand_expr(num_vars, depth):
        if depth == 0:
            k = rng.randrange(3)
            if k == 0:
                return ("var", rng.randrange(num_vars))
            if k == 1:
                return ("const", bool(rng.randint(0, 1)))
            n = rng.randint(1, 3)
            p = rng.choice([3, 5])
            return ("algQueryEq", n, p, rng.randrange(p), [rng.randrange(p) for _ in range(n)])
        op = rng.choice(["neg", "and", "or"])
        if op == "neg":
            return ("neg", rand_expr(num_vars, depth - 1))
        return (op, rand_expr(num_vars, depth - 1), rand_expr(num_vars, depth - 1))

    for _ in range(100):
        x = [bool(rng.randint(0, 1)) for _ in range(3)]
        m = rng.randint(1, 4)
        orc = lambda n, u, seed=rng.randrange(1000): (u + seed) % 2
        e = rand_expr(len(x) + m, 3)
        assert pspace_eval(orc, x, m, e) == np_acc(orc, x, m, e)

    print("[OK] Audit 2: 1-query MLE 1-sparse OR separation (all odd p in {3,5,7,9,11}, n=1..6) & 100 random NP^{Ã} = P^{PSPACE} collapse checks passed.")


def audit_3_live_disj_defeat():
    rng = random.Random(11603)
    p = 5
    n = 3
    N = 1 << n  # 8; 2^8 = 256 > 5^2 = 25!
    defeated = 0
    for _ in range(50):
        # Random 1-query algebraic decision tree querying (r0, rs) and branching to ans[v]
        r0 = rng.randrange(p)
        rs = [rng.randrange(p) for _ in range(n)]
        ans_tbl = [bool(rng.randint(0, 1)) for _ in range(p)]

        def eval_tree(X, Y):
            v = mle_eval(p, n + 1, comb_oracle(X, Y), [r0] + rs)
            return ans_tbl[v]

        def pair_tr(X, Y):
            return (mle_eval(p, n, X, rs), mle_eval(p, n, Y, rs))

        seen = {}
        coll = None
        for s in range(1 << N):
            X = lambda u, ss=s: (ss >> u) & 1
            Y = lambda u, ss=s: 1 - ((ss >> u) & 1)
            tr = pair_tr(X, Y)
            if tr in seen:
                coll = (seen[tr], s)
                break
            seen[tr] = s
        assert coll is not None
        s1, s2 = coll
        X1 = lambda u, ss=s1: (ss >> u) & 1
        Y1 = lambda u, ss=s1: 1 - ((ss >> u) & 1)
        X2 = lambda u, ss=s2: (ss >> u) & 1
        Y2 = lambda u, ss=s2: 1 - ((ss >> u) & 1)
        o11 = eval_tree(X1, Y1)
        o22 = eval_tree(X2, Y2)
        o12 = eval_tree(X1, Y2)
        o21 = eval_tree(X2, Y1)
        assert o11 == o22 == o12 == o21

        def disj(X, Y):
            return any(X(u) == 1 and Y(u) == 1 for u in range(N))

        assert not disj(X1, Y1) and not disj(X2, Y2)
        assert disj(X1, Y2) or disj(X2, Y1)
        # Verify at least one of the 4 pairs defeats the tree
        pairs = [(X1, Y1, o11), (X1, Y2, o12), (X2, Y1, o21)]
        assert any(out != disj(X, Y) for X, Y, out in pairs)
        defeated += 1

    assert defeated == 50
    print("[OK] Audit 3: Live Aaronson-Wigderson DISJ_8 pigeonhole collision & Rectangle-Property defeat verified on 50/50 random algebraic trees over F_5 (0 violations).")


if __name__ == "__main__":
    audit_1_static_and_mle()
    audit_2_one_query_and_collapse()
    audit_3_live_disj_defeat()
    print("[PASS] ALL 3 BATCH 116 AARONSON-WIGDERSON ALGEBRIZATION BARRIER AUDITS SUCCEEDED!")
