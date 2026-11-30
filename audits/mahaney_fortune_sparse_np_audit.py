"""Independent pure-Python audit for Batch 123:
Fortune's Theorem (1979) & Mahaney's Theorem (JCSS 1982) on sparse NP/co-NP hardness.
"""
import random


def split_all(ivs):
    out = []
    for lo, hi in ivs:
        if hi - lo <= 1:
            out.append((lo, hi))
        else:
            mid = (lo + hi) // 2
            out.append((lo, mid))
            out.append((mid, hi))
    return out


def dedup_by(f, ivs):
    seen = set()
    out = []
    for iv in ivs:
        y = f(iv)
        if y not in seen:
            seen.add(y)
            out.append(iv)
    return out


def fortune_solve(n, B, sat, f):
    front = [(0, 1 << n)]
    max_width = 1
    for _ in range(n):
        nxt = dedup_by(f, split_all(front))
        if len(nxt) > B:
            return True, max_width
        max_width = max(max_width, len(nxt))
        front = nxt
    return any(lo < hi and sat(lo) for lo, hi in front), max_width


def prune_one(g, ivs):
    for i in range(len(ivs) - 1):
        gi = g(ivs[i][0])
        if any(g(ivs[j][0]) == gi for j in range(i + 1, len(ivs))):
            return ivs[:i] + ivs[i + 1:]
    return ivs[:-1]


def mahaney_solve(n, B, sat, g):
    front = [(0, 1 << n)]
    max_width = 1
    for _ in range(n):
        nxt = split_all(front)
        while len(nxt) > B:
            nxt = prune_one(g, nxt)
        max_width = max(max_width, len(nxt))
        front = nxt
    return any(lo < hi and sat(lo) for lo, hi in front), max_width


def check_1_lean_witness():
    S = {2, 7, 13}
    B = 3
    sat1 = lambda w: w in (5, 11)
    unsat = lambda w: False

    def f_red(sat_fn):
        def f(iv):
            lo, hi = iv
            if any(sat_fn(w) for w in range(lo, hi)):
                return 1
            return (2, 7, 13)[lo % 3]
        return f

    def g_red(sat_fn):
        def g(a):
            if any(sat_fn(w) for w in range(a, 16)):
                return (2, 7, 13)[a % 3]
            return (a + 3) % 16
        return g

    assert fortune_solve(4, B, sat1, f_red(sat1))[0] is True
    assert fortune_solve(4, B, unsat, f_red(unsat))[0] is False
    assert mahaney_solve(4, B, sat1, g_red(sat1))[0] is True
    assert mahaney_solve(4, B, unsat, g_red(unsat))[0] is False
    print("[OK] Check 1: Lean live witness (n=4, B=3, S={2,7,13}) verified for both Fortune & Mahaney on SAT and UNSAT.")


def check_2_adversarial_fortune():
    rng = random.Random(12301)
    for trial in range(100):
        n = rng.randint(4, 7)
        M = 1 << n
        B = rng.randint(1, 8)
        U = max(20, 4 * B)
        S = sorted(rng.sample(range(U), rng.randint(1, B)))
        nonS = [y for y in range(U) if y not in S]
        # Half SAT (random 1..5 witnesses), half UNSAT
        wits = set(rng.sample(range(M), rng.randint(1, 5))) if trial % 2 == 0 else set()
        sat = lambda w, ws=wits: w in ws
        cache = {}
        def f(iv):
            if iv not in cache:
                lo, hi = iv
                has_s = any(w in wits for w in range(lo, hi))
                cache[iv] = rng.choice(nonS) if has_s else rng.choice(S)
            return cache[iv]
        ans, mw = fortune_solve(n, B, sat, f)
        assert ans == (len(wits) > 0) and mw <= B
    print("[OK] Check 2: Fortune width-B solver matched ground truth on 100/100 adversarial random co-SAT->sparse reductions (frontier <= B).")


def check_3_adversarial_mahaney():
    rng = random.Random(12302)
    for trial in range(100):
        n = rng.randint(4, 7)
        M = 1 << n
        B = rng.randint(1, 8)
        U = max(20, 4 * B)
        S = sorted(rng.sample(range(U), rng.randint(1, B)))
        nonS = [y for y in range(U) if y not in S]
        wits = set(rng.sample(range(M), rng.randint(1, 5))) if trial % 2 == 0 else set()
        sat = lambda w, ws=wits: w in ws
        max_w = max(wits) if wits else -1
        # Randomized adversarial Left-SAT reduction into sparse set S
        g_table = [rng.choice(S) if a <= max_w else rng.choice(nonS) for a in range(M)]
        g = lambda a, gt=g_table: gt[a]
        ans, mw = mahaney_solve(n, B, sat, g)
        assert ans == (len(wits) > 0) and mw <= B
    print("[OK] Check 3: Mahaney maximum-witness interval-pruning solver matched ground truth on 100/100 adversarial random Left-SAT->sparse reductions (frontier <= B).")


if __name__ == "__main__":
    check_1_lean_witness()
    check_2_adversarial_fortune()
    check_3_adversarial_mahaney()
    print("\nALL 3 CHECKS PASSED.")
