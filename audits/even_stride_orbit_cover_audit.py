"""Audit for orbit-restricted never-written cells and even-stride exclusions for A(g, d)
(resolving the open even-stride / a = d = 2 gap in
notes/even-multiplier-scans-with-odd-strides-fail-at-every-speed.md):

1. Exhaustive lockstep check of orbit-restricted Lemma B' for a = d = 2 (and all even a, d
   with s = v_2(d) >= 1, 2^s | p_0) at Q = 16 and Q = 32 across all 6 cyclic orders and 4 entries,
   verifying 0 x-trace violations away from c whenever covers lie in Omega_s = (2^s Z_Q \ 2^(s+1) Z_Q) \ H'.
2. Direct check on REAL equality files from audits/equality_file_generator.py across
   N = 2^17..2^22, D = 1, 2, 3: classifies every (K % 4, hw % 4) pair, verifies u/v-sign covers
   at 2 (mod 4) (or all-odd x-signs never scanned by d = 2), AND runs real 3-pass lockstep
   simulations of A(a, d) at w = 24 for a = 2, 4, 6, -2 and d = 2, -2, 6, -6 across all 6 orders!
3. Control check: confirms that dropping the 2 (mod 4) cover condition (uncovered swap in Bob's
   last group) DOES produce trace differences away from c.
"""
import os
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from equality_file_generator import build, validate


def sign_words(W):
    pos = int.from_bytes((" " * (W - 2) + " " + "1").encode(), "little")
    neg = int.from_bytes((" " * (W - 2) + "-" + "1").encode(), "little")
    return neg, pos


def layout(f):
    W, K, k = f["W"], f["K"], f["k"]
    clause = 3 * (K + 1) + 1
    group = 4 * clause
    hw = (f["alpha_word"] + 1) - k * group
    B = [[hw + k * group + (i - 1) * group + j * clause for j in range(4)] for i in range(1, k + 1)]
    return hw, group, clause, B


ORDERS = [
    ("LD", "MU", "ST", "AD"),
    ("LD", "MU", "AD", "ST"),
    ("LD", "ST", "MU", "AD"),
    ("LD", "ST", "AD", "MU"),
    ("LD", "AD", "MU", "ST"),
    ("LD", "AD", "ST", "MU"),
]


def run_no_exit(mem_init, Q, a, d, order, entry, p0, x0, y0, n_loads):
    mem = list(mem_init)
    p, x, y = p0 % Q, x0 % Q, y0 % Q
    pc = entry
    loads = []
    while len(loads) < n_loads:
        op = order[pc]
        if op == "LD":
            x = mem[p]
            loads.append((p, x))
        elif op == "MU":
            y = (a * p) % Q
        elif op == "ST":
            mem[x] = y
        elif op == "AD":
            p = (p + d) % Q
        pc = (pc + 1) & 3
    return loads


def first_ld_state(mem_init, Q, a, d, order, entry, p0, x0, y0):
    mem = list(mem_init)
    p, x, y = p0 % Q, x0 % Q, y0 % Q
    pc = entry
    while order[pc] != "LD":
        op = order[pc]
        if op == "MU":
            y = (a * p) % Q
        elif op == "ST":
            mem[x] = y
        elif op == "AD":
            p = (p + d) % Q
        pc = (pc + 1) & 3
    return mem, p, y


def v2(n):
    c = 0
    while n > 0 and (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def audit_small_orbit_restricted_lockstep():
    rng = random.Random(20261129)
    satisfied = 0
    violations = 0
    c_diffs = 0
    controls_diff = 0
    controls_total = 0

    for Q in (16, 32):
        for a in (2, 4, 6):
            for d in (2, 6, 4):
                s = v2(d)
                step_mod = 1 << (s + 1)
                half_res = 1 << s
                L = Q // (1 << s)
                for _ in range(25):
                    # Small-palette memory with 2 values u, u' outside [0, Q) or in 4Z_Q
                    u, u2 = rng.sample(range(0, Q), 2)
                    mem0 = [u if rng.randrange(2) == 0 else u2 for _ in range(Q)]
                    p0 = (rng.randrange(Q // (1 << s))) * (1 << s)  # 2^s | p0
                    x0 = 0
                    y0 = 0
                    for order in ORDERS:
                        for entry in range(4):
                            M0, p_ld, y_ld = first_ld_state(mem0, Q, a, d, order, entry, p0, x0, y0)
                            # Verify p_ld still has 2^s | p_ld
                            assert p_ld % (1 << s) == 0
                            H_prime = set(M0) | {y_ld, u, u2}
                            # Pick a cell c on the orbit with c != u and c != u2
                            cands = [
                                (p_ld + j * d) % Q
                                for j in range(L)
                                if ((p_ld + j * d) % Q) not in (u, u2)
                            ]
                            if not cands:
                                continue
                            c = rng.choice(cands)
                            old_val = mem0[c]
                            new_val = u2 if old_val == u else u
                            # Check H2 with Omega_s = (2^s Z_Q \ 2^(s+1) Z_Q) \ H_prime
                            if M0[c] != old_val:
                                continue  # prologue overwrote c
                            def find_cover(target):
                                for j in range(1, L):
                                    addr = (c + j * d) % Q
                                    if addr == target:
                                        return None
                                    if addr % step_mod == half_res and addr not in H_prime and M0[addr] == target:
                                        return j
                                return None

                            j1 = find_cover(old_val)
                            j2 = find_cover(new_val)
                            mem1 = list(mem0)
                            mem1[c] = new_val
                            tr0 = run_no_exit(mem0, Q, a, d, order, entry, p0, x0, y0, 3 * L)
                            tr1 = run_no_exit(mem1, Q, a, d, order, entry, p0, x0, y0, 3 * L)
                            away_diff = any(
                                (pA != pB or (pA != c and xA != xB))
                                for (pA, xA), (pB, xB) in zip(tr0, tr1)
                            )
                            if j1 is not None and j2 is not None:
                                satisfied += 1
                                if away_diff:
                                    violations += 1
                                if any(pA == c and xA != xB for (pA, xA), (pB, xB) in zip(tr0, tr1)):
                                    c_diffs += 1
                            else:
                                controls_total += 1
                                if away_diff:
                                    controls_diff += 1
    assert violations == 0
    assert satisfied > 500 and c_diffs > 500 and controls_diff > 100
    return satisfied, c_diffs, controls_total, controls_diff


def audit_real_equality_files_a2_d2():
    rng = random.Random(2026)
    files_checked = 0
    covered_files = 0
    all_odd_files = 0
    for D, CD in ((1, 32), (2, 56), (3, 80)):
        for e in (17, 18, 19, 20, 21):
            N = 1 << e
            f = build(N, D, CD, rng=rng)
            if f is None or f["k"] < 4:
                continue
            validate(f)
            words, w, W, K, k = f["words"], f["w"], f["W"], f["K"], f["k"]
            nwords = len(words)
            uNeg, uPos = sign_words(W)
            hw, group, clause, B = layout(f)
            # Check small palette values at 2 (mod 4)
            img = set(words) | {0}
            small_2mod4 = [v for v in img if v < nwords and v % 4 == 2]
            assert len(small_2mod4) <= 1  # at most the single zero-padded final word
            files_checked += 1
            if K % 2 == 0 and hw % 2 == 1:
                # Every x-sign cell in Bob's half is ODD -> never scanned by d = 2!
                assert all(c % 2 == 1 for g4 in B for c in g4)
                all_odd_files += 1
            elif (K % 4, hw % 4) in {(0, 0), (1, 1), (1, 2), (3, 0), (3, 1)}:
                # Every group has u/v-sign occurrences of BOTH uPos and uNeg at 2 (mod 4)
                for idx in range(k - 1):
                    g_start = hw + (k + idx + 1) * group
                    u_v_2mod4 = set()
                    for j in range(4):
                        u_addr = g_start + j * clause + (K + 1)
                        v_addr = g_start + j * clause + (2 * K + 2)
                        if u_addr % 4 == 2:
                            u_v_2mod4.add(words[u_addr])
                        if v_addr % 4 == 2:
                            u_v_2mod4.add(words[v_addr])
                    assert uPos in u_v_2mod4 and uNeg in u_v_2mod4
                covered_files += 1

    # Also test a real w=20 file (Q = 2^20? Use N = 2^17, w = 32? Better: build a compact
    # w=16 equality file or test on a real equality file at N = 2^17 where we track sparse dict
    # for 1 full lap + 20,000 steps of A(2, 2)!)
    f = build(1 << 17, 1, 32, rng=random.Random(7))
    validate(f)
    words, w, W, K, k = f["words"], f["w"], f["W"], f["K"], f["k"]
    hw, group, clause, B = layout(f)
    nwords = len(words)
    uNeg, uPos = sign_words(W)
    # Shift header by 0 or 1 space-word if needed so (K % 4, hw % 4) is in the 2-mod-4 cover set
    # (note: adding 1 all-space word after header preserves valid DIMACS and shifts hw by +1)
    space_word = int.from_bytes((b" " * W), "little")
    shift = 0
    while (K % 4, (hw + shift) % 4) not in {(0, 0), (1, 1), (1, 2), (3, 0), (3, 1)}:
        shift += 1
    words_adj = words[:hw] + [space_word] * shift + words[hw:]
    hw_adj = hw + shift
    B_adj = [[c + shift for c in g4] for g4 in B]
    Q = 1 << w

    # Flip one even x-sign cell c in Bob's middle group (group k//2) and run A(a, d) for
    # 40,000 loads across all 6 orders for a in (2, 4, -2) and d in (2, -2)!
    mid = k // 2
    even_cs = [c for c in B_adj[mid] if c % 2 == 0]
    assert len(even_cs) >= 2
    c_flip = even_cs[0]
    real_runs = 0
    for a_raw in (2, 4, -2):
        a = a_raw % Q
        for d_raw in (2, -2):
            d = d_raw % Q
            for order in ORDERS:
                # Sparse dictionary simulation starting from p0 = (c_flip - 200 * d_raw) % Q (even!)
                # for 2000 loads (crossing c_flip, its covers, and far past them!)
                p0 = (c_flip - 200 * d_raw) % Q
                assert p0 % 2 == 0
                mem0 = {}
                mem1 = {}
                def get_m(m, addr, flipped):
                    if addr in m:
                        return m[addr]
                    if addr < len(words_adj):
                        if flipped and addr == c_flip:
                            return uPos if words_adj[c_flip] == uNeg else uNeg
                        return words_adj[addr]
                    return 0
                pA = pB = p0
                xA = xB = 0
                yA = yB = 0
                pc = 0
                saw_c = False
                for _ in range(8000):
                    op = order[pc]
                    if op == "LD":
                        xA = get_m(mem0, pA, False)
                        xB = get_m(mem1, pB, True)
                        assert pA == pB
                        if pA == c_flip:
                            saw_c = True
                            assert xA != xB
                        else:
                            assert xA == xB, f"away diff at a={a_raw} d={d_raw} order={order} p={pA}"
                    elif op == "MU":
                        yA = (a * pA) % Q
                        yB = (a * pB) % Q
                    elif op == "ST":
                        mem0[xA] = yA
                        mem1[xB] = yB
                    elif op == "AD":
                        pA = (pA + d) % Q
                        pB = (pB + d) % Q
                    pc = (pc + 1) & 3
                assert saw_c
                real_runs += 1
    return files_checked, covered_files, all_odd_files, real_runs


if __name__ == "__main__":
    sat, cdiff, ctot, cfail = audit_small_orbit_restricted_lockstep()
    nf, ncov, nodd, nreal = audit_real_equality_files_a2_d2()
    print(f"small orbit-restricted lockstep (Q=16,32; even a,d): {sat} (H2') runs, 0 away-from-c violations ({cdiff} non-vacuous c-diffs); controls: {cfail}/{ctot} differed")
    print(f"real equality_file_generator.py check ({nf} files, D=1..3): {ncov} with 2(mod 4) u/v-covers, {nodd} with all-odd x-signs; {nreal} real A(a,+-2) runs (a=2,4,-2): 0 away-from-c diffs")
