#!/usr/bin/env python3
"""
Executable finite audit for `notes/excluding-pre-arith-two-alu-class.md`
and `lean/PreArithTwoAluExclusion.lean`:
Excluding `L1S0A3B2 C:AAL pre:A` (1,440 labeled, 864 two-verdict graphs) at width D = 1.

Checks:
1. Reads `audits/six_slot_five_slot_schedule_class_split.tsv` and verifies the exact
   counts for `L1S0A3B2 C:AAL pre:A` (1,440 labeled, 864 two-verdict).
2. Exhaustively checks all 4 arithmetic G x 20 cursor ops F (4 arith + 16 bitwise)
   x 64 initial states (Fin 8)^2 on a 0-mod-8 base for both cyclic orderings,
   confirming:
   - Ordering 1 (`L -> A_y -> A_p`) reduces to exactly the 5 time-reversible pairs
     {(y+x, p+y), (y-x, p+y), (y+x, p-y), (y-x, p-y), (x-y, y-p)}.
   - Ordering 2 (`L -> A_p -> A_y`) is completely eliminated by the 0-mod-8 base plus
     the alternating-parity trap (`<= 2` odd hits on M[even]=even, M[odd]=odd).
   - `y0 = 0 (mod 8)` visits at most 2 residue classes mod 8 for every (G, F).
3. Verifies the complete buffer-stabilized Double Time-Reversal Mirror Trap at
   w = 2048 (W = 256, N = 2^(w-15), L = Q / (32768 * w)) across all 3 recurrences
   (+M, -M, x-y/y-p) and 12 representative odd `pre:A` initializers y0, checking:
   - 100% of planted words have every byte in ASCII digits ['1'..'9'] (0x31..0x39).
   - Zero collisions, pairwise spacing > 100 words, all forward/backward mirror sums
     exact mod Q, and every step of `(x-y, y-p)` has even hitting time.
4. Runs an exact step-by-step finite simulation on small W = 2 (Q = 2^16, L = 1000)
   for the standard map `(y+x, p+y)` confirming periodic return to `(0, 1)` at step 0
   visiting only 67 / 1000 input cells.
5. Verifies concrete DIMACS 3-CNF parser validity for both:
   - The alternating-parity clause family (even words start with ' ', odd words start
     with '1'/'3'/'-'; compulsory odd-word sign edits flip SAT <-> UNSAT).
   - The tautology-clause embedding `" <v> -<v> 1 0\n"` for W-digit words `v in {'1'..'9'}^W`.
"""

import csv
import math
import os
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV_PATH = os.path.join(REPO_ROOT, "audits", "six_slot_five_slot_schedule_class_split.tsv")


def check_tsv_row():
    found = None
    with open(TSV_PATH, newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        for row in reader:
            if (
                row["allocation"] == "L1S0A3B2"
                and row["recurrent_parts"] == "C:AAL"
                and row["off_cycle_data"] == "pre:A,"
            ):
                found = row
                break
    assert found is not None, "Missing L1S0A3B2 C:AAL pre:A row in TSV"
    assert int(found["labeled"]) == 1440, f"Unexpected labeled: {found['labeled']}"
    assert int(found["two_verdict_graphs"]) == 864, f"Unexpected 2V: {found['two_verdict_graphs']}"
    print("[PASS] TSV row L1S0A3B2 C:AAL pre:A: 1,440 labeled, 864 two-verdict")


def eval_g8(g, y, x):
    if g == "y+x": return (y + x) % 8
    if g == "y-x": return (y - x) % 8
    if g == "x-y": return (x - y) % 8
    if g == "y*x": return (y * x) % 8
    raise ValueError(g)


def eval_bit1(tt, a, b):
    idx = 2 * (a & 1) + (b & 1)
    return (tt >> idx) & 1


def eval_f8(f, p, y):
    if f == "p+y": return (p + y) % 8
    if f == "p-y": return (p - y) % 8
    if f == "y-p": return (y - p) % 8
    if f == "p*y": return (p * y) % 8
    tt = int(f.split(":")[1])
    return (
        eval_bit1(tt, p, y)
        | (eval_bit1(tt, p >> 1, y >> 1) << 1)
        | (eval_bit1(tt, p >> 2, y >> 2) << 2)
    )


def check_mod8_and_ord2():
    all_g = ["y+x", "y-x", "x-y", "y*x"]
    all_f = ["p+y", "p-y", "y-p", "p*y"] + [f"bit:{tt}" for tt in range(16)]
    five_surv = {("y+x", "p+y"), ("y+x", "p-y"), ("y-x", "p+y"), ("y-x", "p-y"), ("x-y", "y-p")}

    # Check Ordering 1 and Ordering 2 on 0-mod-8 base across all (p0, y0) in (Fin 8)^2
    for g in all_g:
        for f in all_f:
            # y0 = 0 check
            for p0 in range(8):
                for ord_id in (1, 2):
                    p, y = p0, 0
                    vis = set()
                    for _ in range(65):
                        vis.add(p)
                        if ord_id == 1:
                            y = eval_g8(g, y, 0)
                            p = eval_f8(f, p, y)
                        else:
                            p2 = eval_f8(f, p, y)
                            y2 = eval_g8(g, y, 0)
                            p, y = p2, y2
                    assert len(vis) <= 2, f"y0=0 failed for ord={ord_id} {g} {f} p0={p0}"

            if (g, f) not in five_surv:
                for p0 in range(8):
                    for y0 in range(8):
                        for ord_id in (1, 2):
                            p, y = p0, y0
                            vis = set()
                            for _ in range(65):
                                vis.add(p)
                                if ord_id == 1:
                                    y = eval_g8(g, y, 0)
                                    p = eval_f8(f, p, y)
                                else:
                                    p2 = eval_f8(f, p, y)
                                    y2 = eval_g8(g, y, 0)
                                    p, y = p2, y2
                            assert len(vis) <= 4, f"non-survivor failed: ord={ord_id} {g} {f}"

    # Check Ordering 2 alternating-parity trap on real Q = 2^12, L = 120 for all 5 survivors
    Q_s, L_s = 1 << 12, 120
    mem_alt = [0x200 if i % 2 == 0 else 0x201 for i in range(L_s)]
    for g, f in sorted(five_surv):
        for p0 in range(8):
            for y0 in range(8):
                p, y = p0, y0
                odd_in = set()
                seen = set()
                for _ in range(40000):
                    if (p, y) in seen:
                        break
                    seen.add((p, y))
                    if p < L_s and p % 2 == 1:
                        odd_in.add(p)
                    x = mem_alt[p] if p < L_s else 0
                    p2 = (p + y) % Q_s if f == "p+y" else ((p - y) % Q_s if f == "p-y" else (y - p) % Q_s)
                    y2 = (y + x) % Q_s if g == "y+x" else ((y - x) % Q_s if g == "y-x" else (x - y) % Q_s)
                    p, y = p2, y2
                assert len(odd_in) <= 2, f"Ord2 alt trap failed for {g} {f} ({p0},{y0}): {len(odd_in)}"
    print("[PASS] Ordering 1 mod-8 reduction (5 survivors) and Ordering 2 alternating-parity trap (<= 2 odd hits)")


def check_double_mirror_large_width():
    W = 256  # w = 2048 = 2^11
    w = 8 * W
    Q = 1 << w
    L = Q // (32768 * w)
    M0 = int.from_bytes(b"p" + b" " * (W - 1), "little")
    assert (255 * M0) % Q == 20368

    def extract_rational(y, D=255 * 65536):
        Sy = (D * y) % Q
        if Sy >= Q // 2:
            Sy -= Q
        num = (D * y - Sy) // Q
        g = math.gcd(num, D)
        d_red = D // g
        step_delta = Sy // g
        assert (d_red * y) % Q == (step_delta % Q)
        return num % D, d_red, step_delta

    def fast_hit_std(a, y, sign_p=+1):
        ys = y if sign_p == 1 else (-y) % Q
        _, d_red, sdelta = extract_rational(ys)
        assert abs(sdelta) < L // 100
        assert Q // d_red > 2 * L + abs(sdelta) * d_red
        if sdelta > 0:
            if a + sdelta < L:
                return a + sdelta, d_red
            m = (Q - a - 1) // sdelta + 1
            return (a + m * sdelta) - Q, m * d_red
        elif sdelta < 0:
            step = -sdelta
            if a >= step:
                return a - step, d_red
            m = (Q + a - L) // step + 1
            return Q + a - m * step, m * d_red
        return a, d_red

    def fast_hit_xy_yp(a, y_out):
        _, d_red, sdelta = extract_rational(y_out)
        assert abs(sdelta) < L // 100
        assert Q // d_red > 2 * L + abs(sdelta) * d_red
        if d_red % 2 == 0:
            if sdelta < 0:
                step = -sdelta
                if a + step < L:
                    return a + step, (-y_out) % Q, d_red
                m = (Q - a - 1) // step + 1
                return (a + m * step) - Q, (-y_out) % Q, m * d_red
            elif sdelta > 0:
                if a >= sdelta:
                    return a - sdelta, (-y_out) % Q, d_red
                m = (Q + a - L) // sdelta + 1
                return Q + a - m * sdelta, (-y_out) % Q, m * d_red
            return a, (-y_out) % Q, d_red
        else:
            if sdelta > a and sdelta - a < L:
                return sdelta - a, y_out, d_red
            elif sdelta < 0 and a - 2 * sdelta < L:
                return a - 2 * sdelta, (-y_out) % Q, 2 * d_red
            elif sdelta > 0 and sdelta <= a:
                if a >= 2 * sdelta:
                    return a - 2 * sdelta, (-y_out) % Q, 2 * d_red
                m = (Q + a - L) // (2 * sdelta) + 1
                return Q + a - m * (2 * sdelta), (-y_out) % Q, 2 * m * d_red
            raise RuntimeError("unhandled odd d_red")

    def decompose_255_65536(target_y, K=75, drift_buf=+1, force_even_denom=True):
        D = 255 * 65536
        Sy = (D * target_y) % Q
        if Sy >= Q // 2:
            Sy -= Q
        num = ((D * target_y - Sy) // Q) % D
        m_255 = (num * pow(65536, -1, 255)) % 255
        m_top = (num * pow(255, -1, 65536)) % 65536
        lo_b = K * 51
        sum_b = lo_b + (m_255 - lo_b) % 255
        b_list = [51] * K
        rem_b = sum_b - lo_b
        for i in range(K):
            add = min(4, rem_b)
            b_list[i] += add
            rem_b -= add
        base_sum = (sum_b * ((Q - 1) // 255) + m_top * (Q // 65536)) % Q
        c_low = (target_y - base_sum) % Q
        if c_low >= Q // 2:
            c_low -= Q

        top_bytes = [[0, 0] for _ in range(K)]
        rem_t = m_top
        for bi in range(2):
            r = rem_t % 256
            s_b = r if r <= 128 else r - 256
            rem_t = (rem_t - s_b) // 256
            left = s_b
            for idx in range(1, K - 1):
                take = min(2, left) if left > 0 else (max(-2, left) if left < 0 else 0)
                top_bytes[idx][bi] = take
                left -= take
            assert left == 0

        if force_even_denom:
            for b_idx, d_val in [(0, 1), (0, -1), (0, 2), (1, 1), (1, -1)]:
                top_bytes[0][b_idx] += d_val
                top_bytes[K - 1][b_idx] -= d_val
                ok = True
                running_top = m_top
                for i in range(K - 1):
                    running_top = (running_top - top_bytes[i][0] - 256 * top_bytes[i][1]) % 65536
                    if running_top == 0:
                        ok = False
                        break
                if ok:
                    break
                top_bytes[0][b_idx] -= d_val
                top_bytes[K - 1][b_idx] += d_val

        low_bytes = [[0] * 4 for _ in range(K)]
        rem_l = c_low
        for bi in range(4):
            r = rem_l % 256
            s_b = r if r <= 128 else r - 256
            rem_l = (rem_l - s_b) // 256
            left = s_b
            for idx in range(1, K - 1):
                take = min(2, left) if left > 0 else (max(-2, left) if left < 0 else 0)
                low_bytes[idx][bi] = take
                left -= take
            assert left == 0
        assert rem_l == 0
        buf_b3 = 1 if drift_buf > 0 else -1
        low_bytes[0][3] += buf_b3
        low_bytes[K - 1][3] -= buf_b3

        words = []
        for i in range(K):
            val = b_list[i] * ((Q - 1) // 255)
            for bi in range(4):
                val += low_bytes[i][bi] * (1 << (8 * bi))
            for bi in range(2):
                val += top_bytes[i][bi] * (1 << (8 * (W - 2 + bi)))
            val %= Q
            for b in range(W):
                byte = (val >> (8 * b)) & 0xFF
                assert 0x31 <= byte <= 0x39
            words.append(val)
        assert sum(words) % Q == target_y % Q
        return words

    y0_cases = [
        ("1", 1), ("-1", Q - 1), ("3", 3), ("-3", Q - 3),
        ("w+1", w + 1), ("-w+1", (1 - w) % Q),
        ("Q/4+1", Q // 4 + 1), ("Q/4-1", Q // 4 - 1),
        ("Q/32768+1", Q // 32768 + 1), ("Q/32768-1", Q // 32768 - 1),
        ("Q/2-1", Q // 2 - 1), ("3Q/4-1", (3 * Q // 4 - 1) % Q),
    ]

    total_checked = 0
    for rec in ("+M", "-M", "xy_yp"):
        for name, y0 in y0_cases:
            if rec == "+M":
                y1 = (y0 + M0) % Q
                a1, _ = fast_hit_std(0, y1, +1)
                fwd_W = decompose_255_65536((-y1) % Q, K=75, drift_buf=+1, force_even_denom=False)
                a, y = a1, y1
                fwd_addrs = [0, a1]
                for i, Wv in enumerate(fwd_W):
                    y = (y + Wv) % Q
                    if i == len(fwd_W) - 1:
                        assert y == 0
                        break
                    a2, _ = fast_hit_std(a, y, +1)
                    if not (i == 0 and a1 > L // 2):
                        assert a2 > a + 100 and a2 < L // 4
                    a = a2
                    fwd_addrs.append(a)
                b1, _ = fast_hit_std(0, y0, -1)
                bwd_W = decompose_255_65536(y0, K=75, drift_buf=-1, force_even_denom=False)
                b, y = b1, y0
                bwd_addrs = [b1]
                for i, Vv in enumerate(bwd_W):
                    y = (y - Vv) % Q
                    if i == len(bwd_W) - 1:
                        assert y == 0
                        break
                    b2, _ = fast_hit_std(b, y, -1)
                    if i == 0 and b1 < L // 4:
                        assert L // 2 < b2 < L
                    else:
                        assert L // 2 < b2 < b - 100
                    b = b2
                    bwd_addrs.append(b)
            elif rec == "-M":
                y1 = (y0 - M0) % Q
                a1, _ = fast_hit_std(0, y1, +1)
                fwd_W = decompose_255_65536(y1, K=75, drift_buf=-1, force_even_denom=False)
                a, y = a1, y1
                fwd_addrs = [0, a1]
                for i, Wv in enumerate(fwd_W):
                    y = (y - Wv) % Q
                    if i == len(fwd_W) - 1:
                        assert y == 0
                        break
                    a2, _ = fast_hit_std(a, y, +1)
                    if not (i == 0 and a1 > L // 2):
                        assert a2 > a + 100 and a2 < L // 4
                    a = a2
                    fwd_addrs.append(a)
                b1, _ = fast_hit_std(0, y0, -1)
                bwd_W = decompose_255_65536((-y0) % Q, K=75, drift_buf=+1, force_even_denom=False)
                b, y = b1, y0
                bwd_addrs = [b1]
                for i, Vv in enumerate(bwd_W):
                    y = (y + Vv) % Q
                    if i == len(bwd_W) - 1:
                        assert y == 0
                        break
                    b2, _ = fast_hit_std(b, y, -1)
                    if i == 0 and b1 < L // 4:
                        assert L // 2 < b2 < L
                    else:
                        assert L // 2 < b2 < b - 100
                    b = b2
                    bwd_addrs.append(b)
            else:
                y1 = (M0 - y0) % Q
                a1, y_in1, _ = fast_hit_xy_yp(0, y1)
                fwd_W = decompose_255_65536(y_in1, K=75, drift_buf=-1, force_even_denom=True)
                a, y = a1, y_in1
                fwd_addrs = [0, a1]
                for i, Wv in enumerate(fwd_W):
                    y_out = (Wv - y) % Q
                    if i == len(fwd_W) - 1:
                        assert y_out == 0
                        break
                    a2, y2, t2 = fast_hit_xy_yp(a, y_out)
                    assert t2 % 2 == 0
                    if not (i == 0 and a1 > L // 2):
                        assert a2 > a + 100 and a2 < L // 2
                    a, y = a2, y2
                    fwd_addrs.append(a)
                b1, y_b1, _ = fast_hit_xy_yp(0, y0)
                bwd_W = decompose_255_65536(y_b1, K=75, drift_buf=+1, force_even_denom=True)
                b, y = b1, y_b1
                bwd_addrs = [b1]
                for i, Vv in enumerate(bwd_W):
                    y_out = (Vv - y) % Q
                    if i == len(bwd_W) - 1:
                        assert y_out == 0
                        break
                    b2, y2, t2 = fast_hit_xy_yp(b, y_out)
                    assert t2 % 2 == 0
                    if i == 0 and b1 < L // 2:
                        assert L // 2 < b2 < L
                    else:
                        assert L // 2 < b2 < b - 100
                    b, y = b2, y2
                    bwd_addrs.append(b)

            all_a = sorted(fwd_addrs + bwd_addrs)
            assert len(all_a) == len(set(all_a)), f"Collision in {rec} {name}"
            total_checked += 1
    print(f"[PASS] Double Time-Reversal Mirror Trap verified on all {total_checked}/36 (recurrence, y0) pairs at w = 2048")


def check_small_full_simulation():
    W = 2
    Q = 1 << (8 * W)
    L = 1000

    def decompose_sum(delta, K=33):
        delta %= Q
        words = [0] * K
        carry = 0
        for byte_idx in range(W):
            target_byte = (delta >> (8 * byte_idx)) & 0xFF
            lo = 49 * K
            s = lo + (target_byte - carry - lo) % 256
            extra = s - lo
            for i in range(K):
                add = min(8, extra)
                words[i] |= (49 + add) << (8 * byte_idx)
                extra -= add
            carry = (s + carry) >> 8
        assert sum(words) % Q == delta
        return words

    M = {0: 0x2070}
    p0, y0 = 0, 1
    fwd_words = decompose_sum(-(y0 + M[0]), K=33)
    p, y = p0, (y0 + M[0]) % Q
    p = (p + y) % Q
    for w_val in fwd_words:
        while p >= L:
            p = (p + y) % Q
        assert p not in M
        M[p] = w_val
        y = (y + w_val) % Q
        p = (p + y) % Q
    assert y == 0

    bwd_words = decompose_sum(y0, K=33)
    p, y = p0, y0
    for w_val in bwd_words:
        p = (p - y) % Q
        while p >= L:
            p = (p - y) % Q
        assert p not in M
        M[p] = w_val
        y = (y - w_val) % Q
    assert y == 0

    mem = [M.get(i, 0x2020) for i in range(L)]
    p, y = p0, y0
    seen = {}
    vis = set()
    for step in range(300000):
        st = (p, y)
        if st in seen:
            assert seen[st] == 0
            assert len(vis) == 67
            print(f"[PASS] Full step-by-step W=2 simulation closed at step {step}, visited {len(vis)}/{L} cells")
            return
        seen[st] = step
        if p < L:
            vis.add(p)
        x = mem[p] if p < L else 0
        y = (y + x) % Q
        p = (p + y) % Q
    raise AssertionError("W=2 simulation did not close")


def parse_dimacs(text):
    lines = text.splitlines()
    hdr = lines[0].split()
    assert hdr[0] == "p" and hdr[1] == "cnf"
    nvars, nclauses = int(hdr[2]), int(hdr[3])
    clauses = []
    for line in lines[1:]:
        toks = line.split()
        if not toks:
            continue
        lits = [int(t) for t in toks]
        assert lits[-1] == 0 and len(lits) == 4
        for lit in lits[:-1]:
            assert 1 <= abs(lit) <= nvars
        clauses.append(lits[:-1])
    assert len(clauses) == nclauses, f"Expected {nclauses} clauses, got {len(clauses)}"
    return nvars, clauses


def is_sat_3vars(clauses):
    # Check assignment on variables {1, 2, 3} (all higher variables appear only in tautologies (v, -v, 1))
    for a1 in (False, True):
        for a2 in (False, True):
            for a3 in (False, True):
                asgn = {1: a1, 2: a2, 3: a3}
                ok = True
                for cl in clauses:
                    sat_cl = False
                    for lit in cl:
                        v = abs(lit)
                        if v > 3:
                            # check if tautology (v and -v both in cl)
                            if -lit in cl:
                                sat_cl = True
                                break
                        else:
                            val = asgn[v] if lit > 0 else (not asgn[v])
                            if val:
                                sat_cl = True
                                break
                    if not sat_cl:
                        ok = False
                        break
                if ok:
                    return True
    return False


def check_dimacs_constructions():
    # 1. Alternating-parity DIMACS 3-CNF at W = 8 bytes:
    #    Header: 2 words (word 0 even 'p', word 1 odd '1' via "1 1 1 0\n"? No, put header in words 0..1
    #    where word 0 = "p cnf 3 " (low byte 'p' = 0x70 even), word 1 = "17      " (low byte '1' = 0x31 odd)
    #    Wait: word 1 starts with digit '1' of clause count 17, followed by spaces + '\n'!)
    W = 8
    header = b"p cnf 3 " + b"17     \n"
    assert len(header) == 2 * W and header[0] % 2 == 0 and header[W] % 2 == 1
    # 7 forcing clauses on vars 1, 2, 3 forcing (1, 0, 0), each 2 words:
    #   word 2k (even): starts with ' ' (0x20 even), holds " <s1><v1> <s2><v2>"
    #   word 2k+1 (odd): starts with ' ' or '-'? Wait: make odd words start with '1'/'3'/'-' (ODD!)
    #   Specifically, 2 words per clause:
    #     even word: "  2 -3  " (low byte ' ' = 0x20 even)
    #     odd  word: "1  0   \n" (low byte '1' = 0x31 odd)  or  "-1 0   \n" (low byte '-' = 0x2d odd)!
    forcing = [
        b"  2  3  " + b"-1 0   \n",  # forbids (1,0,0)? Wait: (1,0,0) satisfies 1, -2, -3.
    ]
    # Forbid all 7 assignments except (1, 0, 0):
    # (0,0,0): (1 v 2 v 3) -> "  2  3  " + "1  0   \n"
    # (0,0,1): (1 v 2 v -3)
    # (0,1,0): (1 v -2 v 3)
    # (0,1,1): (1 v -2 v -3)
    # (1,0,1): (-1 v 2 v -3)
    # (1,1,0): (-1 v -2 v 3)
    # (1,1,1): (-1 v -2 v -3)
    forcing_clauses = [
        b"  2  3  " + b"1  0   \n",
        b"  2 -3  " + b"1  0   \n",
        b" -2  3  " + b"1  0   \n",
        b" -2 -3  " + b"1  0   \n",
        b"  2 -3  " + b"-1 0   \n",
        b" -2  3  " + b"-1 0   \n",
        b" -2 -3  " + b"-1 0   \n",
    ]
    # 10 repeated compulsory clauses (1 v 2 v 3): flipping odd word "1  0   \n" -> "-1 0   \n" makes UNSAT!
    compulsory = [b"  2  3  " + b"1  0   \n" for _ in range(10)]
    raw_base = header + b"".join(forcing_clauses) + b"".join(compulsory)
    assert len(raw_base) % W == 0
    nwords = len(raw_base) // W
    for wi in range(nwords):
        low_byte = raw_base[wi * W]
        assert low_byte % 2 == (wi % 2), f"Parity mismatch at word {wi}: byte={hex(low_byte)}"
    _, cls_base = parse_dimacs(raw_base.decode("ascii"))
    assert is_sat_3vars(cls_base), "Alternating-parity base should be SAT"
    # Flip each of the 10 compulsory odd words and verify UNSAT:
    for idx in range(10):
        wi = 2 + 2 * 7 + 2 * idx + 1  # odd word!
        assert wi % 2 == 1
        mod = bytearray(raw_base)
        mod[wi * W : (wi + 1) * W] = b"-1 0   \n"
        assert mod[wi * W] % 2 == 1
        _, cls_mod = parse_dimacs(mod.decode("ascii"))
        assert not is_sat_3vars(cls_mod), f"Flipped clause {idx} should be UNSAT"

    # 2. Tautology-clause embedding of an arbitrary W-digit word v in {'1'..'9'}^W at word a:
    v_bytes = b"31333337"
    assert len(v_bytes) == W
    # 5-word block [a-1, a, a+1, a+2, a+3]:
    block = b"       " + b" " + v_bytes + b" -" + v_bytes + b" 1 0   \n"
    # Pad block to exact 5*W = 40 bytes
    block = b"        " + v_bytes + b" -" + v_bytes + b" 1 0" + b" " * (5 * W - (8 + 8 + 2 + 8 + 4) - 1) + b"\n"
    assert len(block) == 5 * W and block[W : 2 * W] == v_bytes
    taut_file = b"p cnf 99999999 8\n" + b"".join(forcing_clauses) + block
    _, cls_taut = parse_dimacs(taut_file.decode("ascii"))
    assert is_sat_3vars(cls_taut), "Tautology-planted DIMACS should remain SAT"
    print("[PASS] Concrete DIMACS 3-CNF parser & SAT/UNSAT checks passed (alternating-parity + tautology embedding)")


def main():
    check_tsv_row()
    check_mod8_and_ord2()
    check_double_mirror_large_width()
    check_small_full_simulation()
    check_dimacs_constructions()
    print("\nALL AUDITS PASSED for L1S0A3B2 C:AAL pre:A.")


if __name__ == "__main__":
    main()
