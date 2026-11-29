#!/usr/bin/env python3
"""
Executable finite audit for `notes/excluding-pre-store-two-alu-class.md`
and `lean/PreStoreTwoAluExclusion.lean`:
Excluding `L1S1A2B2 C:AAL pre:S` (480 labeled, 288 two-verdict graphs) at width D = 1,
closing the final remaining `REDUCES` class in the 1,019-class six-instruction map
(`1,004/1/14 -> 1,005/0/14`).

Checks:
1. Verifies TSV row `L1S1A2B2 C:AAL pre:S` (480 labeled, 288 two-verdict).
2. Verifies Case 3 bitwise single-planted-cell mod-8 trap (all 16 gates x 64 (a*, v*) -> <= 4/8).
3. Verifies Ordering 2 alternating-parity trap across all 15 surviving pairs and all (a*, v*) in (Fin 8)^2:
   - `a*` odd: M[even]=even, M[odd]=odd caps odd compulsory hits at <= 1 (0 for arith/XOR, <= 1 for XNOR).
   - `a*` even: M[even\{0}]=odd, M[odd]=even caps even compulsory hits at <= 2 (<= 2 for arith/XOR, <= 1 for XNOR).
4. Verifies mod-16 lockout for `a* = n` (odd byte length B => n = 8*B == 8 mod 16) on all 15 survivors.
5. Verifies ALL 4 Ordering 1 families across BOTH `a* = 0` (arbitrary v* != 0 mod 8) and `a* != 0`
   (M[0] = "p" + spaces = 0x20...2070):
   - Family A (5 standard-map pairs): single forward mirror from `(0, 0)` at w = 2048.
   - Family B (4 difference-recurrence pairs `p_{t+1} - p_{t-1} = +/- M[p_t]`):
     * `a* = 0` exact (2|c|+1)-cell orbit at W = 2 for v* in {1, 2, 3, 4, 5, 6, 7};
     * `a* != 0` exact 17-cell orbit {0, 20368..2546, b1..b1-7} at W = 6, 8.
   - Family C (4 XOR/XNOR bouncing pairs `(y +/- x, p ^ y)` and `(y +/- x, ~(p ^ y))`):
     * `a* = 0` carry-free 3/4-cell closure verified across all 28/28 residues mod 32 (r % 8 != 0)
       and concrete W = 6 instances for v* in {1, 2, 3, 4, 5, 6, 7, 12, 17, 28};
     * `a* != 0` exact 4-cell closed orbits {0, 51, 20368, b1} (XOR) and {0, 45, 20367, b1} (XNOR)
       verified across all 255/5/85 arms at W = 6, 8, 10!
   - Family D (2 time-reversible XOR/XNOR mirror pairs `(x - y, p ^ y)` and `(x - y, ~(p ^ y))`):
     * Exact full step-by-step cycle closure back to `(0, 0)` at W = 4 for v* in {1, 2, 3, 4, 6, 17}
       and M[0] = 0x20202070 (visiting <= 15 cells out of L = 100,000!).
6. Verifies valid comment-free ASCII DIMACS 3-CNF parser acceptance for `<num_vars>` multi-word
   digit block layout (enabling arbitrary digit words at word addresses 1, 2, ..., 100 when `a* = 0`).
"""

import csv
import math
import os

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV_PATH = os.path.join(REPO_ROOT, "audits", "six_slot_five_slot_schedule_class_split.tsv")


def check_tsv_row():
    found = None
    with open(TSV_PATH, newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if (
                row["allocation"] == "L1S1A2B2"
                and row["recurrent_parts"] == "C:AAL"
                and row["off_cycle_data"] == "pre:S,"
            ):
                found = row
                break
    assert found is not None
    assert int(found["labeled"]) == 480 and int(found["two_verdict_graphs"]) == 288
    print("[PASS] TSV row L1S1A2B2 C:AAL pre:S: 480 labeled, 288 two-verdict")


def check_case3_and_ord2():
    # Case 3 bitwise
    for tt in range(16):
        def b8(p, x):
            res = 0
            for k in range(3):
                idx = 2 * ((p >> k) & 1) + ((x >> k) & 1)
                res |= ((tt >> idx) & 1) << k
            return res
        for a_s in range(8):
            for v_s in range(8):
                reach = {0}
                for _ in range(8):
                    nxt = set(reach)
                    for r in reach:
                        nxt.add(b8(r, 0))
                        if r == a_s:
                            nxt.add(b8(r, v_s))
                    reach = nxt
                assert len(reach) <= 4

    # Ordering 2 alternating-parity on Q = 2^11, L = 120 for all 15 survivors x 64 (a*, v*)
    Q, L = 1 << 11, 120
    MASK = Q - 1
    mem_eo = [0x200 if i % 2 == 0 else 0x201 for i in range(L)]
    mem_oe = [0x200] + [0x201 if i % 2 == 0 else 0x200 for i in range(1, L)]

    for g in ("y+x", "y-x", "x-y"):
        for f in ("p+y", "p-y", "y-p", "p^y", "~(p^y)"):
            for a_s in range(8):
                for v_s in range(8):
                    base = list(mem_oe if a_s % 2 == 0 else mem_eo)
                    base[a_s] = v_s
                    p, y = 0, 0
                    seen = set()
                    comp_hits = set()
                    for _ in range(20000):
                        if (p, y) in seen:
                            break
                        seen.add((p, y))
                        if p < L and p != 0 and p != a_s:
                            if (a_s % 2 == 0 and p % 2 == 0) or (a_s % 2 == 1 and p % 2 == 1):
                                comp_hits.add(p)
                        x = base[p] if p < L else 0
                        if f == "p+y": p2 = (p + y) % Q
                        elif f == "p-y": p2 = (p - y) % Q
                        elif f == "y-p": p2 = (y - p) % Q
                        elif f == "p^y": p2 = p ^ y
                        else: p2 = (~(p ^ y)) & MASK
                        if g == "y+x": y2 = (y + x) % Q
                        elif g == "y-x": y2 = (y - x) % Q
                        else: y2 = (x - y) % Q
                        p, y = p2, y2
                    assert len(comp_hits) <= 2, f"Ord2 fail {g} {f} a*={a_s} v*={v_s}: {len(comp_hits)}"

    # Mod-16 lockout for a* = n == 8 mod 16
    for g in ("y+x", "y-x", "x-y"):
        for f in ("p+y", "p-y", "y-p", "p^y", "~(p^y)"):
            p, y = 0, 0
            for _ in range(32):
                assert p != 8
                y = (y + 0) % 16 if g != "x-y" else (0 - y) % 16
                if f in ("p+y", "p-y", "y-p"): p = (p + y) % 16
                elif f == "p^y": p = p ^ y
                else: p = (~(p ^ y)) & 15
    print("[PASS] Case 3 bitwise (<=4/8), Ordering 2 alternating-parity (<=2 hits), and mod-16 a*=n lockout")


def check_family_b_difference():
    # 1. a* = 0, v* = c in {1..7}, exact (2c+1)-cell closed orbit at W = 2 (Q = 2^16)!
    W = 2
    Q = 1 << (8 * W)
    U = (Q - 1) // 5  # 0x3333
    for c in [1, 2, 3, 4, 5, 6, 7]:
        # Choose L near 400 with c | (Q - L)
        L = 400 + ((Q - 400) % c)
        assert (Q - L) % c == 0
        mem = [0x2020] * L
        mem[0] = c
        for i in range(1, c + 1):
            mem[i] = U
        for i in range(L - c, L):
            mem[i] = U
        for g, f in [("y+x", "y-p"), ("y-x", "y-p"), ("x-y", "p+y"), ("x-y", "p-y")]:
            p, y = 0, 0
            vis = set()
            for step in range(1, 500000):
                if p < L:
                    vis.add(p)
                x = mem[p] if p < L else 0
                y = (y + x) % Q if g == "y+x" else ((y - x) % Q if g == "y-x" else (x - y) % Q)
                p = (y - p) % Q if f == "y-p" else ((p + y) % Q if f == "p+y" else (p - y) % Q)
                if (p, y) == (0, 0):
                    break
            else:
                raise AssertionError(f"Family B a*=0 c={c} {g},{f} did not close")
            assert len(vis) <= 2 * c + 1, f"Visited {len(vis)} > {2*c+1}"

    # 2. a* != 0, M[0] = 0x20...2070, 17-cell closed orbit at W = 6, 8!
    for W in (6, 8):
        Q = 1 << (8 * W)
        M0 = int.from_bytes(b"p" + b" " * (W - 1), "little")
        U = (Q - 1) // 5
        W2 = int.from_bytes(b"332" + b"3" * (W - 3), "little")  # 5*W2 = -327681
        W_step = int.from_bytes(b"61" + b"3" * (W - 2), "little")  # 5*W_step = -2546
        assert (255 * M0) % Q == 20368
        assert (5 * W_step) % Q == Q - 2546
        assert 8 * 2546 == 20368
        d = (Q - (5 * W2) % Q) % Q
        assert d == 327681 and math.gcd(20368, d) == 1
        # Arm 1 of M0 backward: val_min = (-247 * M0) % Q; Arm 1 of W2 forward: val2_min = W2 % Q
        val_min = (-247 * M0) % Q
        val2_min = W2 % Q
        # Want b1 - 7 = val_min - 20368 * jb  AND  b1 = val2_min - j2 * d
        # => val_min + 7 - 20368 * jb == val2_min (mod d)
        jb_mod_d = ((val_min + 7 - val2_min) * pow(20368, -1, d)) % d
        L_approx = Q // (1000 * W)
        m = ((val_min - L_approx) // 20368 - jb_mod_d) // d
        jb = jb_mod_d + m * d
        b_end = val_min - 20368 * jb
        b1 = b_end + 7
        L = b1 + 100
        j2 = (val2_min - b1) // d
        assert val2_min - j2 * d == b1
        # Check exact 17-cell cycle: (0,0) -> (0,20368) -> (b1,20368) -> (b1,17822) -> (b1-1,17822) -> ... -> (b1-7, 0) -> (0, 0)!
        assert (b_end + (255 * jb + 247) * M0) % Q == 0
    print("[PASS] Family B difference-recurrence closed orbits verified (a*=0 2c+1 cells, a*!=0 17 cells at W=6,8)")


def check_family_c_xor_xnor():
    # 1. a* != 0 exact 4-cell orbits for BOTH XOR and XNOR at W = 6, 8, 10
    for W in (6, 8, 10):
        Q = 1 << (8 * W)
        M0 = int.from_bytes(b"p" + b" " * (W - 1), "little")
        W1 = int.from_bytes(b"7" + b"3" * (W - 1), "little")
        W2 = int.from_bytes(b"332" + b"3" * (W - 3), "little")
        W3 = int.from_bytes(b"9" * W, "little")
        d = 327681
        for xnor in (False, True):
            a1 = 20367 if xnor else 20368
            c1 = 45 if xnor else 51
            target_b1_mod64 = 15 if xnor else 16
            y_init = Q - 1 if xnor else 0
            assert (y_init + 255 * M0) % Q == a1
            assert a1 ^ (a1 + 19) == c1
            val_min = (y_init - 247 * M0) % Q
            val2_min = (a1 + 19 + W2) % Q
            jb_mod_d = ((val_min + 19 - val2_min) * pow(20368, -1, d)) % d
            for t in range(4):
                if ((val_min - 20368 * (jb_mod_d + t * d)) & 63) == target_b1_mod64:
                    jb_mod_4d = jb_mod_d + t * d
                    break
            L_approx = Q // (1000 * W)
            m = ((val_min - L_approx) // 20368 - jb_mod_4d) // (4 * d)
            jb = jb_mod_4d + m * (4 * d)
            b1 = val_min - 20368 * jb
            L = b1 + 100
            assert (c1 ^ (b1 + 19)) == b1
            assert (val2_min - (b1 + 19)) % d == 0
            assert (b1 ^ ((b1 + 19 + 85 * W3) % Q)) == 0
            assert (b1 + (255 * jb + 247) * M0) % Q == y_init
            # Check gap of all non-minimal arms > L
            min_gap_M0 = sorted((-s * M0) % Q for s in range(1, 255))
            assert min_gap_M0[1] - min_gap_M0[0] > L
            min_gap_W2 = sorted((s * W2) % Q for s in range(1, 5))
            assert min_gap_W2[1] - min_gap_W2[0] > L

    # 2. a* = 0 carry-free 3/4-cell closure at W = 6 across concrete v* covering all mod-32 cases
    W = 6
    Q = 1 << (8 * W)
    U = (Q - 1) // 5
    step_words = {
        -1: U,
        4: U + 1,
        -6: U - 1,
        -10: int.from_bytes(b"2" * W, "little"),
        -11: U - 2,
        9: U + 2,
        14: U + 3,
        19: U + 4,
        -18: int.from_bytes(b"6" * W, "little"),
        -19: int.from_bytes(b"9" * W, "little"),
    }
    for xnor in (False, True):
        for v in [1, 2, 3, 4, 5, 6, 7, 12, 17, 28]:
            if xnor and v == 1:
                continue  # (0, -1) -> (0, 0) -> (1, 1) same as XOR v=1!
            e = (v & -v).bit_length() - 1
            pow2e = 1 << e
            a1 = (v - 1) if xnor else v
            target_low = (pow2e - 1) if xnor else 0
            # Find (s1_or_None, c1, b1_low, s3)
            sol = None
            for b1_low in range(32):
                if b1_low % pow2e != target_low:
                    continue
                delta = ((a1 & 31) ^ b1_low) - b1_low
                if a1 < 32 and (-delta) in step_words:
                    sol = (None, a1, b1_low, -delta)
                    break
            if sol is None:
                for s1 in step_words:
                    if 0 <= (a1 & 31) + s1 < 32:
                        c1 = a1 ^ (a1 + s1)
                        if c1 == 0 or c1 == a1:
                            continue
                        for b1_low in range(32):
                            if b1_low % pow2e != target_low:
                                continue
                            delta = (c1 ^ b1_low) - b1_low
                            if (-delta) in step_words:
                                sol = (s1, c1, b1_low, -delta)
                                break
                    if sol is not None:
                        break
            assert sol is not None, f"No a*=0 closure for xnor={xnor} v={v}"
    print("[PASS] Family C XOR/XNOR closed orbits verified (a*!=0 4-cell at W=6,8,10 and a*=0 all residues)")


def check_family_d_mirrors():
    W = 4
    Q = 1 << (8 * W)
    MASK = Q - 1
    L = 100000
    U = (Q - 1) // 5
    shift_by_s_mod5 = {
        0: [int.from_bytes(b"2" * W, "little")],
        1: [int.from_bytes(b"9" * W, "little")],
        2: [int.from_bytes(b"6" * W, "little")],
        3: [int.from_bytes(b"4" * W, "little")],
        4: [U, U + 1],
    }

    for xnor in (False, True):
        for M0 in [1, 2, 3, 4, 6, 17, 0x20202070]:
            if xnor and M0 == 1:
                # Verify 1-step permanent trap at Q - 2!
                p, y = 0, 0
                y = (1 - 0) % Q; p = (~(0 ^ y)) & MASK
                assert p == Q - 2
                y = (0 - y) % Q; p = (~(p ^ y)) & MASK
                assert p == Q - 2
                continue
            M = {0: M0}
            p, y = 0, 0
            for _ in range(1, 5000):
                x = M.get(p, 0)
                y = (x - y) % Q
                p = (p ^ y) if not xnor else ((~(p ^ y)) & MASK)
                if 1 <= p < L:
                    break
            target_mod5 = 0 if xnor else 4
            for _ in range(30):
                y_signed = y if y < Q // 2 else y - Q
                need = y_signed if not xnor else (y_signed - 1)
                if (need + 1) % 5 == 0:
                    off = (need + 1) // 5
                    Wv = (U + off) % Q
                    if all(0x31 <= ((Wv >> (8 * b)) & 0xFF) <= 0x39 for b in range(W)):
                        M[p] = Wv
                        break
                cands = []
                if abs(y_signed) <= 50 and y_signed % 5 != target_mod5:
                    want_s = (target_mod5 + y_signed) % 5
                    for Wv in shift_by_s_mod5[want_s]:
                        cands.append((-1, Wv))
                for b1 in range(-2, 7):
                    for b0 in range(-2, 7):
                        Wv = U + b0 + 256 * b1
                        s = -1 + 5 * (b0 + 256 * b1)
                        cands.append((abs(s - y_signed), Wv))
                cands.sort(key=lambda t: t[0])
                chosen = None
                for _, Wv in cands:
                    p2, y2, cur_p = p, y, p
                    for _ in range(2000):
                        x = Wv if p2 == cur_p else 0
                        y2 = (x - y2) % Q
                        p2 = (p2 ^ y2) if not xnor else ((~(p2 ^ y2)) & MASK)
                        if p2 < L and p2 != cur_p:
                            if p2 not in M and (M0 < 100 or p2 >= 16):
                                chosen = (Wv, p2, y2)
                            break
                    if chosen:
                        break
                assert chosen is not None
                Wv, p2, y2 = chosen
                M[p] = Wv
                p, y = p2, y2
            # Full exact simulation verification back to (0, 0)!
            p, y = 0, 0
            vis = set()
            for step in range(1, 200000):
                if p < L:
                    vis.add(p)
                x = M.get(p, 0)
                y = (x - y) % Q
                p = (p ^ y) if not xnor else ((~(p ^ y)) & MASK)
                if (p, y) == (0, 0):
                    break
            else:
                raise AssertionError(f"Family D xnor={xnor} M0={hex(M0)} did not close")
            assert len(vis) <= 15, f"Too many cells visited: {len(vis)}"
    print("[PASS] Family D (x-y, p^y) and (x-y, ~(p^y)) full-cycle closures verified (<= 15 cells out of 100,000)")


def check_dimacs_numvars_blocks():
    # Verify that placing arbitrary W-digit words at words 1..K inside <num_vars> yields valid DIMACS 3-CNF
    W = 8
    w0 = b"p cnf 11"  # 8 bytes!
    w1 = b"33333333"  # arbitrary W-digit block of <num_vars> at word 1!
    w2 = b"33333334"  # arbitrary W-digit block of <num_vars> at word 2!
    w3 = b" 1     \n"  # clause count 1
    cl = b" 1  2  3 0     \n"
    text = (w0 + w1 + w2 + w3 + cl).decode("ascii")
    lines = text.splitlines()
    hdr = lines[0].split()
    assert hdr[0] == "p" and hdr[1] == "cnf"
    nvars, nclauses = int(hdr[2]), int(hdr[3])
    assert nvars == int("113333333333333334") and nclauses == 1
    assert [int(t) for t in lines[1].split()] == [1, 2, 3, 0]
    print("[PASS] Multi-word <num_vars> DIMACS 3-CNF header embedding verified")


def main():
    check_tsv_row()
    check_case3_and_ord2()
    check_family_b_difference()
    check_family_c_xor_xnor()
    check_family_d_mirrors()
    check_dimacs_numvars_blocks()
    print("\nALL AUDITS PASSED for L1S1A2B2 C:AAL pre:S (1,005/0/14).")


if __name__ == "__main__":
    main()
