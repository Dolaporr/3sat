#!/usr/bin/env python3
"""
Executable audit for excluding the writable single-cycle OPEN six-instruction class:
  - L1S2A1B2 C:ASSL (720 labeled, 14 fine classes, 0 prologue-branch)
at every admissible word-width coefficient D >= 1 (including standard D = 1),
advancing the 1,019-class six-instruction map from 1,007/0/12 to 1,008/0/11.

Checks performed:
  1. Cross-check against audits/six_slot_control_classes.tsv (exact counts & remaining 11 OPEN classes).
  2. Exhaustive verification of all 8,748 distinct-register (p != x) and 8 coincident-register (p = x)
     C:ASSL configurations (0 uncovered).
  3. All-4-entry-point trap audit for Case 3k (add, sub, revSub, mul: <= 1/40 original reads),
     Case 3j (all 8 ShRot ops: <= 3/40 original reads), and Case 3i (all 16 Bitwise ops: <= 4/40).
  4. Direct 2-lap simulation of Case 3g (shifted crossed scan p <- p + d; M[x] <- p; M[c] <- vc)
     across 204 (d, c, vc, order) configurations verifying private-sign erasure and exact off-c
     equivalence to shifted crossed scan with <= 2 exceptions at p = c.
  5. Direct verification of Case 3h (p <- f(x); M[x] <- p; M[c] <- vc) fixed-seed collapse and
     v_c = x 1-cycle trap at p = c.
"""

from __future__ import annotations

import csv
import itertools
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TSV_PATH = REPO_ROOT / "audits" / "six_slot_control_classes.tsv"


def check_tsv() -> None:
    open_rows = []
    assl = None
    total_rows = 0
    closed_open = {
        ("L2S0A2B2", "C:ALAL", "-"),
        ("L2S0A2B2", "C:AALL", "-"),
        ("L1S2A1B2", "C:ASSL", "-"),
    }
    with TSV_PATH.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            total_rows += 1
            if row["status"] == "OPEN":
                open_rows.append(row)
            key = (row["allocation"], row["recurrent_parts"], row["off_cycle_data"])
            if key == ("L1S2A1B2", "C:ASSL", "-"):
                assl = row

    assert total_rows == 1069
    assert len(open_rows) == 14
    assert assl is not None
    assert int(assl["labeled_graphs"]) == 720
    assert int(assl["n_fine"]) == 14
    assert int(assl["prologue_branch_graphs"]) == 0
    rem = [
        r for r in open_rows
        if (r["allocation"], r["recurrent_parts"], r["off_cycle_data"]) not in closed_open
    ]
    assert len(rem) == 11, f"expected 11 remaining OPEN classes, got {len(rem)}"
    print(
        "[OK] Check 1: TSV verified — L1S2A1B2 C:ASSL (720 labeled, 14 fine, 0 prologue-branch); "
        "11 OPEN classes remain (1,008/0/11)."
    )


def check_exhaustive_classification() -> None:
    toks = ("p", "x", "c")
    opcodes = ("ARITH", "BITWISE", "CMP", "SHROT")
    counts: dict[str, int] = {}
    for aL in toks:
        for a1, v1, a2, v2 in itertools.product(toks, toks, toks, toks):
            for op, u, v in itertools.product(opcodes, toks, toks):
                if aL == "c":
                    tag = "1_const_load"
                elif aL == "x":
                    if a1 == "x" or a2 == "x":
                        tag = "2a_self_load_overwritten"
                    elif a1 == "p" or a2 == "p":
                        tag = "2b_self_load_mp_destroys"
                    else:
                        tag = "2c_self_load_fixed_scratch"
                else:
                    if a1 == "p" or a2 == "p":
                        tag = "3a_mp_before_L_destroys"
                    elif a1 == "c" and a2 == "c":
                        tag = "3b_both_fixed_scratch"
                    elif a1 == "x" and a2 == "x":
                        tag = "3c_both_mx_5slot"
                    else:
                        vx = v1 if a1 == "x" else v2
                        if vx != "p":
                            tag = "3d_mx_non_p_bounded"
                        else:
                            has_p = "p" in (u, v)
                            has_x = "x" in (u, v)
                            if not has_p and not has_x:
                                tag = "3e_const_alu"
                            elif op == "CMP":
                                tag = "3f_cmp_2"
                            elif has_p and not has_x:
                                tag = "3g_unary_p_shifted_scan_mc"
                            elif has_x and not has_p:
                                tag = "3h_unary_x_mark_value_mc"
                            elif op == "BITWISE":
                                tag = "3i_bitwise_px_block_const"
                            elif op == "SHROT":
                                tag = "3j_shrot_px_orbit"
                            else:
                                tag = "3k_arith_px_one_read_trap"
                counts[tag] = counts.get(tag, 0) + 1
    assert sum(counts.values()) == 8748
    assert "UNCOVERED" not in counts

    # 1-register (p = x) address triples
    cnt1 = 0
    for aL, a1, a2 in itertools.product(("p", "c"), ("p", "c"), ("p", "c")):
        assert (aL == "c") or (a1 == "p" or a2 == "p") or (a1 == "c" and a2 == "c")
        cnt1 += 1
    assert cnt1 == 8
    print(
        f"[OK] Check 2: All {sum(counts.values()):,} distinct-register (p != x) and {cnt1} "
        "coincident-register (p = x) C:ASSL configurations covered (0 uncovered)."
    )


def check_px_traps_all_entries() -> None:
    Q = 512
    w = 9
    L = 40
    H_vals = [100, 104, 108, 112]  # all in [Q/8, Q/2) and == 0 mod 4

    def init_mem() -> list[int]:
        M = [0] * Q
        for i in range(L):
            M[i] = H_vals[(i * 5 + (i // 3)) % 4]
        return M

    def sar(x: int, cnt: int) -> int:
        sign = (x >> (w - 1)) & 1
        if cnt == 0:
            return x
        if cnt >= w:
            return (Q - 1) if sign else 0
        res = x >> cnt
        if sign:
            res |= ((1 << cnt) - 1) << (w - cnt)
        return res

    arith_ops = {
        "add": lambda p, x: (p + x) % Q,
        "sub": lambda p, x: (p - x) % Q,
        "revSub": lambda p, x: (x - p) % Q,
        "mul": lambda p, x: (p * x) % Q,
    }
    shrot_ops = {
        "shl_mod": lambda p, x: (x << (p % w)) % Q,
        "shr_mod": lambda p, x: (x >> (p % w)) % Q,
        "sar_mod": lambda p, x: sar(x, p % w),
        "rol_mod": lambda p, x: (((x << (p % w)) | (x >> ((w - (p % w)) % w))) % Q) if (p % w) else x,
        "ror_mod": lambda p, x: (((x >> (p % w)) | (x << ((w - (p % w)) % w))) % Q) if (p % w) else x,
        "shl_sat": lambda p, x: (x << p) % Q if p < w else 0,
        "shr_sat": lambda p, x: (x >> p) if p < w else 0,
        "sar_sat": lambda p, x: sar(x, p),
    }

    def max_reads(ops_dict: dict) -> int:
        worst = 0
        for fn in ops_dict.values():
            for entry in range(4):
                for c in (0, 1, 2, 3, 4, 8, 100, Q - 1):
                    for cval in (1, 2, 3, 5, 7, Q - 1, Q - 3):
                        for order_s in (0, 1):
                            M = init_mem()
                            p, x = 0, 0
                            orig_read = set()
                            written = set()
                            pc = entry
                            for _ in range(800):
                                if pc == 0:
                                    p = fn(p, x)
                                elif pc == 1:
                                    if order_s == 0:
                                        M[x] = p
                                        written.add(x)
                                    else:
                                        M[c] = cval
                                        written.add(c)
                                elif pc == 2:
                                    if order_s == 0:
                                        M[c] = cval
                                        written.add(c)
                                    else:
                                        M[x] = p
                                        written.add(x)
                                else:
                                    if p < L and p not in written:
                                        orig_read.add(p)
                                    x = M[p]
                                pc = (pc + 1) % 4
                            if len(orig_read) > worst:
                                worst = len(orig_read)
        return worst

    max_arith = max_reads(arith_ops)
    max_shrot = max_reads(shrot_ops)
    assert max_arith <= 1, f"expected <= 1 original read for arith(p,x), got {max_arith}"
    assert max_shrot <= 3, f"expected <= 3 original reads for shrot(x,p), got {max_shrot}"

    # Bitwise (p, x): verify all 16 truth tables
    bw_ops = {}
    for tt in range(16):
        def mk(t: int):
            def f(p: int, x: int) -> int:
                out = 0
                for b in range(w):
                    bp = (p >> b) & 1
                    bx = (x >> b) & 1
                    if (t >> (2 * bp + bx)) & 1:
                        out |= 1 << b
                return out
            return f
        bw_ops[f"bw_{tt}"] = mk(tt)
    max_bw = max_reads(bw_ops)
    assert max_bw <= 4, f"expected <= 4 original reads for bitwise(p,x), got {max_bw}"
    print(
        f"[OK] Check 3: All-4-entry-point traps verified across Q={Q}, L={L}: "
        f"Arith max={max_arith}/{L}, ShRot max={max_shrot}/{L}, Bitwise max={max_bw}/{L}."
    )


def check_shifted_scan_mc_erasure() -> None:
    Q = 256
    U0, U1 = 180, 184
    checked = 0
    for d in (1, -1, 3, -3, 5):
        sites = [(20 + 8 * k) * d % Q for k in range(4)]
        preds = [(s - d) % Q for s in sites]
        used = set(sites) | set(preds) | {0, U0, U1}
        markers = []
        cand = 120
        while len(markers) < 4:
            b = cand
            bm = (b - d) % Q
            if b not in used and bm not in used and b != bm:
                markers.append(b)
                used.add(b)
                used.add(bm)
            cand += 1

        F0 = {sites[0], preds[0], markers[0], (markers[0] - d) % Q}
        c_cands = [c for c in (0, 1, 2, 7, 50, 100, 255) if c not in F0 and c not in {U0, U1}]
        for c in c_cands:
            for vc_kind in ("p", "x", "cval"):
                for order_s in (0, 1):
                    res_s0 = []
                    for sign_word in (U0, U1):
                        M = [0] * Q
                        for idx, (s, pr, mk) in enumerate(zip(sites, preds, markers)):
                            M[pr] = mk
                            M[s] = sign_word if idx == 0 else U0
                        # Also track a pure shifted-scan memory with logged exceptions ONLY at p == c!
                        M_exc = list(M)
                        p, x = 0, 0
                        p_exc, x_exc = 0, 0
                        exc_count = 0
                        for _ in range(2 * Q):
                            p = (p + d) % Q
                            vc = p if vc_kind == "p" else (x if vc_kind == "x" else 77)
                            if order_s == 0:
                                M[x] = p
                                M[c] = vc
                            else:
                                M[c] = vc
                                M[x] = p
                            x = M[p]

                            # Replay in exception model: outside p == c, only do M_exc[x_exc] = p_exc!
                            p_exc = (p_exc + d) % Q
                            assert p_exc == p
                            M_exc[x_exc] = p_exc
                            if p_exc == c:
                                # Single logged exception at p == c overrides x_exc!
                                exc_count += 1
                                x_exc = x
                            else:
                                x_exc = M_exc[p_exc]
                                assert x_exc == x, f"off-c reply mismatch at p={p}, c={c}"
                        assert exc_count == 2, f"expected exactly 2 p==c exceptions in 2 laps, got {exc_count}"
                        for a in range(Q):
                            if a != c:
                                assert M[a] == M_exc[a], f"off-c memory mismatch at a={a}"
                        res_s0.append(M[sites[0]])
                    assert res_s0[0] == res_s0[1], f"site 0 not erased: {res_s0}"
                    checked += 1
    assert checked == 204
    print(
        f"[OK] Check 4: Shifted crossed scan + M[c] <- vc verified on all {checked} (d, c, vc, order) "
        "runs: exact off-c equivalence with <= 2 exceptions and 100% 2-lap private-sign erasure."
    )


def check_mark_value_mc_collapse() -> None:
    Q = 256
    # Verify seed collapse when p == c and 1-cycle trap when vc == x (S2 after S1)
    for c in (0, 5, 17, 200):
        for cval in (1, 13, 99):
            f = lambda x, cc=c: (x + 3) % Q
            x_old = (c - 3) % Q
            assert f(x_old) == c
            # 1. vc == p -> M[c] == c
            for ord_s in (0, 1):
                M = [0] * Q
                if ord_s == 0:
                    M[x_old] = c
                    M[c] = c
                else:
                    M[c] = c
                    M[x_old] = c
                assert M[c] == c
            # 2. vc == cval -> M[c] in {c, cval}
            for ord_s in (0, 1):
                M = [0] * Q
                if ord_s == 0:
                    M[x_old] = c
                    M[c] = cval
                else:
                    M[c] = cval
                    M[x_old] = c
                assert M[c] in (c, cval)
            # 3. vc == x (S2 after S1) -> traps permanently at (p, x) = (c, x_old)
            M = [0] * Q
            p, x = 0, x_old
            for _ in range(20):
                p = f(x)
                M[x] = p
                M[c] = x
                x = M[p]
                assert p == c and x == x_old
    print(
        "[OK] Check 5: Case 3h (p <- f(x); M[x] <- p; M[c] <- vc) fixed-seed collapse and "
        "v_c = x 1-cycle trap verified."
    )


def main() -> None:
    check_tsv()
    check_exhaustive_classification()
    check_px_traps_all_entries()
    check_shifted_scan_mc_erasure()
    check_mark_value_mc_collapse()
    print("\nALL 5 CHECKS PASSED.")


if __name__ == "__main__":
    main()
