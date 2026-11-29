#!/usr/bin/env python3
"""
Executable audit for L1S2A1B2 {C:ALSS, C:ASLS} exhaustive classification,
2-word public flush lemma, and Langton's Ant barrier witness
(matching lean/OneLoadTwoStoreAlssAslsAnalysis.lean).
"""

from collections import Counter
from itertools import product

TOKS = ("p", "x", "c")
OPS = ("arith", "bitwise", "cmp", "shrot")


def classify_alss(aL, a1, v1, a2, v2, op, u, v):
    if aL == "c":
        return "constLoadAddr"
    if aL == "x":
        return "selfLoadClosed"
    if a1 == a2:
        return "deadStoreCollapse5Slot"
    if (a1 == "p" and v1 == "x") or (a2 == "p" and v2 == "x"):
        return "noopWriteback5Slot"
    if a1 == "c" or a2 == "c":
        return "fixedScratchPairClosed"
    hasP = (u == "p") or (v == "p")
    hasX = (u == "x") or (v == "x")
    if (not hasP and not hasX) or op == "cmp":
        return "constOrCmpAlu"
    if hasP and not hasX:
        return "dualStorePublicFlush"
    if hasP and hasX and op in ("bitwise", "shrot") and v1 != "c" and v2 != "c":
        return "dualStoreNonArithClosed"
    return "openDualStoreAdaptive"


def classify_asls(aL, a1, v1, a2, v2, op, u, v):
    if aL == "c":
        return "constLoadAddr"
    if aL == "x":
        return "selfLoadClosed"
    if a1 == "p":
        return "s1MpBeforeLDestroys"
    if a1 == "x" and a2 == "x":
        return "deadStoreCollapse5Slot"
    if a2 == "p" and v2 == "x":
        return "noopWriteback5Slot"
    if a1 == "c" or a2 == "c":
        return "fixedScratchPairClosed"
    hasP = (u == "p") or (v == "p")
    hasX = (u == "x") or (v == "x")
    if (not hasP and not hasX) or op == "cmp":
        return "constOrCmpAlu"
    if hasP and not hasX:
        return "dualStorePublicFlush"
    if hasP and hasX and op in ("bitwise", "shrot") and v1 != "c" and v2 != "c":
        return "dualStoreNonArithClosed"
    return "openDualStoreAdaptive"


def check1_exhaustive_17496():
    c_alss = Counter()
    c_asls = Counter()
    total = 0
    for aL, a1, v1, a2, v2, op, u, v in product(TOKS, TOKS, TOKS, TOKS, TOKS, OPS, TOKS, TOKS):
        total += 1
        c_alss[classify_alss(aL, a1, v1, a2, v2, op, u, v)] += 1
        c_asls[classify_asls(aL, a1, v1, a2, v2, op, u, v)] += 1
    assert total == 8748
    alss_open = c_alss["openDualStoreAdaptive"]
    asls_open = c_asls["openDualStoreAdaptive"]
    assert alss_open == 164 and asls_open == 82
    print(
        f"[OK] Check 1: All 8,748 C:ALSS ({8748 - alss_open}/8,748 = {(8748-alss_open)/87.48:.2f}% closed; "
        f"{alss_open} open) and all 8,748 C:ASLS ({8748 - asls_open}/8,748 = {(8748-asls_open)/87.48:.2f}% closed; "
        f"{asls_open} open) classified with 0 uncovered."
    )


def check2_public_flush_all_strides():
    Q, L = 256, 40
    h0, h1, w0, w1 = 100, 120, 140, 160
    for d in (1, 3, -1, -3):
        # Place s0, s1, f0, f1 on 4 consecutive stride-d steps strictly inside [1, L)
        # (matching dual_store_public_flush_identical literally step-for-step!)
        base_p = 12 if d > 0 else 27
        s0 = base_p
        s1 = base_p + d
        f0 = base_p + 2 * d
        f1 = base_p + 3 * d
        assert all(1 <= a < L for a in (s0, s1, f0, f1))
        for vp_mode in ("p", "c"):
            for vx_mode in ("p", "x", "c"):
                for store_order in ("mp_then_mx", "mx_then_mp"):
                    finals = {}
                    for b0 in (0, 1):
                        for b1 in (0, 1):
                            M = [0] * Q
                            M[0] = h0
                            for i in range(1, L):
                                M[i] = h1
                            M[s0] = w0 if b0 == 0 else w1
                            M[s1] = w0 if b1 == 0 else w1
                            M[f0] = w0
                            M[f1] = w1
                            p = 0
                            for step in range(4 * Q):
                                p = (p + d) % Q
                                x = M[p]
                                vp = p if vp_mode == "p" else 7
                                vx = p if vx_mode == "p" else (x if vx_mode == "x" else 11)
                                if store_order == "mp_then_mx":
                                    M[p] = vp
                                    M[x] = vx
                                else:
                                    M[x] = vx
                                    M[p] = vp
                            finals[(b0, b1)] = tuple(M)
                    assert len(set(finals.values())) == 1, f"Flush failed for d={d}, {vp_mode}, {vx_mode}, {store_order}"
    print(
        "[OK] Check 2: 2-word public flush erases ALL private dependence across 4 full laps for all "
        "48 combinations of d in {1,3,-1,-3}, v_p in {p,c}, v_x in {p,x,c}, and both store orders."
    )


def check3_langtons_ant_barrier():
    Q, L = 256, 32
    M = [0] * Q
    M[0] = 100
    for i in range(1, L):
        M[i] = 120
    p = 0
    visited = set()
    for _ in range(2000):
        visited.add(p)
        x = M[p]
        M[p] = p
        M[x] = 1
        p = (p + x) % Q
    assert len(visited) == Q
    print("[OK] Check 3: Langton's Ant 1-bit-tape barrier (`M[p]<-p; M[x]<-1; p<-p+x`) visits all 256/256 cells.")


if __name__ == "__main__":
    check1_exhaustive_17496()
    check2_public_flush_all_strides()
    check3_langtons_ant_barrier()
    print("\nALL 3 CHECKS PASSED.")
