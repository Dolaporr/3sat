#!/usr/bin/env python3
"""
Executable audit for L2S1A1B2 {C:ALLS, C:ALSL} exhaustive classification and
all-time invariants (matching lean/TwoLoadOneStoreAllsAlslAnalysis.lean).
"""

from collections import Counter
from itertools import product

TOKS = ("p", "x1", "x2", "c")
OPS = ("arith", "bitwise", "cmp", "shrot")


def classify_alls(a_s, v_s, a1, a2, op, u, v):
    hasP = (u == "p") or (v == "p")
    hasX1 = (u == "x1") or (v == "x1")
    hasX2 = (u == "x2") or (v == "x2")
    hasX = hasX1 or hasX2
    if a_s == "c":
        return "fixedScratchBounded"
    if (not hasP and not hasX) or op == "cmp":
        return "constOrCmpAlu"
    if a_s == "p":
        if (v_s == "x1" and a1 == "p") or (v_s == "x2" and a2 == "p"):
            return "mpNoopWriteback"
        if v_s in ("x1", "x2"):
            return "mpRawPayload"
        if v_s == "p":
            return "mpSelfMark"
        if hasP and hasX1 and (not hasX2) and op == "arith" and a1 == "x2" and a2 == "p":
            return "mpOddMarkerDelayed2Hop"
        return "mpConstMarkClosed"
    if v_s != "p":
        return "nonPPayloadBounded"
    if (hasP and hasX) or (hasX1 and hasX2):
        return "binaryNoLitMod4OrOw"
    if hasP and not hasX:
        a_store_load = a1 if a_s == "x1" else a2
        a_other_load = a2 if a_s == "x1" else a1
        if a_store_load == "p":
            return "unaryPOneHopScan"
        if a_store_load in ("c", a_s):
            return "unaryPConstOrSelf"
        if a_other_load == "p":
            return "unaryPTwoHopUndelayed" if a_s == "x2" else "unaryPTwoHopDelayed"
        return "noCursorLoads"
    x_alu = "x1" if hasX1 else "x2"
    if a_s == x_alu:
        return "unaryXRevLinkClosed"
    a_store_load = a1 if a_s == "x1" else a2
    a_alu_load = a1 if x_alu == "x1" else a2
    if a_store_load == "p" and a_alu_load in (a_s, x_alu):
        return "unaryXRevLinkX2"
    return "unaryXRevLinkClosed"


def classify_alsl(a_s, v_s, a1, a2, op, u, v):
    hasP = (u == "p") or (v == "p")
    hasX1 = (u == "x1") or (v == "x1")
    hasX2 = (u == "x2") or (v == "x2")
    hasX = hasX1 or hasX2
    if a_s == "c":
        return "fixedScratchBounded"
    if (not hasP and not hasX) or op == "cmp":
        return "constOrCmpAlu"
    if a_s == "p":
        if v_s == "x1" and a1 == "p":
            return "mpNoopWriteback"
        if v_s in ("x1", "x2"):
            return "mpRawPayload"
        if v_s == "p":
            return "mpSelfMark"
        if hasP and hasX1 and (not hasX2) and op == "arith" and a1 == "x2" and a2 == "p":
            return "mpOddMarkerDelayed2Hop"
        return "mpConstMarkClosed"
    if v_s != "p":
        return "nonPPayloadBounded"
    if (hasP and hasX) or (hasX1 and hasX2):
        return "binaryNoLitMod4OrOw"
    if hasP and not hasX:
        a_store_load = a1 if a_s == "x1" else a2
        a_other_load = a2 if a_s == "x1" else a1
        if a_store_load == "p":
            return "unaryPOneHopScan"
        if a_store_load in ("c", a_s):
            return "unaryPConstOrSelf"
        if a_other_load == "p":
            return "unaryPTwoHopScan"
        return "noCursorLoads"
    if a_s == "x2" and hasX1 and (not hasX2) and a2 == "p" and a1 in ("x2", "x1"):
        return "unaryXRevLinkDelayed"
    return "unaryXClosed"


def check1_exhaustive_classification():
    c_alls = Counter()
    c_alsl = Counter()
    total = 0
    for a_s, v_s, a1, a2, op, u, v in product(TOKS, TOKS, TOKS, TOKS, OPS, TOKS, TOKS):
        total += 1
        r1 = classify_alls(a_s, v_s, a1, a2, op, u, v)
        r2 = classify_alsl(a_s, v_s, a1, a2, op, u, v)
        assert r1 != "uncovered" and r2 != "uncovered"
        c_alls[r1] += 1
        c_alsl[r2] += 1
    assert total == 16384
    alls_barriers = (
        c_alls["mpOddMarkerDelayed2Hop"]
        + c_alls["unaryPTwoHopDelayed"]
        + c_alls["unaryXRevLinkX2"]
    )
    alsl_barriers = (
        c_alsl["mpOddMarkerDelayed2Hop"]
        + c_alsl["unaryPTwoHopScan"]
        + c_alsl["unaryXRevLinkDelayed"]
    )
    assert c_alls["unaryPTwoHopUndelayed"] == 9
    assert c_alls["unaryPTwoHopDelayed"] == 9
    assert c_alls["unaryXRevLinkX2"] == 36
    assert c_alls["mpOddMarkerDelayed2Hop"] == 2
    assert c_alsl["unaryPTwoHopScan"] == 18
    assert c_alsl["unaryXRevLinkDelayed"] == 18
    assert c_alsl["mpOddMarkerDelayed2Hop"] == 2
    print(
        f"[OK] Check 1: All 16,384 C:ALLS (only {alls_barriers} barrier tuples: "
        f"2 oddMarker2Hop + 9 delayed2Hop + 36 revlinkX2; 9 undelayed2Hop CLOSED) "
        f"and all 16,384 C:ALSL (only {alsl_barriers} barrier tuples: "
        f"2 oddMarker2Hop + 18 delayed2Hop + 18 revlinkDelayed) classified with 0 uncovered."
    )


def make_file(Q, L, h0, h1, s0, b0, s1, b1, w0, w1):
    M = [0] * Q
    M[0] = h0
    for i in range(1, L):
        M[i] = h1
    M[s0] = w0 if b0 == 0 else w1
    M[s1] = w0 if b1 == 0 else w1
    return M


def check2_alls_two_hop_all_time_invariants():
    Q = 256
    L = 32
    h0, h1 = 100, 120
    w0, w1 = 140, 160
    s0, s1 = 14, 22
    strides = [1, 3, 5, 7, 9, 11, -1, -3, -5, -7, -9, -11]
    for d in strides:
        traces = {}
        for b0 in (0, 1):
            for b1 in (0, 1):
                M = make_file(Q, L, h0, h1, s0, b0, s1, b1, w0, w1)
                p = 0
                non_site = []
                s0_tr = []
                s1_tr = []
                for step in range(1, 8 * Q + 1):
                    p = (p + d) % Q
                    x1 = M[p]
                    x2 = M[x1]
                    M[x2] = p
                    # Verify PosInv or NegInv at every step t >= 1
                    if d > 0:
                        assert all(M[a] == 0 for a in range(L, Q))
                        assert 1 <= M[0] < L
                        assert all(L <= M[a] < Q for a in range(1, L))
                    else:
                        assert all(M[a] == 0 for a in range(L, Q) if a != h0)
                        assert M[0] == h0 or (1 <= M[0] < L)
                        assert all(L <= M[a] < Q and M[a] != h0 for a in range(1, L))
                        assert L <= M[h0] < Q and M[h0] != h0
                    if p == s0:
                        s0_tr.append((step, p, x1, x2))
                    elif p == s1:
                        s1_tr.append((step, p, x1, x2))
                    else:
                        non_site.append((step, p, x1, x2))
                traces[(b0, b1)] = (non_site, s0_tr, s1_tr)
        assert all(traces[(b0, b1)][0] == traces[(0, 0)][0] for b0 in (0, 1) for b1 in (0, 1))
        assert traces[(0, 0)][1] == traces[(0, 1)][1] and traces[(1, 0)][1] == traces[(1, 1)][1]
        assert traces[(0, 0)][2] == traces[(1, 0)][2] and traces[(0, 1)][2] == traces[(1, 1)][2]
    print(
        f"[OK] Check 2: PosInv (d>0) & NegInv (d<0) + full 2-bit XOR non-interaction verified "
        f"across 8 full laps for all {len(strides)} odd strides d in {strides}."
    )


def check3_one_hop_and_unary_trap():
    Q, L = 256, 32
    # One-hop erasure in C:ALLS and C:ALSL
    M = [0] * Q
    Bi, i, uSign = 177, 15, 140
    M[Bi] = i
    M[i] = uSign
    # C:ALLS
    M_alls = list(M)
    x1 = M_alls[Bi]
    x2 = M_alls[x1]
    M_alls[x1] = Bi
    assert (x1, x2, M_alls[i]) == (i, uSign, Bi)
    # C:ALSL
    M_alsl = list(M)
    x1 = M_alsl[Bi]
    M_alsl[x1] = Bi
    x2 = M_alsl[x1]
    assert (x1, x2, M_alsl[i]) == (i, Bi, Bi)
    # Unary trap: x1 <- M[p]; x2 <- M[x1]; M[x2] <- p; p <- f(x2)
    for f_name, f in [("x+1", lambda z: (z + 1) % Q), ("x+3", lambda z: (z + 3) % Q), ("x^5", lambda z: (z ^ 5) % Q)]:
        M_t = make_file(Q, L, 100, 120, 12, 0, 20, 1, 140, 160)
        p = 0
        visited = set()
        for _ in range(500):
            visited.add(p)
            x1 = M_t[p]
            x2 = M_t[x1]
            M_t[x2] = p
            p = f(x2)
        assert visited == {0, f(0)}, f"Failed trap for {f_name}: {visited}"
    print("[OK] Check 3: C:ALLS/C:ALSL one-hop erasure lemmas and two-hop unary trap {0, f(0)} verified.")


def check4_revlink_x2_invariant_and_witness():
    Q, L = 512, 64
    h0, h1, w0, w1 = 200, 220, 240, 260
    H = {0, h0, h1, w0, w1}
    s0, s1 = 15, 45
    for d in (1, 3, -1, -3):
        M0 = make_file(Q, L, h0, h1, s0, 0, s1, 1, w0, w1)
        M = list(M0)
        p = 0
        for _ in range(5000):
            x1 = M[p]
            x2 = M[x1]
            M[x1] = p
            p = (x2 + d) % Q
            # Check EdgeInv at every step
            for a in range(Q):
                assert M[a] == M0[a] or M0[M[a]] == a
        dirty = [a for a in range(Q) if M[a] != M0[a]]
        assert set(dirty).issubset(H), f"Dirty cell outside H for d={d}: {dirty}"
    # Verify explicit 2-bit equality separation witness at step 91 for d=1
    states_at_91 = {}
    for b0 in (0, 1):
        for b1 in (0, 1):
            M = make_file(Q, L, h0, h1, s0, b0, s1, b1, w0, w1)
            p = 0
            for step in range(92):
                x1 = M[p]
                x2 = M[x1]
                M[x1] = p
                if step == 91:
                    states_at_91[(b0, b1)] = (p, x1, x2)
                p = (x2 + 1) % Q
    assert states_at_91[(0, 0)][2] == s0 and states_at_91[(1, 1)][2] == s0
    assert states_at_91[(0, 1)][2] == 0 and states_at_91[(1, 0)][2] == 0
    print(
        "[OK] Check 4: revlink_x2 preserves EdgeInv & M[a]=M0[a] outside H (|dirty|<=|H|) across 5,000 steps "
        "for d in {1,3,-1,-3}, while separating 2-bit equality at step 91 (x2=15 iff b0==b1)."
    )


def check5_delayed_two_hop_contrast():
    Q, L = 256, 32
    h0, h1, w0, w1 = 100, 120, 140, 160
    s0, s1 = 12, 20
    # C:ALSL delayed two-hop scan: p <- p+d; x1 <- M[p]; M[x2] <- p; x2 <- M[x1]
    # d=1 has exact 1-lap period (no non-site private leak across 4 laps)
    traces_d1 = {}
    for b0 in (0, 1):
        for b1 in (0, 1):
            M = make_file(Q, L, h0, h1, s0, b0, s1, b1, w0, w1)
            p, x1, x2 = 0, 0, 0
            seq = []
            for step in range(1, 4 * Q + 1):
                p = (p + 1) % Q
                x1 = M[p]
                M[x2] = p
                x2 = M[x1]
                if p not in (s0, s1):
                    seq.append((p, x1, x2))
            traces_d1[(b0, b1)] = seq
    assert all(traces_d1[(b0, b1)] == traces_d1[(0, 0)] for b0 in (0, 1) for b1 in (0, 1))
    # d=3 leaks into non-site state by Lap 4
    traces_d3 = {}
    for b0 in (0, 1):
        for b1 in (0, 1):
            M = make_file(Q, L, h0, h1, s0, b0, s1, b1, w0, w1)
            p, x1, x2 = 0, 0, 0
            seq = []
            for step in range(1, 5 * Q + 1):
                p = (p + 3) % Q
                x1 = M[p]
                M[x2] = p
                x2 = M[x1]
                if p not in (s0, s1):
                    seq.append((step, p, x1, x2))
            traces_d3[(b0, b1)] = seq
    leak_step = None
    for idx in range(len(traces_d3[(0, 0)])):
        if len({traces_d3[(b0, b1)][idx] for b0 in (0, 1) for b1 in (0, 1)}) > 1:
            leak_step = traces_d3[(0, 0)][idx][0]
            break
    assert leak_step is not None and leak_step <= 4 * Q
    print(
        f"[OK] Check 5: C:ALSL delayed two-hop contrast verified: d=1 has 0 leaks across 4 laps, "
        f"while d=3 leaks private bits into non-site memory at step {leak_step} (Lap {(leak_step-1)//Q + 1})."
    )


if __name__ == "__main__":
    check1_exhaustive_classification()
    check2_alls_two_hop_all_time_invariants()
    check3_one_hop_and_unary_trap()
    check4_revlink_x2_invariant_and_witness()
    check5_delayed_two_hop_contrast()
    print("\nALL 5 CHECKS PASSED.")
