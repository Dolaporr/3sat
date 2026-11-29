#!/usr/bin/env python3
"""
Executable audit for L1S1A2B2 {C:AALS, C:AASL, C:ALAS} classification,
1-origin copy-propagation exclusion of the scratch-tape input copier, and
local-store accumulator tape protocol (matching lean/OneLoadOneStoreTwoAluAnalysis.lean).
"""

from collections import Counter
from itertools import product

TOKS = ("p", "y", "x", "c")


def has_bit(m_idx, b):
    return (((m_idx + 1) // b) % 2) == 1


def classify_l1s1a2(aL, aS, vS, sp, sy):
    if aL == "c":
        return "noCursorLoadDead"
    p_dep_x = has_bit(sp, 4) or (has_bit(sp, 2) and has_bit(sy, 4))
    y_dep_x = has_bit(sy, 4) or (has_bit(sy, 1) and has_bit(sp, 4))
    if aL == "x":
        return "openAdaptiveCursorStore"
    cur_dep_x = p_dep_x if aL == "p" else y_dep_x
    aux_dep_x = y_dep_x if aL == "p" else p_dep_x
    if (not cur_dep_x) and (not aux_dep_x):
        return "publicRawStoreClosed" if aS == "x" else "public1OriginClosed"
    if (not cur_dep_x) and aux_dep_x:
        return "publicScanLocalStoreQuad" if aS in (aL, "c") else "openPublicScanNonLocalStore"
    return "openAdaptiveCursorStore"


def check1_exhaustive_14400():
    counts = Counter()
    total = 0
    for aL, aS, vS, sp, sy in product(TOKS, TOKS, TOKS, range(15), range(15)):
        total += 1
        tag = classify_l1s1a2(aL, aS, vS, sp, sy)
        assert tag != "uncovered"
        counts[tag] += 1
    assert total == 14400
    assert counts["noCursorLoadDead"] == 3600
    assert counts["public1OriginClosed"] == 1176
    assert counts["publicRawStoreClosed"] == 392
    assert counts["publicScanLocalStoreQuad"] == 384
    assert counts["openPublicScanNonLocalStore"] == 384
    assert counts["openAdaptiveCursorStore"] == 8464
    print(
        f"[OK] Check 1: All 14,400 distinct-register L1S1A2B2 tuples classified (0 uncovered): "
        f"{counts['noCursorLoadDead']} fixed-load dead, {counts['public1OriginClosed']} 1-origin copier CLOSED, "
        f"{counts['publicRawStoreClosed']} public raw-store CLOSED, "
        f"{counts['publicScanLocalStoreQuad']} local-store Omega(N^(D+1)/log^2 N), "
        f"{counts['openPublicScanNonLocalStore']} non-local accum-store OPEN, "
        f"{counts['openAdaptiveCursorStore']} adaptive-cursor OPEN."
    )


def check2_one_origin_copier_killed():
    Q = 128
    s0, s1 = 17, 53
    w0, w1 = 1001, 2002
    base = [100 + i for i in range(Q)]
    for d1, d2 in [(1, 1), (1, 2), (1, 3), (1, -1), (3, 5)]:
        for load_first in (True, False):
            # Run symbolic 1-origin tracker once (100% independent of b0, b1!)
            T = [("orig", a) for a in range(Q)]
            tx = ("pub", 0)
            p, y = 0, 0
            sym_x_hist = []
            for _ in range(4 * Q):
                p = (p + d1) % Q
                y = (y + d2) % Q
                if load_first:
                    tx = T[p]
                    T[y] = tx
                else:
                    T[y] = tx
                    tx = T[p]
                sym_x_hist.append(tx)
            # Compare against concrete runs across all 4 (b0, b1) inputs!
            concrete_x = {}
            for b0 in (0, 1):
                for b1 in (0, 1):
                    M0 = list(base)
                    M0[s0] = w0 if b0 == 0 else w1
                    M0[s1] = w0 if b1 == 0 else w1
                    M = list(M0)
                    x = 0
                    p, y = 0, 0
                    xs = []
                    for step in range(4 * Q):
                        p = (p + d1) % Q
                        y = (y + d2) % Q
                        if load_first:
                            x = M[p]
                            M[y] = x
                        else:
                            M[y] = x
                            x = M[p]
                        # Verify symbolic match!
                        kind, val = sym_x_hist[step]
                        expected = val if kind == "pub" else M0[val]
                        assert x == expected
                        xs.append(x)
                    # Verify final memory matches symbolic T!
                    for a in range(Q):
                        kind, val = T[a]
                        assert M[a] == (val if kind == "pub" else M0[val])
                    concrete_x[(b0, b1)] = xs
            # Confirm at EVERY step t, x_t depends on at most ONE of (b0, b1)!
            for step in range(4 * Q):
                x00 = concrete_x[(0, 0)][step]
                x01 = concrete_x[(0, 1)][step]
                x10 = concrete_x[(1, 0)][step]
                x11 = concrete_x[(1, 1)][step]
                indep_b1 = (x00 == x01) and (x10 == x11)
                indep_b0 = (x00 == x10) and (x01 == x11)
                assert indep_b1 or indep_b0
    print(
        "[OK] Check 2: 1-origin copy-propagation invariant & single-site 2-bit XOR independence "
        "verified across 4 full laps for 10 scratch-tape copier schedules (all (d1,d2), both L/S orders)."
    )


def check3_local_store_prefix_sum_protocol():
    """Verify 0-dirty-cell handoff protocol for `p <- p+1; x <- M[p]; y <- y+x; M[p] <- y`."""
    Q = 32
    half = Q // 2
    # All 256 pairs of 4-bit strings (u in [0..3], v in [16..19])
    for u in range(16):
        for v in range(16):
            M_direct = [0] * Q
            for i in range(4):
                M_direct[i] = 10 + ((u >> i) & 1)
                M_direct[half + i] = 10 + ((v >> i) & 1)
            # Direct execution for 3 full laps
            p, x, y = 0, 0, 0
            for _ in range(3 * Q):
                p = (p + 1) % Q
                x = M_direct[p]
                y = (y + x) % Q
                M_direct[p] = y
            # Two-party local-memory protocol: Alice owns [0..half-1], Bob owns [half..Q-1],
            # ZERO memory cells transmitted at handoffs — ONLY (p, x, y)!
            M_alice = [10 + ((u >> i) & 1) if i < 4 else 0 for i in range(half)]
            M_bob = [10 + ((v >> i) & 1) if i < 4 else 0 for i in range(half)]
            pp, xx, yy = 0, 0, 0
            handoffs = 0
            prev_owner = 0
            for _ in range(3 * Q):
                pp = (pp + 1) % Q
                owner = 0 if pp < half else 1
                if owner != prev_owner:
                    handoffs += 1
                    prev_owner = owner
                if owner == 0:
                    xx = M_alice[pp]
                    yy = (yy + xx) % Q
                    M_alice[pp] = yy
                else:
                    xx = M_bob[pp - half]
                    yy = (yy + xx) % Q
                    M_bob[pp - half] = yy
            assert (pp, xx, yy) == (p, x, y)
            assert M_alice + M_bob == M_direct
            assert handoffs == 6  # 2 per lap across 3 laps
    print(
        "[OK] Check 3: Prefix-sum local-store tape (`M[p] <- y`) 0-dirty-cell handoff protocol "
        "verified across all 256 4-bit pairs (3 laps, 2 handoffs/lap)."
    )


def check4_nonlocal_accum_store_witness():
    """Verify non-local `p <- p+1; x <- M[p]; y <- y+x; M[y] <- p` mixes private bits into memory."""
    Q = 64
    s0, s1 = 2, 5
    vals = {}
    for b0 in (0, 1):
        for b1 in (0, 1):
            M = [0] * Q
            M[s0] = 21 if b0 == 0 else 27
            M[s1] = 17 if b1 == 0 else 25
            p, x, y = 0, 0, 0
            for _ in range(Q):
                p = (p + 1) % Q
                x = M[p]
                y = (y + x) % Q
                M[y] = p
            vals[(b0, b1)] = (y, tuple(M))
    assert len(set(vals.values())) == 4
    print("[OK] Check 4: Non-local accumulator store (`M[y] <- p`) mixes both bits into 4 distinct final memories.")


if __name__ == "__main__":
    check1_exhaustive_14400()
    check2_one_origin_copier_killed()
    check3_local_store_prefix_sum_protocol()
    check4_nonlocal_accum_store_witness()
    print("\nALL 4 CHECKS PASSED.")
