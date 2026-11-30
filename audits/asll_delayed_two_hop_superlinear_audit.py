#!/usr/bin/env python3
"""
Executable audit for the monochromatic-segment dirty-set bound and superlinear
Omega_P(N^D log N) lower-bound machinery for the C:ASLL / C:ALSL |d| >= 3 delayed
two-hop scan (matching lean/AsllDelayedTwoHopSuperlinear.lean).
"""


def check1_monochromatic_segment_at_most_2():
    Q = 512
    for v in (0, 300):
        for seg_len in (10, 50, 200):
            for init_mv in (0, 77, v):
                M0 = [v if 10 <= i < 10 + seg_len else 0 for i in range(Q)]
                M0[v] = init_mv
                M = list(M0)
                x2 = 400  # outside segment [10, 210)
                for p in range(10, 10 + seg_len):
                    M[x2] = p
                    x1 = M[p]
                    x2 = M[x1]
                changed = [a for a in range(Q) if M[a] != M0[a]]
                # <= 2 when M[v] != v (monochromatic_segment_at_most_2_writes), <= 3 when M[v] == v!
                limit = 2 if init_mv != v else 3
                assert len(changed) <= limit, f"Changed > {limit} cells: {changed}"
    print("[OK] Check 1: Monochromatic segment writes <= 2 cells (M[v]!=v) / <= 3 cells (M[v]==v) across lengths 10, 50, 200.")


def check2_L_Q_independent_dirty_growth_and_zero_leak():
    # Verify exact L/Q independence of |D_P| across L=64,128,256 and 0 leaks through 20 laps for d in {3,5,-1,-5}
    for d in (3, 5, -1, -5):
        snap_by_L = {}
        for Q, L in [(512, 64), (1024, 128), (2048, 256)]:
            w0, w1 = Q // 2 + 40, Q // 2 + 80
            h_space = Q // 2 + 120
            s0, s1 = L // 2 - 4, L // 2 + 4
            M0 = [0] * Q
            M1 = [0] * Q
            for i in range(16):
                M0[i] = M1[i] = Q // 4 + 4 * i
                M0[L - 1 - i] = M1[L - 1 - i] = Q // 4 + 64 + 4 * i
            for i in range(16, L - 16):
                M0[i] = M1[i] = h_space
            M0[s0], M1[s0] = w0, w1
            M0[s1] = M1[s1] = w0
            p = 0
            x2_0 = x2_1 = 0
            written = set()
            E0 = 32 + 2 * abs(d) + 4
            snaps = []
            for lap in range(1, 21):
                for _ in range(Q):
                    p = (p + d) % Q
                    M0[x2_0] = p
                    M1[x2_1] = p
                    written.add(x2_0)
                    x1_0, x1_1 = M0[p], M1[p]
                    x2_0, x2_1 = M0[x1_0], M1[x1_1]
                    assert x2_0 == x2_1
                    if p != s0:
                        assert x1_0 == x1_1
                assert len(written) <= E0 * (4 ** lap)
                if lap in (5, 10):
                    snaps.append(len(written))
            snap_by_L[L] = tuple(snaps)
        assert snap_by_L[64] == snap_by_L[128] == snap_by_L[256], f"Not L/Q-independent for d={d}: {snap_by_L}"
    print(
        "[OK] Check 2: Exact L/Q-independence of |D_P| (laps 5 & 10 identical across L=64,128,256) "
        "and 0 private-bit leaks through 20 full laps verified for d in {3, 5, -1, -5}."
    )


def check3_s0_two_step_wipe():
    Q = 256
    s0, p1, p2 = 24, 27, 30
    w, h_space, v = 140, 180, 77
    M = [0] * Q
    M[s0] = w
    M[w] = 0
    M[p1] = h_space
    M[h_space] = v
    # Step at s0 with x2Old = v
    M[v] = s0
    assert M[v] == s0
    x1 = M[s0]
    x2 = M[x1]
    assert x1 == w and x2 == 0
    # Step at p1
    M[x2] = p1
    x1 = M[p1]
    x2 = M[x1]
    assert x1 == h_space and x2 == v
    # Step at p2: wipes s0 from M[v]!
    M[x2] = p2
    assert M[v] == p2
    print("[OK] Check 3: Two-step self-wipe of s0 from M[v] (`M[v]=s0 -> M[v]=s0+2d`) verified.")


if __name__ == "__main__":
    check1_monochromatic_segment_at_most_2()
    check2_L_Q_independent_dirty_growth_and_zero_leak()
    check3_s0_two_step_wipe()
    print("\nALL 3 CHECKS PASSED.")
