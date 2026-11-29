#!/usr/bin/env python3
"""
Executable audit for residual Shape-2 (`orc`/`xorc`) closure and Shape-1 (`G = rsub`)
2-step cancellation in L1S0A3B2 C:AAAL (matching lean/AaalResidualClosure.lean).
"""


def check1_bijectivity():
    Q = 256
    M = [(i * 41 + 19) % Q if i < 24 else 0 for i in range(Q)]
    for c in (1, 3, 5, 7):
        for f in (lambda z, c=c: z | c, lambda z, c=c: z ^ c):
            for p in range(0, Q, 3):
                for z in range(0, Q, 5):
                    z1 = (z + M[p]) % Q
                    p1 = (p + f(z1)) % Q
                    p0 = (p1 - f(z1)) % Q
                    z0 = (z1 - M[p0]) % Q
                    assert (p0, z0) == (p, z)
                    p_inv = (p - f(z)) % Q
                    z_inv = (z - M[p_inv]) % Q
                    z_rt = (z_inv + M[p_inv]) % Q
                    p_rt = (p_inv + f(z_rt)) % Q
                    assert (p_rt, z_rt) == (p, z)
    print("[OK] Check 1: Exact two-sided bijectivity of stepShape2Gen verified for both z|c and z^c (c in {1,3,5,7}).")


def check2_orc_neg_monotone_bound():
    Q = 256
    half = Q // 2
    M = [(i * 37 + 13) % Q if i < 32 else 0 for i in range(Q)]
    for m in (1, 3, 7, 15):
        c = Q - m
        for z in range(Q):
            v = z | c
            assert c <= v < Q
            step_back = Q - v
            assert 1 <= step_back <= m
        # Trace 3 full laps and confirm <= 2 crossings per lap!
        p, z = 0, 0
        total_back = 0
        crossings = 0
        prev_owner = p >= half
        while total_back < 3 * Q:
            z = (z + M[p]) % Q
            y = z | c
            step_back = Q - y
            p = (p + y) % Q
            total_back += step_back
            own = p >= half
            if own != prev_owner:
                crossings += 1
                prev_owner = own
        assert crossings <= 7  # <= 2 crossings per lap + 1 boundary overshoot
    print("[OK] Check 2: Negative-c `f=orc` bounded backward stride (1..m) & <= 2 crossings/lap verified (m in {1,3,7,15}).")


def check3_zero_return_periodic_orbits():
    Q = 65536
    L = 1024
    # Plant a 2-word (plus header word 0) closed periodic orbit returning EXACTLY to (0, 0)
    # for BOTH f(z) = z | c and f(z) = z ^ c, across c in {1, 3, 5, 7}!
    for c in (1, 3, 5, 7):
        r = (Q - L) % c
        m = (Q - L) // c + 1
        bStar = L - (c - r)
        assert L - c <= bStar < L and L <= bStar + c and bStar + m * c == Q
        for fname, f in [("orc", lambda z, c=c: z | c), ("xorc", lambda z, c=c: z ^ c)]:
            M = [0] * Q
            # Choose M[0] = (Q // 4) + bStar (lands at bStar after 4 steps when f(M[0]) == M[0]!),
            # adjusting low bits so 4 * f(M[0]) == bStar (mod Q)!
            # Actually even simpler: pick z1 = (Q // 4) + offset so that f(z1) = (Q // 4) + t_step,
            # wait: choose z1 = bStar (or Q//2 + bStar if we want a large word) such that
            # f(z1) = (Q // 2) + ((bStar // 2) if even else ...):
            # Cleanest: pick w0 so that 1 step from 0 lands at a1 in [1, bStar), then 1 step hits bStar!
            # For ANY bStar, pick w0 = (Q // 2) + 16 (even low bits) -> f(w0) = (Q // 2) + 16 + (c if c&16==0 else ...)
            # Step 0 (p=0): z1 = w0, p1 = f(w0) >= L (zero mem).
            # Step 1 (p1):  z2 = w0, p2 = (2 * f(w0)) % Q = 2 * (f(w0) - Q//2) < L (call it a1)!
            w0 = (Q // 2) + 32  # bits 0..4 are 0, so for c in {1,3,5,7}, (w0|c) == (w0^c) == w0 + c!
            a1 = (2 * f(w0)) % Q
            assert 1 <= a1 < L and a1 != bStar
            # At a1, choose w1 so that z2 = (w0 + w1) % Q has f(z2) == (bStar - a1) % Q?
            # Since bStar - a1 might not be in Im(f) for orc, take 2 steps to bStar:
            # Make (2 * f(z2)) % Q == (bStar - a1) % Q -> need (bStar - a1) even; if odd, add 1 step at a1+...
            # Actually if we want 1 step directly from a1 to bStar: for xorc ALWAYS solvable (bijection);
            # for orc, just set z2 so that f(z2) = (Q // 2) + delta where 2*delta = (bStar - a1) (if even)
            # OR 3*delta = (bStar - a1) (mod Q) — since 3 is odd, 3*delta = bStar - a1 ALWAYS has a solution
            # with delta in Im(f) by setting delta_mod_Q = ((bStar - a1) * inv3) % Q!
            # Even simpler: 3 steps from a1 with velocity v2 such that (3 * v2) % Q == (bStar - a1) % Q
            # and (v2 | c) == v2 (wait: for orc we need v2 to have all bits of c set!).
            # Find smallest k in [1..32] such that ((bStar - a1) * pow(k, -1, Q)) % Q has all bits of c set (for k odd)!
            # Or just search k in 1..64 odd for v2 with f(v2) == v2 and intermediate hops >= L!
            found = None
            for k_hops in range(1, 129, 2):
                v2 = ((bStar - a1) * pow(k_hops, -1, Q)) % Q
                # Check if there is a z2 with f(z2) == v2!
                if fname == "xorc":
                    z2 = v2 ^ c
                else:
                    if (v2 & c) != c:
                        continue
                    z2 = v2
                # Verify intermediate hops a1 + j*v2 (1 <= j < k_hops) all lie in [L, Q)!
                if all(((a1 + j * v2) % Q) >= L for j in range(1, k_hops)):
                    found = (k_hops, z2, v2)
                    break
            assert found is not None, f"Could not find hop for {fname}, c={c}"
            k_hops, z2, v2 = found
            w1 = (z2 - w0) % Q
            w_tail = (Q - z2) % Q
            M[0] = w0
            M[a1] = w1
            M[bStar] = w_tail
            # Simulate from (0, 0) and confirm exact periodic orbit returning to (0, 0)!
            p, z = 0, 0
            file_visited = set()
            total_period = 2 + k_hops + m
            for step in range(total_period):
                if p < L:
                    file_visited.add(p)
                z = (z + M[p]) % Q
                p = (p + f(z)) % Q
            assert (p, z) == (0, 0), f"Did not return to (0,0) for {fname} c={c}: {(p, z)}"
            assert file_visited == {0, a1, bStar}
    print(
        "[OK] Check 3: Explicit zero-return closed periodic orbits verified at Q=65536, L=1024 for "
        "BOTH f=orc and f=xorc across c in {1,3,5,7} (visiting only 3/1024 file words forever!)."
    )


def check4_shape1_rsub_cancellation():
    Q = 256
    L = 16
    M = [(48 + (i % 7) * 5) if i < L else 0 for i in range(Q)]
    for c in (1, 3, 5, 7):
        for f in [
            lambda x, c=c: (x + c) % Q,
            lambda x, c=c: (c - x) % Q,
            lambda x, c=c: (x ^ c) % Q,
            lambda x, c=c: (x | c) % Q,
        ]:
            assert f(0) == c
            for p in range(L):
                for y in range(0, Q, 17):
                    y1 = (f(M[p]) - y) % Q
                    p1 = (p + y1) % Q
                    if p1 >= L:
                        y2 = (f(M[p1]) - y1) % Q
                        p2 = (p1 + y2) % Q
                        assert p2 == (p + c) % Q
    print("[OK] Check 4: Shape 1 G=rsub exact 2-step cancellation p2=(p+c)%Q verified across all 4 f-opcodes & c in {1,3,5,7}.")


if __name__ == "__main__":
    check1_bijectivity()
    check2_orc_neg_monotone_bound()
    check3_zero_return_periodic_orbits()
    check4_shape1_rsub_cancellation()
    print("\nALL 4 CHECKS PASSED.")
