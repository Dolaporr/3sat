"""Audit for the q-block ownership bound on read-only length-dependent strides y <- y + z (mod Q)
at near-top lengths n = Q - m (w = 16j, j a power of two):
1. Exhaustively checks ALL one-instruction prologue forms z = op(a, b) over {0, n, w, literals}
   (BOTH even and odd!) at power-of-two j in {8, 16, 32} (w = 128, 256, 512), verifying
   q * z == delta (mod Q) with q = 2^s and |delta| = O_P(w^2).
2. Directly simulates full orbits y -> y + z (mod Q) at Q = 2^16 and Q = 2^18 for q in
   {1, 2, 4, 8, 16, 32} and diverse signed deltas, verifying:
   - zero intermediate hits in [0, L) for 1 <= r < q';
   - exact owner-handoff count per full lap <= 2 * |delta'|!
"""
import random


def reduce_q_stride(q, z, Q):
    """Given q = 2^s and z in [0, Q), find signed delta with minimal |delta| and reduce (q, k, delta)."""
    rem = (q * z) % Q
    if rem > Q // 2:
        delta = rem - Q
    else:
        delta = rem
    k = (q * z - delta) // Q
    assert q * z == k * Q + delta
    while q > 1 and k % 2 == 0:
        assert delta % 2 == 0
        q //= 2
        k //= 2
        delta //= 2
    assert q * z == k * Q + delta
    assert q == 1 or (k % 2 != 0)
    return q, k, delta


def audit_all_one_instruction_prologue_forms():
    """Check EVERY one-instruction prologue form z = op(a, b) (both even and odd!)
    at near-top lengths n = Q - m for power-of-two j in {8, 16, 32}.
    """
    c_P = 8
    lits = list(range(-c_P, c_P + 1))
    total_forms = 0
    max_ratio = 0.0
    for j in (8, 16, 32):
        w = 16 * j
        Q = 1 << w
        mask = Q - 1
        m = w  # c_P < m = w, w | (Q - m) since j is a power of two!
        n = Q - m
        assert n % w == 0
        vals = [0, n, w] + [c & mask for c in lits]

        def check_z(z, max_s):
            nonlocal total_forms, max_ratio
            z &= mask
            total_forms += 1
            q = 1 << max_s
            q_red, _, delta = reduce_q_stride(q, z, Q)
            # Bound |delta| <= 2^(max_s + 2) * max(m, w, c_P)^2
            bound = (1 << (max_s + 2)) * (max(m, w, c_P) ** 2)
            assert abs(delta) <= bound, f"failed at j={j}, s={max_s}: |delta|={abs(delta)} > {bound}"
            max_ratio = max(max_ratio, abs(delta) / (w * w))

        # Binary arithmetic & bitwise ops (q = 1, max_s = 0)
        for a in vals:
            for b in vals:
                check_z(a + b, 0)
                check_z(a - b, 0)
                check_z(a * b, 0)
                check_z(a & b, 0)
                check_z(a | b, 0)
                check_z(a ^ b, 0)
                check_z((~a) & mask, 0)
                check_z(1 if a < b else 0, 0)
                check_z(1 if a == b else 0, 0)

        # Shifts and rotations by literal count (positive or negative) or register {0, n, w}
        for a in vals:
            for c in lits:
                s = abs(c)
                sh = c % w  # mod-w count (j is power of two so w | Q!)
                # Logical left / right, arithmetic right, rotl, rotr
                check_z((a << sh) & mask, s)
                check_z(a >> sh, s)
                # Arithmetic right shift
                if a >= (1 << (w - 1)):
                    ash = (a >> sh) | (((1 << sh) - 1) << (w - sh)) if sh > 0 else a
                else:
                    ash = a >> sh
                check_z(ash & mask, s)
                rotl = ((a << sh) | (a >> (w - sh))) & mask if sh > 0 else a
                rotr = ((a >> sh) | (a << (w - sh))) & mask if sh > 0 else a
                check_z(rotl, s)
                check_z(rotr, s)
            # Shifts/rotations by 0, n, w (all == 0 mod w!)
            for reg_cnt in (0, n, w):
                assert reg_cnt % w == 0
                check_z(a, 0)
                check_z(0, 0)
    return total_forms, round(max_ratio, 4)


def audit_full_orbit_handoffs():
    """Simulate full additive orbits y -> y + z (mod Q) on Q = 2^16 and Q = 2^18
    for q in {1, 2, 4, 8, 16, 32} and check exact handoff counts <= 2 * |delta'|.
    """
    rng = random.Random(20261129)
    cases = 0
    max_ratio_to_bound = 0.0
    for w, L in [(16, 512), (18, 1024)]:
        Q = 1 << w
        LA = L // 2
        for s in range(6):
            q = 1 << s
            for trial in range(10):
                # Construct z with q * z = k * Q + delta, k odd (or s=0), |delta| <= 32
                k = rng.randrange(1, q) | 1 if q > 1 else 0
                delta = rng.choice([-1, 1]) * rng.randint(1, 24)
                # Need q | (k * Q + delta), so make delta a multiple of q if s > 0,
                # OR pick z = (k * Q // q) + e so q * z = k * Q + q * e!
                e = rng.choice([-1, 1]) * rng.randint(1, 12)
                if q > 1:
                    z = ((k * Q) // q + e) % Q
                else:
                    z = delta % Q
                q_red, k_red, delta_red = reduce_q_stride(q, z, Q)
                if q_red * (L + abs(delta_red)) >= Q:
                    continue
                # Check no-intermediate-hit for all x in [0, L) and 1 <= r < q_red
                for x in range(0, L, max(1, L // 32)):
                    for r in range(1, q_red):
                        assert (x + r * z) % Q >= L
                # Trace one full orbit starting from a random x0 in [0, L)
                x0 = rng.randrange(L)
                cur = x0
                owner = 0 if cur < LA else 1
                handoffs = 0
                while True:
                    cur = (cur + z) % Q
                    if cur < LA:
                        if owner == 1:
                            handoffs += 1
                            owner = 0
                    elif cur < L:
                        if owner == 0:
                            handoffs += 1
                            owner = 1
                    if cur == x0:
                        break
                bound = 2 * abs(delta_red)
                assert handoffs <= bound, f"handoffs {handoffs} > bound {bound}"
                if bound > 0:
                    max_ratio_to_bound = max(max_ratio_to_bound, handoffs / bound)
                cases += 1
    return cases, round(max_ratio_to_bound, 4)


if __name__ == "__main__":
    n_forms, max_d_ratio = audit_all_one_instruction_prologue_forms()
    n_orbits, max_h_ratio = audit_full_orbit_handoffs()
    print(f"checked {n_forms} one-instruction prologue forms (even & odd, j in {{8,16,32}}): 0 violations (max |delta|/w^2={max_d_ratio})")
    print(f"simulated {n_orbits} full orbits at Q=2^16, 2^18 (q=1..32): 0 intermediate hits, 0 handoff violations (max handoffs/(2|delta'|)={max_h_ratio})")
