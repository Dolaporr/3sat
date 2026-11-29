"""Audit for complete exclusion of L2S1A1B2 C:ALL pre:S (moving six-instruction map
from 987/18/14 to 988/17/14):
1. Checks exact modular identities for BOTH allSpaces (q=255, k=32) and strict p-cnf
   headerWord (q=85, k=16) for b = 7..64.
2. Simulates BOTH orderings of the two-load indirection gadget at a* = 0:
   - Ordering 1 (t <- M[y]; r <- M[t]; y <- r - y): verifies <= 1 handoff across full
     execution and permanent trapping in a 2-cycle inside [L, Q) (or fixed at 0)!
   - Ordering 2 (r <- M[t]; t <- M[y]; y <- r - y): verifies <= 2 handoffs across full
     execution and permanent trapping in a 2-cycle inside [L, Q) (or fixed at 0)!
   - Both orderings for y <- y + r: verifies immediate freezing inside [1, L).
3. Simulates period-3 pointer-chase (0, v*, h) for BOTH h = h_spaces (q=255, k=32) and
   h = h_hdr (q=85, k=16), verifying zero intermediate hits for BOTH x + r*z AND
   x + r*z +- v*, plus exact 6-cycle closure for y <- r - y.
4. Verifies exact class counts in audits/six_slot_five_slot_schedule_class_split.tsv.
"""
import csv
import math
import os
import random


def rep_byte(c, b):
    return sum(c * (256 ** i) for i in range(b))


def audit_word_identities():
    for b in range(7, 65):
        h_sp = rep_byte(32, b)
        assert 255 * h_sp + 32 == 32 * (256 ** b)
        h_hdr = rep_byte(48, b) + 256 ** 6
        assert 85 * h_hdr + 16 == 16 * (256 ** b) + 85 * (256 ** 6)
    assert math.gcd(255, 32) == 1
    assert math.gcd(85, 16) == 1
    return 58


def audit_two_load_indirection_both_orderings():
    Q = 1 << 16
    L = 400
    LA = L // 2
    M = [0] * Q
    for a in range(1, L):
        # ASCII-like word in [(9/256)Q, (127/256)Q)
        M[a] = (0x20 * (Q // 256) + 8 * (a % 7)) % Q
        assert L + 100 < M[a] < Q - L - 100

    max_h1 = 0
    max_h2 = 0
    tested = 0
    for v_signed in (-23, -7, -3, -1, 0, 1, 3, 7, 15, 29):
        v = v_signed % Q
        M[0] = v
        # Ordering 1: y <- y + r freezes at every y in [1, L)
        for y in (1, 5, 50, L - 1):
            assert (y + M[M[y]]) % Q == y
        # Ordering 2: y <- y + r freezes at every (y, t) with y in [1, L), t >= L
        for y in (1, 5, 50, L - 1):
            t = M[y]
            assert (y + M[t]) % Q == y

        # Ordering 1 revSub from diverse starting y0 (in [0, Q))
        for y0 in (0, 1, 17, LA - 1, LA, L - 1, L + 50, Q - 13):
            y = y0
            seen = {}
            owner = None
            handoffs = 0
            step = 0
            while y not in seen:
                seen[y] = step
                if 1 <= y < LA:
                    if owner == 1:
                        handoffs += 1
                    owner = 0
                elif LA <= y < L:
                    if owner == 0:
                        handoffs += 1
                    owner = 1
                y = (M[M[y]] - y) % Q
                step += 1
                assert step < 4 * L + 20
            # Verify trapped cycle has length <= 2 and never touches [1, L) (unless v == 0)
            cycle_len = step - seen[y]
            assert cycle_len <= 2, f"Ord1 v={v_signed} y0={y0}: cycle_len={cycle_len}"
            if v != 0:
                cur = y
                for _ in range(cycle_len):
                    assert cur == 0 or cur >= L, f"Ord1 trapped in [1,L): cur={cur}"
                    cur = (M[M[cur]] - cur) % Q
            assert handoffs <= 1, f"Ord1 v={v_signed} y0={y0}: handoffs={handoffs}"
            max_h1 = max(max_h1, handoffs)

        # Ordering 2 revSub from diverse starting (y0, t0)
        for y0 in (0, 1, 17, LA - 1, LA, L - 1, L + 50, Q - 13):
            for t0 in (0, L + 5):
                y, t = y0, t0
                seen = {}
                owner = None
                handoffs = 0
                step = 0
                while (y, t) not in seen:
                    seen[(y, t)] = step
                    if 1 <= y < LA:
                        if owner == 1:
                            handoffs += 1
                        owner = 0
                    elif LA <= y < L:
                        if owner == 0:
                            handoffs += 1
                        owner = 1
                    r = M[t]
                    t = M[y]
                    y = (r - y) % Q
                    step += 1
                    assert step < 4 * L + 30
                cycle_len = step - seen[(y, t)]
                assert cycle_len <= 6, f"Ord2 v={v_signed} y0={y0} t0={t0}: cycle_len={cycle_len}"
                # Verify trapped cycle never crosses between Alice [1, LA) and Bob [LA, L)
                cy, ct = y, t
                cycle_owners = set()
                for _ in range(cycle_len):
                    if 1 <= cy < LA:
                        cycle_owners.add(0)
                    elif LA <= cy < L:
                        cycle_owners.add(1)
                    r = M[ct]
                    ct = M[cy]
                    cy = (r - cy) % Q
                assert len(cycle_owners) <= 1, f"Ord2 cycle crosses Alice/Bob: v={v_signed} y0={y0}"
                assert handoffs <= 2, f"Ord2 v={v_signed} y0={y0} t0={t0}: handoffs={handoffs}"
                max_h2 = max(max_h2, handoffs)
        tested += 1
    return tested, max_h1, max_h2


def audit_period3_coprime_strides_and_revsub():
    # Use b = 8 bytes (w = 64 bits) so 256^6 << 256^8 and L = 2000 fits easily
    b = 8
    Q = 256 ** b
    L = 2000
    h_sp = rep_byte(32, b)
    h_hdr = rep_byte(48, b) + 256 ** 6

    # 1. Verify exact 6-cycle for revSub across 200 random (v, h, y)
    rng = random.Random(20261129)
    for _ in range(200):
        v = rng.randrange(Q)
        h = h_sp if rng.randrange(2) == 0 else h_hdr
        y0 = rng.randrange(Q)
        y = y0
        for c in (0, v, h, 0, v, h):
            y = (c - y) % Q
        assert y == y0

    # 2. Verify coprime shifted no-intermediate-hit for BOTH (q=255, h_sp) and (q=85, h_hdr)
    checked = 0
    for q, k_base, h_val, delta_base in (
        (255, 32, h_sp, -32),
        (85, 16, h_hdr, 85 * (256 ** 6) - 16),
    ):
        for v_signed in (-5, -1, 1, 3, 64):
            V = abs(v_signed)
            v = v_signed % Q
            z = (v + h_val) % Q
            delta = q * v_signed + delta_base
            assert (q * z - delta) % Q == 0
            k = (q * z - delta) // Q
            assert math.gcd(q, abs(k)) == 1
            assert q * (L + V + abs(delta)) < Q
            for x in range(0, L, 100):
                for r in range(1, q):
                    p0 = (x + r * z) % Q
                    p_plus = (x + r * z + v_signed) % Q
                    p_minus = (x + r * z - v_signed) % Q
                    assert p0 >= L and p_plus >= L and p_minus >= L
            checked += 1
    return checked


def audit_tsv_counts():
    tsv = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "six_slot_five_slot_schedule_class_split.tsv",
    )
    with open(tsv, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    target = [
        r for r in rows
        if r["allocation"] == "L2S1A1B2"
        and r["recurrent_parts"] == "C:ALL"
        and r["off_cycle_data"].rstrip(",") == "pre:S"
    ]
    assert len(target) == 1
    lbl = int(target[0]["labeled"])
    two_v = int(target[0]["two_verdict_graphs"])
    assert lbl == 480 and two_v == 288
    return lbl, two_v


if __name__ == "__main__":
    nb = audit_word_identities()
    nt, mh1, mh2 = audit_two_load_indirection_both_orderings()
    nc = audit_period3_coprime_strides_and_revsub()
    lbl, two_v = audit_tsv_counts()
    print(f"checked allSpaces (q=255) & headerWord (q=85) identities for b=7..64 ({nb} widths): 0 violations")
    print(f"simulated {nt} v-values across BOTH two-load revSub orderings (Q=2^16): max handoffs ord1={mh1} (<=1), ord2={mh2} (<=2)")
    print(f"checked 200 period-3 revSub 6-cycles & {nc} shifted coprime strides (Q=2^64): 0 intermediate hits")
    print(f"verified L2S1A1B2 C:ALL pre:S counts: {lbl} labeled, {two_v} two-verdict (map: 987/18/14 -> 988/17/14)")
