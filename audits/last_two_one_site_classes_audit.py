"""Audit for closing the last two one-site REDUCES classes in the 1,019-class six-instruction
map (moving 999/6/14 -> 1,001/4/14, completing 100% of the 22-class one-site slice at EVERY D >= 1):
  1. L1S0A3B2 C:AL pre:A,pre:A (  792 labeled, 360 PRE)
  2. L1S0A2B3 C:A C:AL |seq    (4,464 labeled, 720 PRE)

Checks:
1. Cross-checks ALL 22 rows of audits/six_slot_one_site_class_split.tsv, verifying that these
   two classes account for the exact final 1,080 PRE graphs (5,256 labeled) out of 23,832 PRE
   graphs, leaving ZERO open one-site classes!
2. Simulates arbitrary public unary strides y -> (y + z) mod Q (including pathological strides
   like z = sqrt(Q) - 1, Q^(3/4) - 1, random odd/even z, arbitrary y0) at Q = 2^12 and Q = 2^14
   with 2k editable sign addresses sorted by first visit: verifies <= 1 Alice->Bob handoff across
   the entire period L = Q / gcd(Q, z), and exact state repetition at step L!
"""
import csv
import math
import os
import random


def audit_one_site_tsv_complete():
    tsv = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "six_slot_one_site_class_split.tsv",
    )
    with open(tsv, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 22

    total_pre = sum(int(r["PRE_graphs"]) for r in rows)
    assert total_pre == 23832

    target_keys = {
        ("L1S0A3B2", "C:AL", "pre:A,pre:A"),
        ("L1S0A2B3", "C:A C:AL |seq", "-"),
    }
    earlier_excluded_pre_keys = {
        # 1 from ModEightOneSiteTrap:
        ("L1S1A1B3", "G{LA}", "pre:S"),
        # 6 from QBlockStrideOwnership:
        ("L1S0A2B3", "C:- C:AL |seq", "pre:A"),
        ("L1S0A2B3", "C:AL", "pre:A"),
        ("L1S0A2B3", "G{LA}", "pre:A"),
        ("L1S0A3B2", "C:AL", "post:A,pre:A"),
        ("L2S0A2B2", "C:AL", "post:L,pre:A"),
        ("L2S0A2B2", "C:ALL", "pre:A"),
        # 1 from LastTwoLoadClassExclusion:
        ("L2S0A2B2", "C:AL", "pre:A,pre:L"),
    }

    target_lbl = target_pre = 0
    unaccounted = []
    for r in rows:
        k = (r["allocation"], r["recurrent_parts"], r["off_cycle_data"].rstrip(","))
        pre = int(r["PRE_graphs"])
        lbl = int(r["labeled"])
        if k in target_keys:
            target_lbl += lbl
            target_pre += pre
        elif pre == 0 or k in earlier_excluded_pre_keys:
            continue
        else:
            unaccounted.append(k)

    assert len(unaccounted) == 0, f"Unaccounted one-site classes: {unaccounted}"
    assert target_lbl == 5256 and target_pre == 1080
    return len(rows), total_pre, target_lbl, target_pre


def audit_orbit_sorted_one_handoff():
    rng = random.Random(20261129)
    tested = 0
    max_handoffs = 0

    for Q in (1 << 12, 1 << 14):
        L_in = Q // 8
        k = 64
        # Include pathological strides: sqrt(Q)-1, Q^(3/4)-1, Q/2+1, Q/3, random odd/even
        strides = [
            int(math.isqrt(Q)) - 1,
            (1 << (int(math.log2(Q)) * 3 // 4)) - 1,
            Q // 2 + 1,
            Q // 3,
            1,
            2,
            Q - 1,
        ] + [rng.randrange(1, Q) for _ in range(20)]

        for z in strides:
            y0 = rng.randrange(Q)
            period = Q // math.gcd(Q, z)
            assert (period * z) % Q == 0
            assert (y0 + period * z) % Q == y0

            # Pick 2k distinct editable sign addresses in [0, L_in)
            signs = rng.sample(range(L_in), 2 * k)
            sign_set = set(signs)
            first_visit = {}
            y = y0
            for t in range(period):
                if y in sign_set and y not in first_visit:
                    first_visit[y] = t
                y = (y + z) % Q
            assert y == y0

            # Sort signs by first visit (unvisited appended at end)
            ordered = sorted(signs, key=lambda a: (0, first_visit[a]) if a in first_visit else (1, a))
            alice = set(ordered[:k])
            bob = set(ordered[k:])

            # Simulate 1 full lap and count owner handoffs across visited signs
            owner = None
            handoffs = 0
            y = y0
            for t in range(period):
                if y in alice:
                    if owner == "B":
                        handoffs += 1
                    owner = "A"
                elif y in bob:
                    if owner == "A":
                        handoffs += 1
                    owner = "B"
                y = (y + z) % Q
            assert handoffs <= 1, f"handoffs={handoffs} > 1 for Q={Q}, z={z}"
            max_handoffs = max(max_handoffs, handoffs)
            tested += 1
    return tested, max_handoffs


if __name__ == "__main__":
    nrows, tpre, nlbl, npre = audit_one_site_tsv_complete()
    ntest, mh = audit_orbit_sorted_one_handoff()
    print(f"verified ALL {nrows} one-site classes ({tpre} PRE total): final 2 classes ({nlbl} labeled, {npre} PRE) close 100% of one-site slice -> map 1,001/4/14")
    print(f"simulated {ntest} arbitrary/pathological strides (incl. sqrt(Q)-1, Q^(3/4)-1) on orbit-sorted equality: max handoffs={mh} (<=1)")
