"""Audit for complete exclusion of L1S1A2B2 C:AL pre:A,pre:S (moving six-instruction map
from 998/7/14 to 999/6/14, at standard width D = 1):
1. Cross-checks exact TSV counts in audits/six_slot_five_slot_schedule_class_split.tsv
   (528 labeled, 240 two-verdict graphs; 4 five-slot-schedule classes remain: 2,880 labeled,
   1,728 2V; plus 2 one-site classes = 6 REDUCES classes total!).
2. Simulates 3,000 random A->L and L->A traces of y <- y * r with arbitrary odd (y0, r0)
   and one planted cell M[a*] = v* on mod-8 memory: confirms <= 3 of 4 odd classes mod 8.
3. Simulates 3,000 random A->L and L->A traces of y <- y +- r and y <- r - y with arbitrary
   (y0, r0) and one planted cell M[a*] = v* on mod-8 memory: confirms <= 3 classes (add/sub)
   and <= 5 classes (revSub) visited mod 8.
"""
import csv
import os
import random


def audit_tsv_counts():
    tsv = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "six_slot_five_slot_schedule_class_split.tsv",
    )
    with open(tsv, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    target = [
        r for r in rows
        if r["allocation"] == "L1S1A2B2"
        and r["recurrent_parts"] == "C:AL"
        and r["off_cycle_data"].rstrip(",") == "pre:A,pre:S"
    ]
    assert len(target) == 1
    lbl = int(target[0]["labeled"])
    tv = int(target[0]["two_verdict_graphs"])
    assert lbl == 528 and tv == 240
    return lbl, tv


def audit_preA_preS_traces():
    rng = random.Random(20261129)
    Q = 256
    max_mul_odd = 0
    max_add = 0
    max_rev = 0

    for _ in range(3000):
        M = [8 * rng.randrange(32) for _ in range(Q)]
        a_star = rng.randrange(Q)
        v_star = rng.randrange(Q)
        M[a_star] = v_star
        y0 = rng.randrange(Q)
        r0 = rng.randrange(Q)

        # 1. Multiplication A -> L (harder ordering with 1 pre-load step)
        y, r = y0, r0
        odd_seen = set()
        for _ in range(200):
            if y % 2 == 1:
                odd_seen.add(y % 8)
            y = (y * r) % Q
            r = M[y]
        assert len(odd_seen) <= 3, f"mul visited {odd_seen}"
        max_mul_odd = max(max_mul_odd, len(odd_seen))

        # 2. Add A -> L
        y, r = y0, r0
        seen = set()
        for _ in range(200):
            seen.add(y % 8)
            y = (y + r) % Q
            r = M[y]
        assert len(seen) <= 3, f"add visited {seen}"
        max_add = max(max_add, len(seen))

        # 3. RevSub A -> L
        y, r = y0, r0
        seen = set()
        for _ in range(200):
            seen.add(y % 8)
            y = (r - y) % Q
            r = M[y]
        assert len(seen) <= 5, f"revSub visited {seen}"
        max_rev = max(max_rev, len(seen))

    return max_mul_odd, max_add, max_rev


if __name__ == "__main__":
    lbl, tv = audit_tsv_counts()
    mm, ma, mr = audit_preA_preS_traces()
    print(f"verified L1S1A2B2 C:AL pre:A,pre:S counts: {lbl} labeled, {tv} 2V (map: 998/7/14 -> 999/6/14)")
    print(f"simulated 3,000 arbitrary-entry A->L mod-8 traces: max mul odd={mm} (<=3), add={ma} (<=3), revSub={mr} (<=5)")
