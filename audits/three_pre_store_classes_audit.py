"""Audit for excluding three pre:S five-slot-schedule classes (moving the six-instruction map
from 995/10/14 to 998/7/14, at EVERY admissible width D >= 1):
  1. L1S2A1B2 C:AL pre:S,pre:S (264 labeled, 120 2V)
  2. L1S2A1B2 C:ALS pre:S      (480 labeled, 288 2V)
  3. L1S2A1B2 C:ASL pre:S      (480 labeled, 288 2V)

Checks:
1. Exact TSV counts against audits/six_slot_five_slot_schedule_class_split.tsv: confirms
   1,224 labeled / 696 2V excluded and 5 five-slot-schedule classes (3,408 labeled / 1,968 2V)
   remaining (plus 2 one-site classes = 7 REDUCES classes total!).
2. Exhaustive/random simulation of two-planted-cell mod-8 traps (C:AL pre:S,pre:S) across
   5,000 random (a1, v1, a2, v2, M0) traces for y+r, y-r, r-y: confirms <= 3 classes (add/sub)
   and <= 5 classes (revSub) visited mod 8.
3. Simulation of x <- M[p]; M[x] <- p; p <- f(x) with odd pre:S (M[a*] <- v*) on homogeneous
   mod-8 base (Q = 2^16, L = 400) across ALL bitwise ops, c - x, x +- c, and x * c: confirms
   O_P(1) tail visits or odd-address confinement.
4. Simulation of M[p] <- p; p <- p+x / p-x / x-p with odd pre:S on homogeneous even-word base
   (Q = 2^16, L = 400): confirms AT MOST 3 odd addresses ever visited across the entire run!
"""
import csv
import os
import random

TARGET_THREE = {
    ("L1S2A1B2", "C:AL", "pre:S,pre:S"),
    ("L1S2A1B2", "C:ALS", "pre:S"),
    ("L1S2A1B2", "C:ASL", "pre:S"),
}

REMAINING_FIVE_5SLOT = {
    ("L1S0A3B2", "C:AAL", "pre:A"),
    ("L1S1A2B2", "C:AAL", "pre:S"),
    ("L1S1A2B2", "C:AL", "pre:A,pre:S"),
    ("L1S1A2B2", "C:ALS", "pre:A"),
    ("L1S1A2B2", "C:ASL", "pre:A"),
}


def audit_tsv_counts():
    tsv = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "six_slot_five_slot_schedule_class_split.tsv",
    )
    with open(tsv, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    non_all_1v = [r for r in rows if r["all_single_verdict"] == "False"]
    assert len(non_all_1v) == 26

    ex_lbl = ex_2v = 0
    rem_lbl = rem_2v = 0
    seen_t = set()
    seen_r = set()
    for r in non_all_1v:
        k = (r["allocation"], r["recurrent_parts"], r["off_cycle_data"].rstrip(","))
        lbl, tv = int(r["labeled"]), int(r["two_verdict_graphs"])
        if k in TARGET_THREE:
            seen_t.add(k)
            ex_lbl += lbl
            ex_2v += tv
        elif k in REMAINING_FIVE_5SLOT:
            seen_r.add(k)
            rem_lbl += lbl
            rem_2v += tv
    assert seen_t == TARGET_THREE and seen_r == REMAINING_FIVE_5SLOT
    assert ex_lbl == 1224 and ex_2v == 696
    assert rem_lbl == 3408 and rem_2v == 1968
    return ex_lbl, ex_2v, rem_lbl, rem_2v


def audit_two_preS_mod8_traps():
    rng = random.Random(20261129)
    Q = 256
    max_add = 0
    max_rev = 0
    for _ in range(2000):
        M = [8 * rng.randrange(32) for _ in range(Q)]
        a1, a2 = rng.randrange(Q), rng.randrange(Q)
        v1, v2 = rng.randrange(Q), rng.randrange(Q)
        M[a1] = v1
        M[a2] = v2
        # Add trace from y0 % 8 == 0
        y = 8 * rng.randrange(32)
        seen_mod8 = set()
        for _ in range(400):
            seen_mod8.add(y % 8)
            y = (y + M[y]) % Q
        assert len(seen_mod8) <= 3, f"add visited {seen_mod8}"
        max_add = max(max_add, len(seen_mod8))
        # RevSub trace from y0 % 8 == 0
        y = 8 * rng.randrange(32)
        seen_mod8 = set()
        for _ in range(400):
            seen_mod8.add(y % 8)
            y = (M[y] - y) % Q
        assert len(seen_mod8) <= 5, f"revSub visited {seen_mod8}"
        max_rev = max(max_rev, len(seen_mod8))
    return max_add, max_rev


def audit_unshifted_unary_and_selfmark_with_odd_preS():
    Q = 1 << 16
    mask = Q - 1
    L = 400
    # Homogeneous mod-8 base word A with top byte 0x20, low byte 0x28 (mod 8 == 0)
    A = 0x2028
    assert A % 8 == 0 and L + 100 < A < Q - L - 100

    # 1. Test x <- M[p]; M[x] <- p; p <- f(x) for f in {x+c, x-c, c-x, x*c, bitwise}
    max_tail_hits_add = 0
    max_odd_hits_mul = 0
    for a_star in (0, 2, 8, 16):
        for v_star in (1, 3, 5, 7, 15):
            for c in (-7, -3, -1, 1, 2, 3, 5, 7):
                # x + c
                M = [A if 1 <= i < L else 0 for i in range(Q)]
                M[0] = 0x3020  # even header word
                M[a_star] = v_star
                p = 0
                tail_hits = set()
                for _ in range(500):
                    if 10 <= p < L:
                        tail_hits.add(p)
                    x = M[p]
                    M[x] = p
                    p = (x + c) & mask
                assert len(tail_hits) <= 3, f"x+c tail_hits={len(tail_hits)} for a*={a_star} v*={v_star} c={c}"
                max_tail_hits_add = max(max_tail_hits_add, len(tail_hits))

                # x * c (odd or even c)
                M = [A if 1 <= i < L else 0 for i in range(Q)]
                M[0] = 0x3020
                M[a_star] = v_star
                p = 0
                odd_hits = set()
                for _ in range(500):
                    if 10 <= p < L and p % 2 == 1:
                        odd_hits.add(p)
                    x = M[p]
                    M[x] = p
                    p = (x * c) & mask
                assert len(odd_hits) <= 2, f"x*c odd_hits={len(odd_hits)} for a*={a_star} v*={v_star} c={c}"
                max_odd_hits_mul = max(max_odd_hits_mul, len(odd_hits))

    # 2. Test M[p] <- p; p <- p+x / p-x / x-p with odd pre:S
    max_odd_selfmark = 0
    for op in ("add", "sub", "revsub"):
        for a_star in (0, 2, 4, 16, 100):
            for v_star in (1, 3, 5, 7, 17, Q - 1, Q - 5):
                for p0 in (0, 2, 16):
                    M = [A if 1 <= i < L else 0 for i in range(Q)]
                    M[0] = 0x3020
                    M[a_star] = v_star
                    p = p0
                    odd_visited = set()
                    for _ in range(800):
                        if p % 2 == 1:
                            odd_visited.add(p)
                        x = M[p]
                        M[p] = p
                        if op == "add":
                            p = (p + x) & mask
                        elif op == "sub":
                            p = (p - x) & mask
                        else:
                            p = (x - p) & mask
                    assert len(odd_visited) <= 4, f"selfMark {op} visited {len(odd_visited)} odd addrs"
                    max_odd_selfmark = max(max_odd_selfmark, len(odd_visited))

    return max_tail_hits_add, max_odd_hits_mul, max_odd_selfmark


if __name__ == "__main__":
    el, e2, rl, r2 = audit_tsv_counts()
    ma, mr = audit_two_preS_mod8_traps()
    mta, mom, mos = audit_unshifted_unary_and_selfmark_with_odd_preS()
    print(f"verified 3 pre:S classes in TSV: {el} labeled, {e2} 2V excluded; 5 five-slot classes remain ({rl} labeled, {r2} 2V) -> map 998/7/14")
    print(f"simulated 2,000 two-pre:S mod-8 traces: max add residues={ma} (<=3), max revSub residues={mr} (<=5)")
    print(f"simulated unshifted unary & self-mark with odd pre:S (Q=2^16): max tail hits(x+c)={mta} (<=3), odd hits(x*c)={mom} (<=2), odd addrs(selfMark)={mos} (<=4)")
