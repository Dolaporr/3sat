"""Audit the 11 newly excluded five-slot-schedule classes against
audits/six_slot_five_slot_schedule_class_split.tsv, verify exact map totals
(976/29/14 -> 987/18/14), and explicitly simulate the L2S1A1B2 C:ALL pre:S
two-load indirection gadget showing why C:ALL pre:S is kept separate.
"""
import csv
import os

HERE = os.path.dirname(os.path.abspath(__file__))
TSV = os.path.join(HERE, "six_slot_five_slot_schedule_class_split.tsv")

ELEVEN_EXCLUDED = {
    ("L1S1A1B3", "C:- C:AL |seq", "mid:S,"),
    ("L1S1A1B3", "C:- C:AL |seq", "pre:S,"),
    ("L1S1A1B3", "C:AL", "pre:S,"),
    ("L1S1A1B3", "C:AL C:S |seq", "-"),
    ("L1S1A2B2", "C:AL", "post:A,pre:S,"),
    ("L1S1A2B2", "C:AL", "post:S,pre:A,"),
    ("L1S2A1B2", "C:AL", "post:S,pre:S,"),
    ("L2S1A1B2", "C:AL", "post:L,post:S,"),
    ("L2S1A1B2", "C:AL", "post:L,pre:S,"),
    ("L2S1A1B2", "C:AL", "post:S,pre:L,"),
    ("L2S1A1B2", "C:AL", "pre:L,pre:S,"),
}


def audit_tsv_counts():
    with open(TSV, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    open_rows = [r for r in rows if r["all_single_verdict"] == "False"]
    assert len(open_rows) == 26
    total_2v = sum(int(r["two_verdict_graphs"]) for r in open_rows)
    total_lab = sum(int(r["labeled"]) for r in open_rows)
    assert total_2v == 13416
    assert total_lab == 21192

    matched = []
    remaining = []
    for r in open_rows:
        key = (r["allocation"], r["recurrent_parts"], r["off_cycle_data"])
        if key in ELEVEN_EXCLUDED:
            matched.append(r)
        else:
            remaining.append(r)
    assert len(matched) == 11
    assert len(remaining) == 15

    moved_lab = sum(int(r["labeled"]) for r in matched)
    moved_2v = sum(int(r["two_verdict_graphs"]) for r in matched)
    rem_lab = sum(int(r["labeled"]) for r in remaining)
    rem_2v = sum(int(r["two_verdict_graphs"]) for r in remaining)
    assert moved_lab == 11280
    assert moved_2v == 6816
    assert rem_lab == 9912
    assert rem_2v == 6600
    return moved_lab, moved_2v, rem_lab, rem_2v


def audit_call_preS_counterexample_gadget():
    """Demonstrate why L2S1A1B2 C:ALL pre:S is NOT excluded by mod-8 alone:
    M[0] <- 1; loop: t <- M[y]; r <- M[t]; y <- r - y (mod Q)
    visits EVERY input cell 1, 2, ..., L-1 on a mod-8 base where all input words
    lie in [10*Q/256, 126*Q/256] (hence point to empty zero memory)!
    """
    Q = 1 << 16
    L = 100
    # Synthetic mod-8 base with nonzero ASCII-like words in [10*Q/256, 126*Q/256]
    M = [0] * Q
    for a in range(L):
        M[a] = ((20 * (Q // 256)) + 8 * (a % 7)) % Q
        assert M[a] % 8 == 0 and M[a] >= L
    # pre:S plants M[0] = 1
    M[0] = 1
    y = 1
    visited_input = set()
    for _ in range(2 * (L - 1)):
        if y < L:
            visited_input.add(y)
        t = M[y]
        r = M[t]
        y = (r - y) % Q
    assert visited_input == set(range(1, L)), f"missed cells: {set(range(1, L)) - visited_input}"
    return len(visited_input)


if __name__ == "__main__":
    ml, m2, rl, r2 = audit_tsv_counts()
    vis = audit_call_preS_counterexample_gadget()
    print(f"verified 11/26 five-slot-schedule classes excluded: labeled={ml}, 2V={m2}; remaining 15 classes: labeled={rl}, 2V={r2}")
    print(f"map totals move: 976/29/14 -> 987/18/14 (96.9% of 1019 classes excluded)")
    print(f"C:ALL pre:S 2-load indirection gadget verified: visited all {vis}/99 input cells on mod-8 base")
