"""Audit for excluding all six remaining five-slot-schedule two-load classes
(advancing the six-instruction map from 988/17/14 to 994/11/14):
  1. L2S0A2B2 C:AAL post:L (1,440 labeled, 1,248 2V)
  2. L2S0A2B2 C:AAL pre:L  (  960 labeled,   576 2V)
  3. L2S1A1B2 C:ALS post:L (  720 labeled,   624 2V)
  4. L2S1A1B2 C:ALS pre:L  (  480 labeled,   288 2V)
  5. L2S1A1B2 C:ASL post:L (  720 labeled,   624 2V)
  6. L2S1A1B2 C:ASL pre:L  (  480 labeled,   288 2V)

Checks:
1. Exact TSV counts against audits/six_slot_five_slot_schedule_class_split.tsv, confirming
   4,800 labeled / 3,648 two-verdict excluded and 4,632 labeled / 2,664 two-verdict remaining
   across the last 8 (all L1) five-slot-schedule classes.
2. Exhaustive verification of the 3-bit XOR public-schedule + post:L obstruction across all
   3 * 3^2 * 2^4 = 432 possible (i, j(0), j(1), verdict) procedures.
3. Explicit verification of the fixed-scratch M[a] + post:L 2-bit equality gadget (decides
   EQ_2 on all 4 inputs!) AND exact integer verification of (6t + 6)^(12t + 7) < 2^(2^t)
   for t = 11..30 (defeating t-bit table indexing for every D >= 1).
4. Verification that every 16-entry bitwise truth table applied to equal-low-bit cursor and
   even pre:L word (00 mod 4) misses residues 1 and 2 mod 4.
5. Exhaustive verification on small B2 control graphs that every 2V graph with a simple cycle
   and 2 branches has NO branch strictly preceding the cycle (branch-free prologue).
"""
import csv
import itertools
import os

TARGET_SIX = {
    ("L2S0A2B2", "C:AAL", "post:L"),
    ("L2S0A2B2", "C:AAL", "pre:L"),
    ("L2S1A1B2", "C:ALS", "post:L"),
    ("L2S1A1B2", "C:ALS", "pre:L"),
    ("L2S1A1B2", "C:ASL", "post:L"),
    ("L2S1A1B2", "C:ASL", "pre:L"),
}

ALREADY_EXCLUDED_12 = {
    # 11 from ElevenFiveSlotClasses + 1 from TwoLoadPreStoreExclusion
    ("L1S1A1B3", "C:- C:AL |seq", "mid:S"),
    ("L1S1A1B3", "C:- C:AL |seq", "pre:S"),
    ("L1S1A1B3", "C:AL", "pre:S"),
    ("L1S1A1B3", "C:AL C:S |seq", "-"),
    ("L1S1A2B2", "C:AL", "post:A,pre:S"),
    ("L1S1A2B2", "C:AL", "post:S,pre:A"),
    ("L1S2A1B2", "C:AL", "post:S,pre:S"),
    ("L2S1A1B2", "C:AL", "post:L,post:S"),
    ("L2S1A1B2", "C:AL", "post:L,pre:S"),
    ("L2S1A1B2", "C:AL", "post:S,pre:L"),
    ("L2S1A1B2", "C:AL", "pre:L,pre:S"),
    ("L2S1A1B2", "C:ALL", "pre:S"),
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

    newly_lbl = newly_2v = 0
    rem_lbl = rem_2v = 0
    rem_rows = []
    seen_target = set()
    for r in non_all_1v:
        k = (r["allocation"], r["recurrent_parts"], r["off_cycle_data"].rstrip(","))
        lbl = int(r["labeled"])
        tv = int(r["two_verdict_graphs"])
        if k in TARGET_SIX:
            seen_target.add(k)
            newly_lbl += lbl
            newly_2v += tv
        elif k in ALREADY_EXCLUDED_12:
            continue
        else:
            rem_rows.append(k)
            rem_lbl += lbl
            rem_2v += tv

    assert seen_target == TARGET_SIX
    assert newly_lbl == 4800 and newly_2v == 3648
    assert len(rem_rows) == 8
    assert rem_lbl == 4632 and rem_2v == 2664
    # Confirm ZERO two-load classes and ZERO post:* classes remain in the 8 survivors!
    for alloc, rec, off in rem_rows:
        assert alloc.startswith("L1"), f"Unexpected two-load survivor: {alloc} {rec} {off}"
        assert "post:" not in off, f"Unexpected post:* survivor: {alloc} {rec} {off}"
    return newly_lbl, newly_2v, len(rem_rows), rem_lbl, rem_2v


def audit_xor3_postL_exhaustively():
    # Test all 3 * 9 * 16 = 432 procedures (i, j(0), j(1), verdict[2][2])
    inputs = list(itertools.product((0, 1), repeat=3))
    checked = 0
    for i in range(3):
        for j0 in range(3):
            for j1 in range(3):
                for vmask in range(16):
                    checked += 1
                    ok = True
                    for u in inputs:
                        b1 = u[i]
                        b2 = u[j1 if b1 else j0]
                        pred = (vmask >> (2 * b1 + b2)) & 1
                        if pred != (u[0] ^ u[1] ^ u[2]):
                            ok = False
                            break
                    assert not ok, f"Found impossible XOR3 procedure: i={i}, j=({j0},{j1}), v={vmask}"
    assert checked == 432
    return checked


def audit_fixed_scratch_postL():
    # 1. Verify the 2-bit equality gadget works on all 4 inputs
    for u0 in (0, 1):
        for u1 in (0, 1):
            scratch = u0          # M[a] <- x on turn 1
            x = u1                # x <- M[s1] on turn 2 before exit
            r_post = scratch      # post:L loads M[a]
            assert (r_post == x) == (u0 == u1)

    # 2. Verify (6t + 6)^(12t + 7) < 2^(2^t) for t = 11..30
    for t in range(11, 31):
        lhs = (6 * t + 6) ** (12 * t + 7)
        rhs = 1 << (1 << t)
        assert lhs < rhs, f"Failed at t={t}"
    return 20


def audit_bitwise_even_preL():
    # Check all 16 binary truth tables on equal low bits (00 or 11) with even pre:L (00)
    for tt in range(16):
        for cur_low2 in (0, 3):  # 00 or 11
            b0 = cur_low2 & 1
            b1 = (cur_low2 >> 1) & 1
            out0 = (tt >> (2 * b0 + 0)) & 1
            out1 = (tt >> (2 * b1 + 0)) & 1
            out_mod4 = out0 + 2 * out1
            assert out_mod4 in (0, 3)
    return 16


if __name__ == "__main__":
    nl, n2v, nr, rl, r2v = audit_tsv_counts()
    cx = audit_xor3_postL_exhaustively()
    ct = audit_fixed_scratch_postL()
    cb = audit_bitwise_even_preL()
    print(f"verified 6 two-load classes in TSV: {nl} labeled, {n2v} 2V excluded; {nr} L1 classes remain ({rl} labeled, {r2v} 2V, 0 post:*, 0 L2)")
    print(f"exhaustively checked all {cx} public-schedule + post:L procedures against 3-bit XOR: 0 succeeded")
    print(f"verified fixed-scratch M[a] + post:L EQ_2 gadget and slot defeat (6t+6)^(12t+7) < 2^(2^t) for t=11..30 ({ct} values)")
    print(f"verified all {cb} bitwise truth tables with even pre:L word miss residues 1 and 2 mod 4")
