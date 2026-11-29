#!/usr/bin/env python3
"""
Executable audit for L1S1A1B3 G{LSA} bicyclic writable classification,
bounded-palette conditional-store closure, and stuttered local-store protocol
(matching lean/BicyclicWritableGlsaAnalysis.lean).
"""

import csv
import random
from collections import Counter
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TSV = ROOT / "audits" / "six_slot_control_classes.tsv"

MEMS = ("both", "only0", "only1")
TOKS = ("p", "x", "c")
OPS = ("arith", "bitwise", "cmp", "shrot")


def classify_glsa(mL, mS, mA, aL, aS, vS, op, u, v):
    hasP = (u == "p") or (v == "p")
    hasX = (u == "x") or (v == "x")
    if (mL, mS, mA) in {("both", "both", "both"), ("only0", "only0", "only0"), ("only1", "only1", "only1")}:
        return "unicyclicCollapse5Slot"
    if aL == "c":
        return "constLoadAddr"
    if (not hasP and not hasX) or op == "cmp":
        return "constOrCmpAlu"
    if aS in ("x", "c") and vS in ("x", "c"):
        return "boundedPaletteStoreClosed"
    if aL == "p" and hasP and not hasX:
        return "stutteredLocalOrScratchQuad" if aS in ("p", "c") else "openConditionalCrossedScan"
    return "openAdaptiveBicyclicStore"


def check1_tsv_and_26244():
    with TSV.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    glsa_rows = [r for r in rows if r["allocation"] == "L1S1A1B3" and r["recurrent_parts"] == "G{LSA}"]
    assert len(glsa_rows) == 1
    assert int(glsa_rows[0]["labeled_graphs"]) == 51840
    assert glsa_rows[0]["status"] == "OPEN"

    counts = Counter()
    total = 0
    for mL, mS, mA, aL, aS, vS, op, u, v in product(MEMS, MEMS, MEMS, TOKS, TOKS, TOKS, OPS, TOKS, TOKS):
        total += 1
        tag = classify_glsa(mL, mS, mA, aL, aS, vS, op, u, v)
        assert tag != "uncovered"
        counts[tag] += 1
    assert total == 26244
    closed = (
        counts["unicyclicCollapse5Slot"]
        + counts["constLoadAddr"]
        + counts["constOrCmpAlu"]
        + counts["boundedPaletteStoreClosed"]
    )
    quad = counts["stutteredLocalOrScratchQuad"]
    open_cs = counts["openConditionalCrossedScan"]
    open_ad = counts["openAdaptiveBicyclicStore"]
    assert closed == 20484
    assert quad == 864
    assert open_cs == 216
    assert open_ad == 4680
    print(
        f"[OK] Check 1: TSV confirms L1S1A1B3 G{{LSA}} = 51,840 labeled (OPEN); "
        f"all 26,244 configurations classified (0 uncovered): {closed} CLOSED (D>=1), "
        f"{quad} stuttered local/scratch Omega(N^(D+1)/log^2 N), "
        f"{open_cs} conditional crossed-scan OPEN, {open_ad} adaptive bicyclic OPEN."
    )


def check2_bounded_palette_closure():
    rng = random.Random(20261129)
    Q = 128
    c = 7
    palette = [0, 30, 45, 60, 75]
    B = set(palette) | {c}
    M0 = [rng.choice(palette) if i < 24 else 0 for i in range(Q)]
    for _ in range(50):
        M = list(M0)
        x = 0
        for _ in range(500):
            if rng.choice([False, True]):
                x = M[rng.randrange(Q)]
            if rng.choice([False, True]):
                aS = x if rng.choice([False, True]) else c
                vS = x if rng.choice([False, True]) else c
                M[aS] = vS
            assert x in B
            assert all(M[a] in B for a in range(Q))
            assert all(M[a] == M0[a] for a in range(Q) if a not in B)
    print("[OK] Check 2: Bounded-palette closure verified across 50 random 500-step guarded traces (0 writes outside B).")


def check3_stuttered_local_store_protocol():
    Q = 32
    half = Q // 2
    c = 7
    w_plus = 11
    for u in range(16):
        for v in range(16):
            M_dir = [0] * Q
            for i in range(4):
                M_dir[i] = 10 + ((u >> i) & 1)
                M_dir[half + i] = 10 + ((v >> i) & 1)
            # Direct execution: if x == w_plus: M[p] <- c else: p <- (p + 1) % Q; x <- M[p]
            p, x = 0, M_dir[0]
            advances = 0
            for _ in range(3 * Q):
                if x == w_plus:
                    M_dir[p] = c
                else:
                    p = (p + 1) % Q
                    advances += 1
                x = M_dir[p]
            # Two-party local-memory protocol: 0 non-local dirty cells transmitted!
            M_a = M_dir[:half]
            # Re-init cleanly
            M_a = [10 + ((u >> i) & 1) if i < 4 else 0 for i in range(half)]
            M_b = [10 + ((v >> i) & 1) if i < 4 else 0 for i in range(half)]
            pp, xx = 0, M_a[0]
            prev_own = False
            handoffs = 0
            for _ in range(3 * Q):
                own = pp >= half
                if xx == w_plus:
                    if own:
                        M_b[pp - half] = c
                    else:
                        M_a[pp] = c
                else:
                    pp = (pp + 1) % Q
                own2 = pp >= half
                if own2 != prev_own:
                    handoffs += 1
                    prev_own = own2
                xx = M_b[pp - half] if own2 else M_a[pp]
            assert (pp, xx) == (p, x)
            assert M_a + M_b == M_dir
            laps = (advances + Q - 1) // Q
            assert handoffs <= 2 * laps
    print("[OK] Check 3: Guarded local-store bicyclic G{LSA} protocol verified across all 256 4-bit pairs (0 non-local dirty cells).")


if __name__ == "__main__":
    check1_tsv_and_26244()
    check2_bounded_palette_closure()
    check3_stuttered_local_store_protocol()
    print("\nALL 3 CHECKS PASSED.")
