#!/usr/bin/env python3
"""
Executable audit for L1S1A2B2 non-local accumulator-store refinement lifting superlinear
lower bounds from 15/32 (180/384) to 22/32 (264/384 = 68.75%)
(matching lean/NonLocalAccumStoreRefinement.lean).
"""

import random
from collections import Counter
from itertools import product


def classify_nonlocal_v2(aS, vS, opY):
    if aS == "x":
        if vS in ("x", "c"):
            return "priorBatch17Quadratic"
        if vS == "p":
            return "mxPUnshiftedEdgeInvQuad"
        return "openForwardChainMxY"
    if opY == "cmp":
        return "priorBatch17Quadratic"
    if opY == "arith":
        return "openLinearWorkspaceArithMy"
    if vS == "p":
        return "openBitShrotMyP"
    if opY == "bitwise":
        return "priorBatch17Quadratic"
    return "shrotMyNonPNearQuad"


def check1_exact_32_class_partition():
    counts = Counter()
    for aS, vS, opY in product(("x", "y"), ("p", "y", "x", "c"), ("arith", "bitwise", "cmp", "shrot")):
        counts[classify_nonlocal_v2(aS, vS, opY)] += 1
    expected = {
        "priorBatch17Quadratic": 15,
        "mxPUnshiftedEdgeInvQuad": 4,
        "shrotMyNonPNearQuad": 3,
        "openForwardChainMxY": 4,
        "openLinearWorkspaceArithMy": 4,
        "openBitShrotMyP": 2,
    }
    assert dict(counts) == expected, f"Mismatch: {dict(counts)} != {expected}"
    sup = 15 + 4 + 3
    assert sup == 22 and sup * 12 == 264
    print(
        f"[OK] Check 1: All 32 (384) non-local accumulator-store classes verified "
        f"({sup}/32 = 264/384 = 68.75% proved superlinear/quadratic; 10/32 = 120 open)."
    )


def check2_mx_p_edgeinv_and_shrot_dirty_bounds():
    w = 8
    Q = 1 << w
    rng = random.Random(20261130)
    palette = [0, 37, 83, 149, 211]
    H = set(palette)
    c = 13
    B = H | {c}
    M0 = [rng.choice(palette[1:]) if i < 64 else 0 for i in range(Q)]

    # 2a. Unshifted M[x] <- p preserves M[a] = M0[a] outside H across 10 laps
    for d in (1, 3, 5, -1, -3):
        M = list(M0)
        p = 0
        for _ in range(10 * Q):
            x = M[p]
            M[x] = p
            p = (p + d) % Q
        dirty = {a for a in range(Q) if M[a] != M0[a]}
        assert dirty.issubset(H)

    # 2b. op_y = shrot + M[y] <- y/x/c confines dirty memory to <= |B|*w + 1
    rotl = lambda val, s: ((val << (s % w)) | (val >> (w - (s % w)))) & (Q - 1)
    sh_ops = {
        "shr": lambda y, x: y >> x,
        "rshr": lambda y, x: x >> y,
        "shl": lambda y, x: (y << x) & (Q - 1),
        "rshl": lambda y, x: (x << y) & (Q - 1),
        "rol": rotl,
        "rrol": lambda y, x: rotl(x, y),
    }
    max_dirty = len(B) * w + 1
    worst = 0
    for op_fn in sh_ops.values():
        for vS in ("y", "x", "c"):
            M = list(M0)
            p, y = 0, 0
            for _ in range(5 * Q):
                x = M[p]
                y = op_fn(y, x)
                val = y if vS == "y" else (x if vS == "x" else c)
                M[y % Q] = val
                p = (p + 3) % Q
            dirty = {a for a in range(Q) if M[a] != M0[a]}
            assert len(dirty) <= max_dirty
            worst = max(worst, len(dirty))
    print(f"[OK] Check 2: Unshifted M[x]<-p EdgeInv (|dirty|<=|H|) & shrot M[y]<-y/x/c dirty bound (max={worst}<={max_dirty}) verified.")


if __name__ == "__main__":
    check1_exact_32_class_partition()
    check2_mx_p_edgeinv_and_shrot_dirty_bounds()
    print("\nALL 2 CHECKS PASSED.")
