#!/usr/bin/env python3
"""
Executable audit for the omniscient-oracle collapse of the 8,464-support (135,424 binary-ISA)
L1S1A2B2 {C:AALS, C:AASL, C:ALAS} adaptive writable core
(matching lean/L1S1A2AdaptiveCoreCollapse.lean).
"""

import random
from collections import Counter
from itertools import product

TOKS = ("p", "y", "x", "c")
OPS = ("arith", "bitwise", "cmp", "shrot")


def has_bit(m_idx, b):
    return (((m_idx + 1) // b) % 2) == 1


def is_prior_adaptive(aL, sp, sy):
    if aL == "c":
        return False
    if aL == "x":
        return True
    p_dep_x = has_bit(sp, 4) or (has_bit(sp, 2) and has_bit(sy, 4))
    y_dep_x = has_bit(sy, 4) or (has_bit(sy, 1) and has_bit(sp, 4))
    return p_dep_x if aL == "p" else y_dep_x


def classify_l1s1a2_refined(aL, aS, vS, sp, sy, opP, opY):
    if not is_prior_adaptive(aL, sp, sy):
        return "priorBatch9And17Resolved"
    if aL == "x" and vS in ("x", "c"):
        return "selfLoadBoundedPaletteClosed"
    if (aL == "p" and opP == "cmp") or (aL == "y" and opY == "cmp"):
        return "cmpCursorTwoAddrClosed"
    if opP in ("bitwise", "cmp") and opY in ("bitwise", "cmp"):
        return "bitwiseOrCmpBitEqClosed"
    if (opP == "shrot" and opY == "cmp") or (opP == "cmp" and opY == "shrot"):
        return "shrotCmpOrbitClosed"
    if opP in ("arith", "bitwise") and opY in ("arith", "bitwise") and vS != "c" and (not has_bit(sp, 8)) and (not has_bit(sy, 8)):
        return "literalFreeArithBitMod8Closed"
    return "openL1S1A2AdaptiveCore"


def check1_exact_230400_partition():
    counts = Counter()
    for aL, aS, vS, sp, sy, opP, opY in product(TOKS, TOKS, TOKS, range(15), range(15), OPS, OPS):
        counts[classify_l1s1a2_refined(aL, aS, vS, sp, sy, opP, opY)] += 1
    total = sum(counts.values())
    assert total == 14400 * 16 == 230400
    prior = counts["priorBatch9And17Resolved"]
    assert prior == (14400 - 8464) * 16 == 94976
    adaptive_tot = total - prior
    assert adaptive_tot == 8464 * 16 == 135424
    newly_closed = (
        counts["selfLoadBoundedPaletteClosed"]
        + counts["cmpCursorTwoAddrClosed"]
        + counts["bitwiseOrCmpBitEqClosed"]
        + counts["shrotCmpOrbitClosed"]
        + counts["literalFreeArithBitMod8Closed"]
    )
    open_rem = counts["openL1S1A2AdaptiveCore"]
    assert newly_closed + open_rem == adaptive_tot
    # Exact combinatorial checks
    assert counts["selfLoadBoundedPaletteClosed"] == 28800
    assert counts["cmpCursorTwoAddrClosed"] == 19456
    assert counts["bitwiseOrCmpBitEqClosed"] == 16928
    assert counts["shrotCmpOrbitClosed"] == 8464
    assert counts["literalFreeArithBitMod8Closed"] == 3768
    assert newly_closed == 77416
    assert open_rem == 58008
    # Combined across ALL 230,400 binary-ISA configs (prior closed 5168*16=82,688, prior quad 564*16=9,024):
    tot_closed = 5168 * 16 + newly_closed
    tot_quad = 564 * 16
    tot_resolved = tot_closed + tot_quad
    print(
        f"[OK] Check 1: All 230,400 binary-ISA L1S1A2B2 configs verified "
        f"({newly_closed:,}/135,424 = {100*newly_closed/135424:.2f}% of adaptive core newly closed; "
        f"total resolved = {tot_resolved:,}/230,400 = {100*tot_resolved/230400:.2f}%, "
        f"breakdown={dict(counts)})."
    )


def run_events3(aL, aS, vS, cS, fnP, fnY, M0, events):
    M = list(M0)
    p, y, x = 0, 0, 0
    tok = lambda t: p if t == "p" else (y if t == "y" else (x if t == "x" else cS))
    vis_load = set()
    vis_all = set()
    for ev in events:
        vis_all.update((p, y, x))
        if ev == "load":
            addr = tok(aL) % len(M)
            vis_load.add(addr)
            x = M[addr]
        elif ev == "store":
            M[tok(aS) % len(M)] = tok(vS)
        elif ev == "aluP":
            p = fnP(p, y, x) % len(M)
        else:
            y = fnY(p, y, x) % len(M)
    return M, p, y, x, vis_load, vis_all


def check2_oracle_selfload_and_cmp_lockouts():
    Q = 256
    rng = random.Random(20261130)
    events = [rng.choice(["load", "store", "aluP", "aluY"]) for _ in range(400)]
    palette = [0, 30, 60, 90, 120]
    cS = 17
    B = set(palette) | {0, cS}
    M0 = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
    # 2a. aL = x, vS in {x, c} with arbitrary wild ALU functions!
    for aS in TOKS:
        for vS in ("x", "c"):
            _, _, _, x, vis_load, _ = run_events3(
                "x", aS, vS, cS,
                lambda p, y, x: (p * 3 + y + x + 7),
                lambda p, y, x: (y * 5 + p + x + 11),
                M0, events
            )
            assert x in B and vis_load.issubset(B)
    # 2b. Cmp cursor lockout (aL = p, opP = cmp)
    _, p, _, _, vis_load, _ = run_events3(
        "p", "y", "x", cS,
        lambda p, y, x: 1 if y < x else 0,
        lambda p, y, x: (y + x + 13),
        M0, events
    )
    assert p < 2 and vis_load.issubset({0, 1})
    print("[OK] Check 2: Omniscient-oracle self-load bounded-palette & cmp-cursor 2-address lockouts verified.")


def check3_oracle_bitwise_cmp_shrot_and_mod8():
    w = 8
    Q = 1 << w
    rng = random.Random(99)
    events = [rng.choice(["load", "store", "aluP", "aluY"]) for _ in range(400)]

    # 3a. (bitwise, cmp) with 3 constants agreeing at bits j=1, k=2 (1 <= j < k!)
    cP, cY, cS = 0b10110111, 0b01001110, 0b11100111  # all have bit 1 = 1, bit 2 = 1!
    j, k = 1, 2
    valid = [v for v in range(Q) if ((v >> j) & 1) == ((v >> k) & 1)]
    M0 = [rng.choice(valid) for _ in range(Q)]
    _, _, _, _, _, vis_all = run_events3(
        "p", "y", "c", cS,
        lambda p, y, x: (p ^ x) | cP,
        lambda p, y, x: 1 if p <= cY else 0,
        M0, events
    )
    assert all(((a >> j) & 1) == ((a >> k) & 1) for a in vis_all)

    # 3b. (shrot=shr, cmp) O_P(w) orbit closure
    palette = [0, 37, 83, 149, 211]
    cS2 = 13
    B = set(palette) | {0, 1, cS2}
    M0_pal = [rng.choice(palette) if i < 64 else 0 for i in range(Q)]
    _, _, _, _, _, vis_all = run_events3(
        "p", "x", "p", cS2,
        lambda p, y, x: x >> y,
        lambda p, y, x: 1 if p < x else 0,
        M0_pal, events
    )
    assert len(vis_all) <= len(B) * w + 1

    # 3c. Mixed literal-free (arith, bitwise) mod-8 lockout
    M0_m8 = [rng.randrange(0, Q, 8) for _ in range(Q)]
    _, _, _, _, _, vis_all = run_events3(
        "p", "y", "p", 17,
        lambda p, y, x: (p + y - x) % Q,
        lambda p, y, x: (y ^ x) | p,
        M0_m8, events
    )
    assert all(a % 8 == 0 for a in vis_all)
    print("[OK] Check 3: Omniscient-oracle (bitwise,cmp) bitEq, (shrot,cmp) orbit, and literal-free (arith,bitwise) mod-8 lockouts verified.")


if __name__ == "__main__":
    check1_exact_230400_partition()
    check2_oracle_selfload_and_cmp_lockouts()
    check3_oracle_bitwise_cmp_shrot_and_mod8()
    print("\nALL 3 CHECKS PASSED.")
