#!/usr/bin/env python3
"""
Executable Audit for Batch 129 (Wave 19 — Six-Instruction Control Map Breakthrough):
  lean/L1S1A2Fine7Mod8Lockout9561.lean

Verifies:
  1. Static check (zero sorry/admit/axiom/import) + exhaustive enumeration of ALL
     705,600 concrete 7-opcode fine L1S1A2B2 configs:
       - priorV14 = 664,960
       - priorB122 = 7,210
       - newMod8Zero_D1 = 2,188 (7/8 = 87.5% unread!)
       - newMod8TwoRes_D1 = 208 (>= 6/8 = 75% unread!)
       - newMod8FourRes_D1 = 36 (>= 4/8 = 50% unread!)
       - Total NEW unconditional D=1 exclusions = +2,432
       - Total closed = 674,602 / 705,600 (95.61%, open 30,998!)
  2. Exhaustive verification of ALL 16 binary bitwise truth tables on Fin 8 for:
       - {0, 7} 1-bit-class closure;
       - Mod-8 bit-position pigeonhole (every m in Fin 8 has i != j with bit i = bit j);
       - Equal-bit-pair preservation across all 16 bitwise ops (exactly 4/8 residues).
  3. Live adversarial mod-8 simulations across 609 newly excluded configs (including ALL
     208 two-res + ALL 36 four-res + 365 zero-lockout configs, 4 random seeds each = 2,436 runs)
     verifying exact mod-8 unread-slice caps (0 violations).
"""

from __future__ import annotations

import os
import random
import re
import sys
from collections import Counter
from itertools import product

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "audits"))
import l1s1a2_bounded_write_space_95_audit as b114
import l1s1a2_expanded_97_audit as b119

LEAN_FILE = os.path.join(REPO, "lean", "L1S1A2Fine7Mod8Lockout9561.lean")
hb = b114.hb
TOKS4 = ("c", "p", "y", "x")
FINE_OPS = ("add", "sub", "rsub", "mul", "bitwise", "cmp", "shrot")


def coarse_of(fop: str) -> str:
    return "arith" if fop in ("add", "sub", "rsub", "mul") else fop


def eval_bit16(tt: int, a: int, b: int, width: int = 8) -> int:
    out = 0
    for i in range(width):
        ba = (a >> i) & 1
        bb = (b >> i) & 1
        if (tt >> (2 * ba + bb)) & 1:
            out |= 1 << i
    return out


def classify_mod8_d1(aL: str, vS: str, sp: int, sy: int, fp: str, fy: str) -> str:
    zp = zy = zx = True
    for _ in range(6):
        if vS == "c":
            zx = False
        elif vS == "p" and not zp:
            zx = False
        elif vS == "y" and not zy:
            zx = False
        p_all_z = ((not hb(sp, 1)) or zp) and ((not hb(sp, 2)) or zy) and ((not hb(sp, 4)) or zx)
        p_any_z = (hb(sp, 1) and zp) or (hb(sp, 2) and zy) or (hb(sp, 4) and zx)
        if fp in ("add", "sub", "rsub"):
            if hb(sp, 8) or not p_all_z:
                zp = False
        elif fp == "mul":
            if not p_any_z:
                zp = False
        else:
            zp = False
        y_all_z = ((not hb(sy, 1)) or zp) and ((not hb(sy, 2)) or zy) and ((not hb(sy, 4)) or zx)
        y_any_z = (hb(sy, 1) and zp) or (hb(sy, 2) and zy) or (hb(sy, 4) and zx)
        if fy in ("add", "sub", "rsub"):
            if hb(sy, 8) or not y_all_z:
                zy = False
        elif fy == "mul":
            if not y_any_z:
                zy = False
        else:
            zy = False

    b07p = b07y = b07x = True
    for _ in range(6):
        if vS == "c":
            b07x = False
        elif vS == "p" and not b07p:
            b07x = False
        elif vS == "y" and not b07y:
            b07x = False
        p_all_07 = ((not hb(sp, 1)) or b07p) and ((not hb(sp, 2)) or b07y) and ((not hb(sp, 4)) or b07x)
        if not zp and not (fp == "bitwise" and (not hb(sp, 8)) and p_all_07):
            b07p = False
        y_all_07 = ((not hb(sy, 1)) or b07p) and ((not hb(sy, 2)) or b07y) and ((not hb(sy, 4)) or b07x)
        if not zy and not (fy == "bitwise" and (not hb(sy, 8)) and y_all_07):
            b07y = False

    rp = 1 if zp else (2 if (b07p or fp == "cmp" or sp == 7 or (fp == "rsub" and sp == 8)) else 8)
    ry = 1 if zy else (2 if (b07y or fy == "cmp" or sy == 7 or (fy == "rsub" and sy == 9)) else 8)
    rx = 1 if zx else (2 if (b07x or vS == "c") else 8)
    sm_p = zp or (fp == "cmp") or (sp == 7) or (fp == "rsub" and sp == 8)
    sm_y = zy or (fy == "cmp") or (sy == 7) or (fy == "rsub" and sy == 9)
    sm_x = zx or (vS == "c")

    for _ in range(6):
        if vS == "p":
            rx = min(rx, rp)
            sm_x = sm_x or sm_p
        elif vS == "y":
            rx = min(rx, ry)
            sm_x = sm_x or sm_y
        if not hb(sp, 1) and fp != "shrot":
            base = (ry if hb(sp, 2) else 1) * (rx if hb(sp, 4) else 1)
            extra = 1 if (hb(sp, 8) or fp == "bitwise") else 0
            rp = min(rp, min(8, base + extra))
            if ((not hb(sp, 2)) or zy) and ((not hb(sp, 4)) or zx):
                sm_p = True
        if fp == "bitwise":
            n_masks = (1 if hb(sp, 8) else 0) + (1 if (hb(sp, 2) and not b07y) else 0) + (1 if (hb(sp, 4) and not b07x) else 0)
            if ((not hb(sp, 2)) or b07y or sm_y) and ((not hb(sp, 4)) or b07x or sm_x) and n_masks <= 1:
                rp = min(rp, 4)
        if not hb(sy, 2) and fy != "shrot":
            base = (rp if hb(sy, 1) else 1) * (rx if hb(sy, 4) else 1)
            extra = 1 if (hb(sy, 8) or fy == "bitwise") else 0
            ry = min(ry, min(8, base + extra))
            if ((not hb(sy, 1)) or zp) and ((not hb(sy, 4)) or zx):
                sm_y = True
        if fy == "bitwise":
            n_masks = (1 if hb(sy, 8) else 0) + (1 if (hb(sy, 1) and not b07p) else 0) + (1 if (hb(sy, 4) and not b07x) else 0)
            if ((not hb(sy, 1)) or b07p or sm_p) and ((not hb(sy, 4)) or b07x or sm_x) and n_masks <= 1:
                ry = min(ry, 4)

    al_r = 1 if aL == "c" else (rp if aL == "p" else (ry if aL == "y" else rx))
    if al_r == 1:
        return "newMod8Zero_D1"
    if al_r <= 2:
        return "newMod8TwoRes_D1"
    if al_r <= 4:
        return "newMod8FourRes_D1"
    return "openFine"


def audit_1_static_and_exhaustive():
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()
    lines = src.splitlines()
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for bad in ("sorry", "admit", "axiom", "import"):
        if re.search(r"\b" + bad + r"\b", code_only):
            raise AssertionError(f"Forbidden token {bad!r} in Lean code body!")

    cnt = Counter()
    new_cfgs = []
    for aL, aS, vS, sp, sy, fp, fy in product(TOKS4, TOKS4, TOKS4, range(15), range(15), FINE_OPS, FINE_OPS):
        r14 = b119.classify_v14(aL, aS, vS, sp, sy, coarse_of(fp), coarse_of(fy))
        if r14 not in ("openAdaptiveV14", "openNonLocalV14"):
            cnt["priorV14"] += 1
            continue
        pZero = fp == "mul" and hb(sp, 1)
        yZero = fy == "mul" and hb(sy, 2)
        pInv = fp == "rsub" and sp == 8
        yInv = fy == "rsub" and sy == 9
        lp = 2 if (pZero or pInv or fp == "cmp" or sp in (0, 7)) else 0
        ly = 2 if (yZero or yInv or fy == "cmp" or sy in (1, 7)) else 0
        lx = 2 if vS in ("c", "x") else 0
        for _ in range(5):
            if vS == "p":
                lx = max(lx, lp)
            if vS == "y":
                lx = max(lx, ly)
            if not hb(sp, 1):
                lp = max(lp, min(ly if hb(sp, 2) else 2, lx if hb(sp, 4) else 2))
            if fp == "bitwise" and min(ly if hb(sp, 2) else 2, lx if hb(sp, 4) else 2) == 2:
                lp = max(lp, 2)
            if fp == "shrot" and min(ly if hb(sp, 2) else 2, lx if hb(sp, 4) else 2) == 2:
                lp = max(lp, 1)
            if not hb(sy, 2):
                ly = max(ly, min(lp if hb(sy, 1) else 2, lx if hb(sy, 4) else 2))
            if fy == "bitwise" and min(lp if hb(sy, 1) else 2, lx if hb(sy, 4) else 2) == 2:
                ly = max(ly, 2)
            if fy == "shrot" and min(lp if hb(sy, 1) else 2, lx if hb(sy, 4) else 2) == 2:
                ly = max(ly, 1)
        al0 = 2 if aL == "c" else (lp if aL == "p" else (ly if aL == "y" else lx))
        as0 = 2 if aS == "c" else (lp if aS == "p" else (ly if aS == "y" else lx))
        if al0 >= 1 or as0 >= 1:
            cnt["priorB122"] += 1
            continue
        st = classify_mod8_d1(aL, vS, sp, sy, fp, fy)
        cnt[st] += 1
        if st.startswith("new"):
            new_cfgs.append((st, (aL, aS, vS, sp, sy, fp, fy)))

    assert sum(cnt.values()) == 705600
    assert cnt["priorV14"] == 664960
    assert cnt["priorB122"] == 7210
    assert cnt["newMod8Zero_D1"] == 2188
    assert cnt["newMod8TwoRes_D1"] == 208
    assert cnt["newMod8FourRes_D1"] == 36
    assert cnt["openFine"] == 30998
    assert 664960 + 7210 + 2432 == 674602
    print(
        f"[OK] Audit 1: Static check clean ({len(lines)} Lean lines, 0 sorry/admit/axiom); "
        f"L1S1A2B2 7-op fine 674,602/705,600 (95.61%, +2,432 NEW D=1: +2,188 zero, +208 two-res, +36 four-res; open 30,998)."
    )
    return new_cfgs


def audit_2_bitwise_mod8_algebra():
    for tt in range(16):
        for a in (0, 7):
            for b in (0, 7):
                assert eval_bit16(tt, a, b, 3) in (0, 7)
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                allowed = [r for r in range(8) if ((r >> i) & 1) == ((r >> j) & 1)]
                assert len(allowed) == 4
                for a in allowed:
                    for b in allowed:
                        out = eval_bit16(tt, a, b, 3)
                        assert ((out >> i) & 1) == ((out >> j) & 1)
    for m in range(8):
        assert any(((m >> i) & 1) == ((m >> j) & 1) for i in range(3) for j in range(3) if i != j)
    print("[OK] Audit 2: All 16 bitwise ops verified on Fin 8 for {0,7} closure, pigeonhole bit-pairs, and exact 4/8 invariance.")


def eval_alu(op: str, mask: int, p: int, y: int, x: int, c: int, tt: int, Q: int) -> int:
    args = []
    if hb(mask, 1):
        args.append(p)
    if hb(mask, 2):
        args.append(y)
    if hb(mask, 4):
        args.append(x)
    if hb(mask, 8):
        args.append(c)
    if not args:
        return 0
    if op == "add":
        return sum(args) % Q
    if op == "sub":
        res = args[0]
        for a in args[1:]:
            res = (res - a) % Q
        return res
    if op == "rsub":
        res = args[-1]
        for a in reversed(args[:-1]):
            res = (res - a) % Q
        return res
    if op == "mul":
        res = 1
        for a in args:
            res = (res * a) % Q
        return res
    if op == "bitwise":
        res = args[0]
        for a in args[1:]:
            res = eval_bit16(tt, res, a, 8)
        if len(args) == 1:
            res = eval_bit16(tt, res, res, 8)
        return res
    if op == "cmp":
        a = args[0]
        b = args[1] if len(args) > 1 else c
        return 1 if a < b else 0
    a = args[0]
    b = (args[1] if len(args) > 1 else c) % 8
    return ((a << b) | (a >> (8 - b))) % Q


def audit_3_live_simulations(new_cfgs):
    rng = random.Random(129_2026)
    Q = 256
    zeros = [item for item in new_cfgs if item[0] == "newMod8Zero_D1"]
    others = [item for item in new_cfgs if item[0] != "newMod8Zero_D1"]
    sample = rng.sample(zeros, 365) + others
    runs = 0
    for st, (aL, aS, vS, sp, sy, fp, fy) in sample:
        for _ in range(4):
            M = [8 * rng.randrange(Q // 8) for _ in range(Q)]
            cL, cS, cV, cP, cY = [rng.randrange(Q) for _ in range(5)]
            ttP, ttY = rng.randrange(16), rng.randrange(16)
            p = y = x = 0
            seen = set()
            for _step in range(120):
                ev = rng.randrange(4)
                if ev == 0:
                    a = {"c": cL, "p": p, "y": y, "x": x}[aL] % Q
                    seen.add(a % 8)
                    x = M[a]
                elif ev == 1:
                    a = {"c": cS, "p": p, "y": y, "x": x}[aS] % Q
                    v = {"c": cV, "p": p, "y": y, "x": x}[vS]
                    M[a] = v
                elif ev == 2:
                    p = eval_alu(fp, sp, p, y, x, cP, ttP, Q)
                else:
                    y = eval_alu(fy, sy, p, y, x, cY, ttY, Q)
            cap = 1 if st == "newMod8Zero_D1" else (2 if st == "newMod8TwoRes_D1" else 4)
            assert len(seen) <= cap, f"Violation on {st} {(aL,aS,vS,sp,sy,fp,fy)}: {seen}"
            runs += 1
    print(f"[OK] Audit 3: Live adversarial mod-8 simulations passed ({len(sample)} configs, {runs} runs, 0 violations).")
    print("\nALL 3 AUDITS PASSED.")


if __name__ == "__main__":
    cfgs = audit_1_static_and_exhaustive()
    audit_2_bitwise_mod8_algebra()
    audit_3_live_simulations(cfgs)
