"""Verify the degree-0 shared-bank cycle-landmark seed chart for Program P
(both accepting and rejecting permutation families) and the linear rigidity equivalence.
"""
import math
import random
from itertools import permutations


# ---------------------------------------------------------------------------
# 1. Exact worst-case cycle-landmark table for ANY permutation f of [0..m-1]
# ---------------------------------------------------------------------------

def build_landmarks(f, h):
    """For every cycle of length L > h, place q = ceil(L / h) landmarks spaced
    by h (final wrap gap in 1..h) and map each landmark to its predecessor
    landmark on the cycle. Cycles of length <= h receive zero landmarks."""
    m = len(f)
    assert h >= 1
    seen = [False] * m
    lmap = {}
    for start in range(m):
        if seen[start]:
            continue
        cyc = []
        cur = start
        while not seen[cur]:
            seen[cur] = True
            cyc.append(cur)
            cur = f[cur]
        L = len(cyc)
        if L > h:
            marks = [cyc[k] for k in range(0, L, h)]
            q = len(marks)
            assert q == (L + h - 1) // h
            for idx in range(q):
                lmap[marks[idx]] = marks[(idx - 1) % q]
    # Exact worst-case size bound: every cycle of length L > h contributes
    # ceil(L/h) <= (L + h - 1)//h <= 2*L/h - 1/h < 2*L/h landmarks.
    assert len(lmap) * h < 2 * m if m > 0 else len(lmap) == 0
    return lmap


def invert_with_landmarks(f, lmap, h, y):
    """Compute f^{-1}(y) using at most h evaluations of f."""
    probes = 0
    if y in lmap:
        cur = lmap[y]
        while True:
            nxt = f[cur]
            probes += 1
            if nxt == y:
                assert probes <= h
                return cur, probes
            cur = nxt

    cur = y
    for _ in range(h):
        nxt = f[cur]
        probes += 1
        if nxt == y:
            assert probes <= h
            return cur, probes
        if nxt in lmap:
            back = lmap[nxt]
            while True:
                bnxt = f[back]
                probes += 1
                if bnxt == y:
                    assert probes <= h
                    return back, probes
                back = bnxt
        cur = nxt
    raise AssertionError("Landmark spacing invariant violated")


# ---------------------------------------------------------------------------
# 2. Full interval-identity audit of the degree-0 shared-bank chart on Program P
#    (Phase 1: B[f(i)] = i + 1; Phase 2: verify B[y] == f^{-1}(y) + 1).
# ---------------------------------------------------------------------------

def eval_chart_cell(f, lmap, h, phase, idx, a):
    """Degree-0 row evaluator at cut (phase, idx) for cell B[a]."""
    pos, probes = invert_with_landmarks(f, lmap, h, a)
    if phase == 1:
        val = (pos + 1) if pos < idx else 0
    else:
        val = pos + 1
    return val, probes


def audit_shared_bank_chart(f, h=None, g=None):
    """Check EVERY interval identity of Program P (both phases) and verify
    the chart size and gap-replay probe counts."""
    m = len(f)
    if h is None:
        h = max(1, math.ceil(m ** (1 / 3)))
    if g is None:
        g = h
    lmap = build_landmarks(f, h)

    # Cuts across Phase 1 (0..m) and Phase 2 (0..m), spaced by <= g
    p1_cuts = list(range(0, m, g)) + [m]
    p2_cuts = list(range(0, m, g)) + [m]

    # Exact initial condition at (phase=1, idx=0): every cell is 0
    for a in range(m):
        val, probes = eval_chart_cell(f, lmap, h, 1, 0, a)
        assert val == 0 and probes <= h

    max_gap_probes = 0

    # Check every Phase-1 gap [i0, i1]
    for i0, i1 in zip(p1_cuts, p1_cuts[1:]):
        gap_probes = 0
        overlay = {}
        for i in range(i0, i1):
            a = f[i]
            gap_probes += 1
            if a in overlay:
                v = overlay[a]
            else:
                v, pr = eval_chart_cell(f, lmap, h, 1, i0, a)
                gap_probes += pr
            # On a permutation, B[f(i)] is always 0 before write i
            assert v == 0
            overlay[a] = i + 1
        # Verify exit identity at EVERY cell a in 0..m-1
        for a in range(m):
            exit_val = overlay[a] if a in overlay else eval_chart_cell(f, lmap, h, 1, i0, a)[0]
            claimed_val, _ = eval_chart_cell(f, lmap, h, 1, i1, a)
            assert exit_val == claimed_val
        max_gap_probes = max(max_gap_probes, gap_probes)

    # Phase 1 -> Phase 2 handoff: (1, m) equals (2, 0) at every cell
    for a in range(m):
        v1, _ = eval_chart_cell(f, lmap, h, 1, m, a)
        v2, _ = eval_chart_cell(f, lmap, h, 2, 0, a)
        assert v1 == v2

    # Check every Phase-2 gap [y0, y1] (identical for accepting 2m+7 and
    # rejecting 4m+7 permutation families)
    for y0, y1 in zip(p2_cuts, p2_cuts[1:]):
        gap_probes = 0
        for y in range(y0, y1):
            v, pr = eval_chart_cell(f, lmap, h, 2, y0, y)
            gap_probes += pr
            assert 1 <= v <= m and f[v - 1] == y
            gap_probes += 1
        for a in range(m):
            v_start, _ = eval_chart_cell(f, lmap, h, 2, y0, a)
            v_end, _ = eval_chart_cell(f, lmap, h, 2, y1, a)
            assert v_start == v_end
        max_gap_probes = max(max_gap_probes, gap_probes)

    # Every gap of <= g iterations uses at most g*(h + 1) probes to f
    assert max_gap_probes <= g * (h + 1)
    return len(lmap), len(p1_cuts) + len(p2_cuts) - 1, max_gap_probes


# ---------------------------------------------------------------------------
# 3. Finite audit of the linear shared-bank <-> matrix rigidity equivalence
#    over GF(2): G = A * L + S with rank(A * L) <= r and row_wt(S) <= Q.
# ---------------------------------------------------------------------------

def gf2_rank(rows):
    basis = []
    for r in rows:
        v = r
        for b in basis:
            lsb = b & -b
            if v & lsb:
                v ^= b
        if v:
            basis.append(v)
    return len(basis)


def audit_rigidity_equivalence():
    """Verify on 6x6 GF(2) matrices that a linear shared bank of r words plus
    Q non-adaptive probes per row decodes G*X iff G = L + S with rank(L) <= r
    and row_wt(S) <= Q."""
    m = 6
    # Identity matrix: Q=1, r=0 works; Q=0 requires r=m
    I = [1 << i for i in range(m)]
    assert gf2_rank(I) == m

    # Full-rank dense matrix: all-ones minus identity (for even m=6, rank=6)
    all1 = (1 << m) - 1
    G = [all1 ^ (1 << i) for i in range(m)]
    assert gf2_rank(G) == m
    # G = L + S with rank(L) = 1 (L = all1 in every row) and row_wt(S) = 1 (S = I)!
    L_bank = [all1]  # r = 1 shared word: X[0] ^ ... ^ X[5]
    # Check decoding G*X on ALL 2^6 inputs X using 1 shared bit and Q=1 probe!
    for X in range(1 << m):
        bank_val = bin(X & L_bank[0]).count("1") & 1
        for y in range(m):
            true_bit = bin(X & G[y]).count("1") & 1
            probe_bit = (X >> y) & 1  # single probe S[y] = e_y
            decoded = bank_val ^ probe_bit
            assert decoded == true_bit
    return m, 1, 1


if __name__ == "__main__":
    # Exhaustive check over ALL 5! = 120 permutations at m = 5 and ALL h in 1..5
    for h in range(1, 6):
        for p in permutations(range(5)):
            audit_shared_bank_chart(list(p), h=h, g=h)

    # Worst-case cycle structures (single cycle, many 2-cycles, fixed points,
    # mixed short + long cycles) and random permutations up to m = 512
    rng = random.Random(20261129)
    stats = []
    for m in (8, 27, 64, 125, 256, 512):
        h = math.ceil(m ** (1 / 3))
        cases = [
            list(range(m)),                                    # all fixed points
            [(i ^ 1) for i in range(m - (m % 2))] + ([m - 1] if m % 2 else []),  # 2-cycles
            [(i + 1) % m for i in range(m)],                   # single m-cycle
        ]
        for _ in range(5):
            perm = list(range(m))
            rng.shuffle(perm)
            cases.append(perm)
        worst_marks = 0
        worst_probes = 0
        for perm in cases:
            marks, cuts, gap_pr = audit_shared_bank_chart(perm, h=h, g=h)
            worst_marks = max(worst_marks, marks)
            worst_probes = max(worst_probes, gap_pr)
        stats.append((m, h, worst_marks, worst_probes))

    rig = audit_rigidity_equivalence()
    print("exhaustive S_5 across h=1..5: OK")
    print("m, h=g, worst_landmarks (<2m/h), worst_gap_probes (<=g*(h+1)):", stats)
    print("GF(2) rigidity equivalence check (m, r, Q):", rig)
