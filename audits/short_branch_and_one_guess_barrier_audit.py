#!/usr/bin/env python3
"""
Independent adversarial audit for Wave 23 Unrestricted-RAM Moonshot #1 (Batch 146):
  lean/ShortBranchVerificationAndOneGuessBarrier.lean
  notes/short-branch-verification-and-one-guess-barrier.md

Checks:
  1. Static hygiene & clean Lean 4.19.0 core compilation (zero imports/sorry/admit/axiom/warnings).
  2. Live Moser–Scheder greedy covering-code construction on {0,1}^3, {0,1}^6, {0,1,2}^3, {0,1,2}^6
     verifying step-by-step exact pure-Nat decay R' * |C| <= R * (|C| - V) + 27^d binomial peak (d=1..30).
  3. Live end-to-end Moser–Scheder short-branch 3-SAT simulation across 200 random planted 3-CNFs:
     high-degree census, disjoint width-3 batching with 6-center ternary cover, Hamming drop >= 1,
     maximal-set pinning -> width <= 2 invariant, and single-bit repair recovery (200/200).
  4. Live signed downward descent & constructive cutoff-failure extraction on BOTH verdicts separately.
"""

from __future__ import annotations

import itertools
import math
import random
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean")
LEAN_FILE = ROOT / "lean" / "ShortBranchVerificationAndOneGuessBarrier.lean"


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def check1_static_and_lean_compile() -> int:
    raw = LEAN_FILE.read_text(encoding="utf-8")
    nlines = len(raw.splitlines())
    code = strip_lean_comments(raw)
    for pat, label in [
        (r"^\s*import\b", "import"),
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bLean\.ofReduceBool\b", "Lean.ofReduceBool"),
        (r"\bClassical\.", "Classical.*"),
    ]:
        assert not re.search(pat, code, flags=re.MULTILINE), f"Forbidden {label} found!"

    proc = subprocess.run(
        [str(LEAN_BIN), str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Lean compile failed:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stdout.strip() == "" and proc.stderr.strip() == "", (
        f"Unexpected Lean output/warnings:\n{proc.stdout}\n{proc.stderr}"
    )
    print(
        f"[OK] Check 1: {LEAN_FILE.name} ({nlines:,} lines) compiled cleanly in pure Lean 4.19.0 core "
        "(0 imports, 0 sorry/admit/axiom/native_decide/Classical, 0 warnings)."
    )
    return nlines


def hamming(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(a, b))


def greedy_cover(q: int, b: int, radius: int) -> tuple[list[tuple[int, ...]], int]:
    universe = list(itertools.product(range(q), repeat=b))
    C = len(universe)
    # Exact ball size V
    V = sum(math.comb(b, i) * ((q - 1) ** i) for i in range(radius + 1))
    uncovered = set(universe)
    centers: list[tuple[int, ...]] = []
    # Precompute neighbor lists for fast greedy selection
    balls = {c: {u for u in universe if hamming(c, u) <= radius} for c in universe}
    while uncovered:
        R = len(uncovered)
        best_c = max(universe, key=lambda c: len(balls[c] & uncovered))
        covered_now = len(balls[best_c] & uncovered)
        assert R * V <= covered_now * C, "Averaging bound violated!"
        uncovered -= balls[best_c]
        R_next = len(uncovered)
        assert R_next * C <= R * (C - V), "Pure-Nat decay violated!"
        centers.append(best_c)
    # Verify complete coverage
    for u in universe:
        assert any(hamming(c, u) <= radius for c in centers)
    return centers, V


def check2_greedy_covers_and_binomial_peak() -> None:
    configs = [(2, 3, 1), (2, 6, 2), (3, 3, 1), (3, 6, 2)]
    summary = []
    for q, b, rad in configs:
        centers, V = greedy_cover(q, b, rad)
        C = q ** b
        # Pure-Nat theoretical T: smallest T with C * (C - V)^T < C^T
        T = 1
        while C * ((C - V) ** T) >= C ** T:
            T += 1
        assert len(centers) <= T
        summary.append(f"q={q},b={b},r={rad}: |cover|={len(centers)}<=T={T}")

    # Verify exact 27^d peak & (4/3)^{3d} product rate for d = 1..30
    for d in range(1, 31):
        c3dd = math.comb(3 * d, d)
        assert 27 ** d <= (3 * d + 1) * c3dd * (4 ** d)
        assert (2 ** (3 * d)) * (2 ** d) * (27 ** d) <= (3 * d + 1) * c3dd * (4 ** (3 * d))
    # Verify sharp entropy bracket 53/22 < 1/log2(4/3) < 70/29
    assert 4 ** 53 < (2 ** 22) * (3 ** 53)
    assert (2 ** 29) * (3 ** 70) < 4 ** 70
    print(
        f"[OK] Check 2: Moser–Scheder greedy covers verified ({'; '.join(summary)}) "
        "and exact 27^d / (4/3)^{3d} peak bounds verified for d = 1..30."
    )


def eval_lit(x: dict[int, bool], lit: tuple[int, bool]) -> bool:
    v, neg = lit
    return (not x[v]) if neg else x[v]


def eval_clause(x: dict[int, bool], cl: list[tuple[int, bool]]) -> bool:
    return any(eval_lit(x, l) for l in cl)


def check3_short_branch_3sat_simulation() -> None:
    rng = random.Random(2026146)
    cover3 = [(0, 0, 0), (0, 1, 1), (1, 2, 2), (2, 0, 2), (2, 1, 0), (1, 2, 1)]
    # Exhaustive check of all 343 nonempty target-true-literal triples for b=3
    for m0 in range(1, 8):
        for m1 in range(1, 8):
            for m2 in range(1, 8):
                best_gain = max(
                    (1 if ((m0 >> c[0]) & 1) else -1)
                    + (1 if ((m1 >> c[1]) & 1) else -1)
                    + (1 if ((m2 >> c[2]) & 1) else -1)
                    for c in cover3
                )
                assert best_gain >= 1

    # End-to-end simulation on 200 random planted 3-CNFs
    bin_cover3 = [(0, 0, 0), (1, 1, 1)]  # radius-1 cover of {0,1}^3
    total_batches = 0
    total_repairs = 0
    for trial in range(200):
        n = rng.choice([18, 21, 24, 27, 30])
        xstar = {v: rng.choice([False, True]) for v in range(n)}
        num_clauses = 4 * n
        F: list[list[tuple[int, bool]]] = []
        for _ in range(num_clauses):
            vs = rng.sample(range(n), 3)
            cl = [(v, rng.choice([False, True])) for v in vs]
            if not eval_clause(xstar, cl):
                idx = rng.randrange(3)
                v, neg = cl[idx]
                cl[idx] = (v, not neg)
            assert eval_clause(xstar, cl)
            F.append(cl)

        # Degree census check
        deg = {v: 0 for v in range(n)}
        for cl in F:
            for v, _ in cl:
                deg[v] += 1
        D = max(1, int((3 * num_clauses / n) * math.log2(n + 2)))
        high_deg = [v for v in range(n) if deg[v] > D]
        assert len(high_deg) * (D + 1) <= 3 * num_clauses

        # Pick binary covering-code center on blocks of 3 -> distance <= n/3
        x = {}
        for blk in range(0, n, 3):
            target = tuple(int(xstar[blk + i]) for i in range(3))
            chosen = min(bin_cover3, key=lambda c: hamming(c, target))
            assert hamming(chosen, target) <= 1
            for i in range(3):
                x[blk + i] = bool(chosen[i])

        R = n // 3
        dist = sum(x[v] != xstar[v] for v in range(n))
        assert dist <= R

        # Phase 1: Disjoint width-3 clause batching (b = 3, d = 1)
        batches = 0
        while True:
            used_vars: set[int] = set()
            batch: list[list[tuple[int, bool]]] = []
            for cl in F:
                if not eval_clause(x, cl):
                    cvs = {v for v, _ in cl}
                    if not (cvs & used_vars):
                        batch.append(cl)
                        used_vars |= cvs
                        if len(batch) == 3:
                            break
            if len(batch) < 3:
                break
            assert dist >= 3, "Batch implies dist >= b!"
            coord_star = tuple(
                next(j for j in range(3) if eval_lit(xstar, cl[j])) for cl in batch
            )
            c = min(cover3, key=lambda cw: hamming(cw, coord_star))
            assert hamming(c, coord_star) <= 1
            old_dist = dist
            for i in range(3):
                v_flip = batch[i][c[i]][0]
                x[v_flip] = not x[v_flip]
            dist = sum(x[v] != xstar[v] for v in range(n))
            assert dist + 1 <= old_dist, "Disjoint batch Hamming drop violated!"
            batches += 1
        total_batches += batches

        # Phase 2: Pin variables of maximal disjoint false 3-clause set (< 9 variables)
        pin: dict[int, bool] = {}
        for cl in batch:
            for v, _ in cl:
                pin[v] = xstar[v]
        assert len(pin) < 9

        # Verify width <= 2 invariant on all remaining false residual clauses
        def restrict(F_in: list[list[tuple[int, bool]]], p: dict[int, bool]) -> list[list[tuple[int, bool]]]:
            out = []
            for cl in F_in:
                if any((v in p) and ((not p[v]) if neg else p[v]) for v, neg in cl):
                    continue
                res = [(v, neg) for v, neg in cl if v not in p]
                out.append(res)
            return out

        rem_budget = R - batches
        unpinned_dist = sum((v not in pin) and (x[v] != xstar[v]) for v in range(n))
        assert unpinned_dist <= rem_budget

        # Terminal single-bit repair
        bits_used = 0
        while True:
            F_res = restrict(F, pin)
            false_cls = [cl for cl in F_res if not eval_clause(x, cl)]
            if not false_cls:
                break
            for fc in false_cls:
                assert len(fc) <= 2, f"Width-<=2 invariant violated: {fc}"
            fc = false_cls[0]
            assert len(fc) >= 1
            if len(fc) == 1:
                v, neg = fc[0]
                pin[v] = not neg
            else:
                # Choose literal satisfied by xstar (1 bit)
                lit = next(l for l in fc if eval_lit(xstar, l))
                v, neg = lit
                pin[v] = not neg
                bits_used += 1
        assert bits_used <= rem_budget
        # Shared bit pool check (c3Bits = 3, d = 1)
        assert batches * 3 + (9 + bits_used) <= 9 + R + R * (3 - 1)
        x_out = {v: pin.get(v, x[v]) for v in range(n)}
        assert all(eval_clause(x_out, cl) for cl in F)
        total_repairs += bits_used

    print(
        f"[OK] Check 3: 343/343 ternary gain checks + 200/200 live Moser–Scheder 3-SAT short-branch "
        f"recoveries passed ({total_batches} disjoint batches, {total_repairs} terminal repair bits, 0 failures)."
    )


def check4_signed_descent_and_one_guess_barrier() -> None:
    rng = random.Random(20261460)
    g_bot, g_top = 16, 200
    checked_clean = 0
    checked_viol = 0
    for val in (True, False):
        fb = not val
        for _ in range(100):
            base = rng.choice([True, False])
            # Case A: safe compiler (cutoffs only fire when predecessor verdict == !val)
            # Simulate backward from g_top to g_bot
            verdict = {g_top: base}
            cutoff = {}
            for g in range(g_top - 1, g_bot - 1, -1):
                if verdict[g + 1] == val:
                    c = False
                else:
                    c = rng.choice([True, False])
                cutoff[g] = c
                verdict[g] = fb if c else verdict[g + 1]
            assert verdict[g_bot] == base
            checked_clean += 1

            # Case B: arbitrary compiler where verdict[g_bot] != base -> constructive walk finds witness!
            verdict2 = {g_top: base}
            cut_len = {}
            cut_guess = {}
            for g in range(g_top - 1, g_bot - 1, -1):
                cl = rng.random() < 0.03
                cg = rng.random() < 0.03
                cut_len[g] = cl
                cut_guess[g] = cg
                verdict2[g] = fb if (cl or cg) else verdict2[g + 1]
            if verdict2[g_bot] != base:
                found = None
                for g in range(g_top - 1, g_bot - 1, -1):
                    if verdict2[g + 1] == base and verdict2[g] != base:
                        found = g
                        break
                assert found is not None
                assert verdict2[found + 1] == val
                assert cut_len[found] or cut_guess[found]
                checked_viol += 1

    assert checked_clean == 200 and checked_viol > 20
    print(
        f"[OK] Check 4: Signed downward descent verified ({checked_clean}/200 safe chains exact; "
        f"{checked_viol} failing chains constructively pinpointed explicit cutoff stage on both verdicts)."
    )


if __name__ == "__main__":
    check1_static_and_lean_compile()
    check2_greedy_covers_and_binomial_peak()
    check3_short_branch_3sat_simulation()
    check4_signed_descent_and_one_guess_barrier()
    print("[PASS] ALL 4 CHECKS FOR SHORT-BRANCH 3-SAT & ONE-GUESS COMPILER BARRIER PASSED!")
