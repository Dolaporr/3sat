#!/usr/bin/env python3
"""
4-Check Independent Audit for Batch 172:
lean/BatchedLastWritersAndPublicForwardProbes.lean
"""

import itertools
import math
import random
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "BatchedLastWritersAndPublicForwardProbes.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "fallingFact_ge_pow_sub",
    "forecast_recover_prefix",
    "forecast_code_injective",
    "injective_nat_card_le",
    "markov_low_degree_count",
    "half_positions_low_degree",
    "without_replacement_step_ineq",
    "without_replacement_survival_cleared",
    "injection_bits_lb",
    "bounded_error_bits_lb",
    "proper_unit_exact",
    "pinned_core_sat_iff_inv_even",
    "assignColors_append_prefix",
    "assignColors_recover_bits",
    "assignColors_nodup",
    "balanced_color_low_degree",
    "two_color_sat_pin_bits_lb",
    "adaptiveInvDecode_probes_le_2t",
    "adaptiveInvDecode_exact_and_probe_bound",
    "sample_adaptive_decode_6_verified",
    "batched_last_writers_package",
]

FORBIDDEN_PATTERNS = [
    r"(?m)^\s*import\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\.",
]


def check_1_purity():
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in FORBIDDEN_PATTERNS:
        m = re.search(pat, text)
        assert m is None, f"Forbidden pattern {pat!r} found: {m.group(0)!r}"
    for thm in REQUIRED_THEOREMS:
        assert re.search(rf"\btheorem\s+{re.escape(thm)}\b", text), f"Missing theorem {thm}"
    lines = text.count("\n")
    print(f"[CHECK 1 PASS] Pure Lean 4 core ({lines} lines), 0 imports, 0 forbidden tokens, {len(REQUIRED_THEOREMS)} key theorems present.")


def check_2_lean_compile():
    res = subprocess.run([LEAN_BIN, str(LEAN_FILE)], capture_output=True, text=True)
    assert res.returncode == 0, f"Lean compilation failed:\n{res.stdout}\n{res.stderr}"
    assert res.stdout.strip() == "" and res.stderr.strip() == "", (
        f"Unexpected Lean warnings/output:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )
    print("[CHECK 2 PASS] Lean 4.19.0 kernel verified with 0 errors and 0 warnings.")


def check_3_without_replacement_and_two_color():
    # Cleared without-replacement survival inequality across 100 (h, d, ell) triples
    checked = 0
    for h in range(4, 24, 2):
        for d in range(1, h // 2 + 1):
            for ell in range(0, h // 2 + 1):
                lhs = ((h - 2 * d) ** ell) * math.perm(h, ell)
                rhs = (h ** ell) * math.perm(h - d, ell)
                assert lhs <= rhs
                checked += 1

    # Online two-color prefix consistency and distinctness across all 2^6 = 64 6-bit patterns
    even_pos = [2 * i for i in range(6)]
    odd_pos = [2 * i + 1 for i in range(6)]

    def assign(bits):
        i = j = 0
        out = []
        for b in bits:
            if b == 0:
                out.append(even_pos[i]); i += 1
            else:
                out.append(odd_pos[j]); j += 1
        return out

    for bits in itertools.product((0, 1), repeat=6):
        pos = assign(bits)
        assert len(set(pos)) == 6
        assert [p % 2 for p in pos] == list(bits)
        # Prefix consistency check
        for cut in range(7):
            assert assign(bits[:cut]) == pos[:cut]
    print(f"[CHECK 3 PASS] Without-replacement survival ({checked} triples) & online 2-color prefix-consistency (all 64 6-bit patterns) verified.")


def build_cycle_marks(perm, t):
    n = len(perm)
    visited = [False] * n
    is_mark = [False] * n
    prev_mark = [0] * n
    for start in range(n):
        if visited[start]:
            continue
        cyc = []
        cur = start
        while not visited[cur]:
            visited[cur] = True
            cyc.append(cur)
            cur = perm[cur]
        L = len(cyc)
        if L > t:
            marks = [cyc[idx] for idx in range(0, L, t)]
            for idx, u in enumerate(marks):
                is_mark[u] = True
                prev_mark[u] = marks[(idx - 1) % len(marks)]
    return is_mark, prev_mark


def adaptive_decode(perm, is_mark, prev_mark, t, y):
    if is_mark[y]:
        cur = prev_mark[y]
        for p in range(1, t + 1):
            nxt = perm[cur]
            if nxt == y:
                return cur, p
            cur = nxt
        raise AssertionError("Phase 2 missed marked target")
    cur = y
    for p1 in range(1, t + 1):
        nxt = perm[cur]
        if nxt == y:
            return cur, p1
        if is_mark[nxt]:
            cur2 = prev_mark[nxt]
            for p2 in range(1, t + 1):
                nxt2 = perm[cur2]
                if nxt2 == y:
                    return cur2, p1 + p2
                cur2 = nxt2
            raise AssertionError("Phase 2 missed unmarked target")
        cur = nxt
    raise AssertionError("Phase 1 missed cycle and marks")


def check_4_adaptive_cycle_marking():
    # Exhaustive check across ALL permutations of size 1..6 (873 perms) and ALL gaps t = 1..n!
    queries = 0
    for n in range(1, 7):
        for perm in itertools.permutations(range(n)):
            inv = [0] * n
            for i, p in enumerate(perm):
                inv[p] = i
            for t in range(1, n + 1):
                is_mark, prev_mark = build_cycle_marks(perm, t)
                for y in range(n):
                    got, probes = adaptive_decode(perm, is_mark, prev_mark, t, y)
                    assert got == inv[y] and probes <= 2 * t
                    queries += 1
    print(f"[CHECK 4 PASS] Adaptive cycle-marking inverse decoder verified exhaustively on all permutations n=1..6 ({queries:,} queries, <= 2t probes each).")


if __name__ == "__main__":
    check_1_purity()
    check_2_lean_compile()
    check_3_without_replacement_and_two_color()
    check_4_adaptive_cycle_marking()
    print("ALL 4 CHECKS PASSED.")
