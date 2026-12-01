#!/usr/bin/env python3
"""
4-Check Independent Audit for Batch 171:
lean/PriceInequalityAndTableReadingDualCeiling.lean
"""

import itertools
import random
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "PriceInequalityAndTableReadingDualCeiling.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "rank2_is_ghz_restriction",
    "w_degeneration_exact",
    "bernoulli_nat",
    "asymptotic_poly_domination_nat",
    "frobenius_iso_f4_exact",
    "quad_ext_spectral_eq_ghz",
    "f2_all_256_tensors_classified",
    "f2_every_tensor_covered",
    "dual_all_ghz_maximizes_rhs",
    "dual_certificate_reduces_to_topology",
    "benesK22_counts_closed_form",
    "benesK22_r8_benchmark",
    "path_triangle_ineq",
    "cyclic_shift_averaging_exists_hub",
    "k22_switch_edge_disjoint_bound",
    "theorem_C_primal",
    "theorem_C_dual",
    "theorem_C_gadgets",
    "two_vertex_lemma_a_fails",
    "three_elem_sumset_is_subspace",
    "four_elem_non_subspace_exists",
    "price_and_dual_ceiling_package",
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


def check_3_f2_classification_and_f4_iso():
    # Independently verify all 256 2x2x2 F2 tensors
    rank1 = set()
    for u in (1, 2, 3):
        for v in (1, 2, 3):
            for w in (1, 2, 3):
                t = 0
                for i in (0, 1):
                    for j in (0, 1):
                        for k in (0, 1):
                            if ((u >> i) & 1) and ((v >> j) & 1) and ((w >> k) & 1):
                                t |= 1 << (4 * i + 2 * j + k)
                rank1.add(t)
    assert len(rank1) == 27
    rank_le2 = {0} | rank1 | {a ^ b for a in rank1 for b in rank1}
    assert len(rank_le2) == 190

    gl2 = [
        ((1, 0), (0, 1)),
        ((0, 1), (1, 0)),
        ((1, 1), (0, 1)),
        ((1, 0), (1, 1)),
        ((1, 1), (1, 0)),
        ((0, 1), (1, 1)),
    ]

    def apply_abc(A, B, C, t):
        out = 0
        for i in (0, 1):
            for j in (0, 1):
                for k in (0, 1):
                    s = 0
                    for a in (0, 1):
                        for b in (0, 1):
                            for c in (0, 1):
                                if (t >> (4 * a + 2 * b + c)) & 1:
                                    s ^= A[i][a] & B[j][b] & C[k][c]
                    if s:
                        out |= 1 << (4 * i + 2 * j + k)
        return out

    code_W = (1 << 1) | (1 << 2) | (1 << 4)
    code_M = (1 << 0) | (1 << 3) | (1 << 5) | (1 << 6) | (1 << 7)
    orb_W = {apply_abc(A, B, C, code_W) for A in gl2 for B in gl2 for C in gl2}
    orb_M = {apply_abc(A, B, C, code_M) for A in gl2 for B in gl2 for C in gl2}
    assert len(orb_W) == 54 and len(orb_M) == 12
    assert rank_le2.isdisjoint(orb_W) and rank_le2.isdisjoint(orb_M) and orb_W.isdisjoint(orb_M)
    assert (rank_le2 | orb_W | orb_M) == set(range(256))
    print("[CHECK 3 PASS] Exhaustive 256/256 F2 tensor classification verified: 1+27+162+54(W)+12(M_F4) = 256, 0 unclassified.")


def check_4_benes_k22_and_sumset_minimum():
    # Check G_r closed-form counts for m = 1..6 and cyclic-shift averaging on 50 random metrics
    for m in range(1, 7):
        r = 1 << m
        sw = (1 << (m - 1)) * (2 * m - 1)
        verts = r + 4 * sw
        edges_p = r + 4 * sw + (2 * m - 2) * r
        edges_d = edges_p + r
        assert verts == r * (4 * m - 1)
        assert edges_p == r * (6 * m - 3)
        assert edges_d == r * (6 * m - 2)
        if m == 3:
            assert (sw, verts, edges_p, edges_d) == (20, 88, 120, 128)

    # Check cyclic-shift hub averaging on 50 random Euclidean-like integer metrics at r = 8
    rng = random.Random(171)
    for _ in range(50):
        r = 8
        xs = [(rng.randint(0, 50), rng.randint(0, 50)) for _ in range(r)]
        os = [(rng.randint(0, 50), rng.randint(0, 50)) for _ in range(r)]
        d = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1])
        B = max(sum(d(xs[i], os[(i + s) % r]) for i in range(r)) for s in range(r))
        assert min(sum(d(xs[i], os[j]) for i in range(r)) for j in range(r)) <= B

    # Check every 3-element subset of F_2^4 has B+B a subspace, while 4-sets include 1680 non-subspaces
    subspace_3_fails = 0
    for B in itertools.combinations(range(16), 3):
        S = {a ^ b for a in B for b in B}
        if not all((x ^ y) in S for x in S for y in S):
            subspace_3_fails += 1
    assert subspace_3_fails == 0
    non_sub_4 = sum(
        1 for B in itertools.combinations(range(16), 4)
        for S in [{a ^ b for a in B for b in B}]
        if not all((x ^ y) in S for x in S for y in S)
    )
    assert non_sub_4 == 1680
    print(f"[CHECK 4 PASS] G_r counts, 50 cyclic-shift metric averagings, 3-set subspace proof (0 fails), & w=4 4-set census ({non_sub_4} non-subspaces) verified.")


if __name__ == "__main__":
    check_1_purity()
    check_2_lean_compile()
    check_3_f2_classification_and_f4_iso()
    check_4_benes_k22_and_sumset_minimum()
    print("ALL 4 CHECKS PASSED.")
