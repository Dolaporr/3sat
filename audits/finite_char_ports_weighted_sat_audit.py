#!/usr/bin/env python3
"""
4-Check Independent Audit for Batch 173:
lean/FiniteCharacteristicPortsAndWeightedSat.lean
"""

import itertools
import random
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "FiniteCharacteristicPortsAndWeightedSat.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "evalCNF_negUnits_eq_not_clause",
    "disjoint_leaf_partition_exact",
    "weighted_sat_sum_over_leaves",
    "copyTree_vertices_plus_one_eq_leaves",
    "copyTree_unique_labeling",
    "leaf_network_contraction_exact",
    "leaf_network_volume_bound",
    "weighted_sat_is_multilinear_poly",
    "unsat_weighted_count_zero",
    "evalML_split_top",
    "linear_root_count_le_one",
    "multilinear_schwartz_zippel",
    "schwartz_zippel_one_fourth_error",
    "fair_bit_domain_size_ge_4v",
    "subexp_ports_exponent_gap",
    "ports_or_no_ports_dichotomy",
    "sample_f5_weighted_sat_roots",
    "finite_char_ports_weighted_sat_package",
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


def eval_clause(mask, clause):
    return any((((mask >> v) & 1) == 1) == pos for v, pos in clause)


def eval_cnf(mask, cnf):
    return all(eval_clause(mask, c) for c in cnf)


def weighted_count(v, cnf, z, p):
    total = 0
    for mask in range(1 << v):
        if eval_cnf(mask, cnf):
            w = 1
            for i in range(v):
                if (mask >> i) & 1:
                    w = (w * z[i]) % p
            total = (total + w) % p
    return total


def check_3_disjoint_leaf_and_schwartz_zippel():
    rng = random.Random(173)
    # Test 30 random 3-CNFs on v = 4 variables with depth-2 disjoint-leaf branching over F_5 and F_7
    for p in (5, 7):
        for _ in range(15):
            v = 4
            cnf = [
                [(rng.randrange(v), rng.choice([True, False])) for _ in range(3)]
                for _ in range(6)
            ]
            c1 = [(rng.randrange(v), rng.choice([True, False])) for _ in range(2)]
            c2 = [(rng.randrange(v), rng.choice([True, False])) for _ in range(2)]
            neg = lambda cl: [[(var, not pos)] for var, pos in cl]
            leaves = [
                [c1, c2] + cnf,
                [c1] + neg(c2) + cnf,
                neg(c1) + [c2] + cnf,
                neg(c1) + neg(c2) + cnf,
            ]
            # Exact disjoint partition on all 16 assignments
            for mask in range(1 << v):
                cnt = sum(1 for L in leaves if eval_cnf(mask, L))
                assert cnt == (1 if eval_cnf(mask, cnf) else 0)
            z = [rng.randrange(p) for _ in range(v)]
            assert weighted_count(v, cnf, z, p) == sum(weighted_count(v, L, z, p) for L in leaves) % p

    # Exhaustive Schwartz-Zippel check over F_5 (q = 5) on 20 random satisfiable 3-variable CNFs
    p = 5
    v = 3
    for _ in range(20):
        cnf = [
            [(rng.randrange(v), rng.choice([True, False])) for _ in range(3)]
            for _ in range(4)
        ]
        is_sat = any(eval_cnf(m, cnf) for m in range(1 << v))
        roots = sum(
            1 for z in itertools.product(range(p), repeat=v)
            if weighted_count(v, cnf, z, p) == 0
        )
        if is_sat:
            assert roots <= v * (p ** (v - 1))
        else:
            assert roots == p ** v
    print("[CHECK 3 PASS] Disjoint-leaf weighted-SAT partition (30 random 3-CNFs over F_5, F_7) & exhaustive Schwartz-Zippel (20 CNFs over F_5^3) verified.")


def check_4_exponents_and_fair_bits():
    for eta_den in range(2, 25):
        for eta_num in range(1, eta_den):
            a_num, a_den = eta_num, 8 * eta_den
            assert 4 * a_num < a_den
            assert (a_den + 4 * a_num) * (eta_den - eta_num) < a_den * eta_den
    for v in range(1, 50):
        Q = 8 * (v + 1)
        q = 1 << (Q.bit_length() - 1)
        assert q <= Q < 2 * q
        assert 4 * (v + 1) <= q
    print("[CHECK 4 PASS] Subexponential (1+4alpha)(1-eta)<1 exponent gap & fair-bit extension domain size >= 4(v+1) verified.")


if __name__ == "__main__":
    check_1_purity()
    check_2_lean_compile()
    check_3_disjoint_leaf_and_schwartz_zippel()
    check_4_exponents_and_fair_bits()
    print("ALL 4 CHECKS PASSED.")
