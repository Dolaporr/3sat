#!/usr/bin/env python3
"""
4-Check Independent Audit for Batch 167:
lean/ListDistinctnessTechniqueCeilingAndBenesRouting.lean
"""

import itertools
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "ListDistinctnessTechniqueCeilingAndBenesRouting.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "f3_perm_mul_entry",
    "f3_perm_restriction_eq_wire_product",
    "perm_destination_uniform_bijection",
    "f3CodeEqMat_factors_rank3",
    "four_vectors_in_z3_dependent",
    "bitPairEqMat_no_rank3_factorization",
    "trivalentSwitchTensor_pass",
    "trivalentSwitchTensor_swap",
    "trivalentSwitchTensor_eq_switchGadget",
    "involution_no_cross_hit",
    "involution_orbit_disjoint",
    "twoColorInvolutions_spec",
    "benes_counts_closed_form",
    "benes_r4_r8_benchmarks",
    "benes_rearrangeable_all_pow2",
    "no_ports_technique_ceiling",
    "char3_cell_indicator_exact",
    "char3_cell_selector_expansion",
    "char3_cell_choices_benchmarks",
    "ports_branch_tag_ceiling",
    "one_hot_tag_wire_obstruction",
    "route_a_threshold_comparison",
    "list_distinctness_ceiling_package",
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


def two_color_involutions(n, alpha, beta):
    color = [None] * n
    for s in range(n):
        if color[s] is not None:
            continue
        cur = s
        c = False
        while color[cur] is None:
            color[cur] = c
            cur = alpha[cur] if not c else beta[cur]
            c = not c
    for x in range(n):
        assert color[alpha[x]] != color[x]
        assert color[beta[x]] != color[x]
    return color


def build_benes_route(perm):
    """Constructive Beneš routing via alternating involution 2-coloring (matches Lean proof)."""
    r = len(perm)
    if r == 1:
        return ("wire",)
    if r == 2:
        return ("single", perm[0] == 1)
    inv = [0] * r
    for i, p in enumerate(perm):
        inv[p] = i
    alpha = [x ^ 1 for x in range(r)]
    beta = [inv[perm[x] ^ 1] for x in range(r)]
    col = two_color_involutions(r, alpha, beta)
    out_col = [col[inv[y]] for y in range(r)]
    half = r // 2
    in_sw = [col[2 * k] for k in range(half)]
    out_sw = [out_col[2 * l] for l in range(half)]
    top_perm = [perm[2 * k if not col[2 * k] else 2 * k + 1] // 2 for k in range(half)]
    bot_perm = [perm[2 * k if col[2 * k] else 2 * k + 1] // 2 for k in range(half)]
    return ("layer", in_sw, build_benes_route(top_perm), build_benes_route(bot_perm), out_sw)


def switch_gadget(sw, u, v):
    u1 = (u ^ v) if sw else u
    v1 = (v ^ u1) if sw else v
    u2 = (u1 ^ v1) if sw else u1
    return u2, v1


def eval_benes(cfg, vec):
    tag = cfg[0]
    if tag == "wire":
        return list(vec)
    if tag == "single":
        u, v = switch_gadget(cfg[1], vec[0], vec[1])
        return [u, v]
    _, in_sw, top_cfg, bot_cfg, out_sw = cfg
    half = len(in_sw)
    after_in = [0] * (2 * half)
    for k in range(half):
        a, b = switch_gadget(in_sw[k], vec[2 * k], vec[2 * k + 1])
        after_in[2 * k] = a
        after_in[2 * k + 1] = b
    top_out = eval_benes(top_cfg, [after_in[2 * k] for k in range(half)])
    bot_out = eval_benes(bot_cfg, [after_in[2 * k + 1] for k in range(half)])
    before_out = [top_out[y // 2] if y % 2 == 0 else bot_out[y // 2] for y in range(2 * half)]
    out = [0] * (2 * half)
    for l in range(half):
        a, b = switch_gadget(out_sw[l], before_out[2 * l], before_out[2 * l + 1])
        out[2 * l] = a
        out[2 * l + 1] = b
    return out


def check_3_benes_and_trivalent_switch():
    # Exact Z-tensor contraction of the 6-vertex trivalent switch gadget
    for sw in (False, True):
        for u in (0, 1):
            for v in (0, 1):
                for u2 in (0, 1):
                    for v2 in (0, 1):
                        total = 0
                        for a1, b1, a2, b2 in itertools.product((0, 1), repeat=4):
                            s1 = sum((1 if (v == b1 == bc) else 0) * (1 if (a1 == ((u ^ bc) if sw else u)) else 0) for bc in (0, 1))
                            s2 = sum((1 if (a1 == a2 == ac) else 0) * (1 if (b2 == ((b1 ^ ac) if sw else b1)) else 0) for ac in (0, 1))
                            s3 = sum((1 if (b2 == v2 == bc) else 0) * (1 if (u2 == ((a2 ^ bc) if sw else a2)) else 0) for bc in (0, 1))
                            total += s1 * s2 * s3
                        exp = 1 if ((u2, v2) == ((v, u) if sw else (u, v))) else 0
                        assert total == exp

    # Exhaustive Beneš rearrangeability at r = 4 (24 permutations) and r = 8 (40,320 permutations)
    for m in (2, 3):
        r = 1 << m
        stages = 2 * m - 1
        switches = (1 << (m - 1)) * stages
        verts = 3 * r * stages
        assert (r, stages, switches, verts) in ((4, 3, 6, 36), (8, 5, 20, 120))
        basis = [1 << i for i in range(r)]  # bit-parallel test across all r bit wires simultaneously
        count = 0
        for perm in itertools.permutations(range(r)):
            cfg = build_benes_route(perm)
            # Test on bitmasks (each bit position routes independently via XOR/pass!)
            out = eval_benes(cfg, basis)
            inv = [0] * r
            for i, p in enumerate(perm):
                inv[p] = i
            assert out == [basis[inv[y]] for y in range(r)]
            count += 1
        assert count == (24 if m == 2 else 40320)
    print("[CHECK 3 PASS] 6-vertex trivalent Z-tensor switch & constructive Beneš verified exhaustively at r=4 (24/24, 36 verts) and r=8 (40,320/40,320, 120 verts).")


def check_4_f3_perm_and_char3_cell():
    # Lemma 1 exhaustive for d = 2 (512 triples)
    d = 2
    dest_counts = {0: 0, 1: 0}
    checked = 0
    for pi in itertools.permutations(range(d)):
        dest_counts[pi[0]] += 1
        for a_bits in itertools.product((0, 1), repeat=d * d):
            for c_bits in itertools.product((0, 1), repeat=d * d):
                lhs = all(
                    sum(a_bits[i * d + h] * (1 if k == pi[h] else 0) for h in range(d)) % 3 == c_bits[i * d + k]
                    for i in range(d) for k in range(d)
                )
                rhs = all(a_bits[i * d + h] == c_bits[i * d + pi[h]] for i in range(d) for h in range(d))
                assert lhs == rhs
                checked += 1
    assert checked == 512 and dest_counts == {0: 1, 1: 1}

    # Char-3 bilinear cell selector expansion for d = 1, 2, 3
    for d, exp_choices in ((1, 5), (2, 10), (3, 17)):
        assert 1 + (d + 1) ** 2 == exp_choices
        cells = 0
        for a in itertools.product((0, 1, 2), repeat=d):
            for b in itertools.product((0, 1, 2), repeat=d):
                for c in (0, 1, 2):
                    dot = sum(a[h] * b[h] for h in range(d)) % 3
                    terms = [a[h] * b[h] for h in range(d)] + [2 * c]
                    expanded = (1 + sum(2 * terms[h] * terms[k] for h in range(d + 1) for k in range(d + 1))) % 3
                    expected = 1 if dot == c else 0
                    assert expanded == expected
                    cells += 1
        assert cells == 3 ** (2 * d + 1)
    print("[CHECK 4 PASS] Lemma 1 (d=2, 512 triples) & Char-3 1+(d+1)^2 bilinear cell expansion (d=1,2,3 -> 5,10,17 choices) verified.")


if __name__ == "__main__":
    check_1_purity()
    check_2_lean_compile()
    check_3_benes_and_trivalent_switch()
    check_4_f3_perm_and_char3_cell()
    print("ALL 4 CHECKS PASSED.")
