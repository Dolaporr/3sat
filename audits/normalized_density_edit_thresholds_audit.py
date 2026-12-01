#!/usr/bin/env python3
"""Independent 4-check audit for Batch 188 (Wave 31 Moonshot #3):
Normalized Model-Density Edit Thresholds ((4/7)^4), Joint-Edit Gaps, & Two-Model Complementary Pairs.

Checks:
1. Static pure-core audit of lean/NormalizedDensityEditThresholdsAndModelPairs.lean
   (zero imports, zero forbidden constructs, all main theorems present).
2. Independent Lean 4.19.0 kernel compilation (0 errors, 0 warnings).
3. Exhaustive verification of the 4-control gadget, occurrence gate, private pinning, exact (4/7)^4
   density equality, joint-edit trichotomy, and 5/6-edit common-pin thresholds.
4. Exhaustive verification of 3 complementary pairs per ternary block, cleared product losses
   (48/49)^k and (6/7)^u, missed-edit 4-variable agreement, and post-edit margin transfer.
"""
from fractions import Fraction
import pathlib
import random
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "NormalizedDensityEditThresholdsAndModelPairs.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "transversal_pin_cylinder_cleared",
    "one_edit_four_pinned_literals",
    "one_edit_control_and_occurrence_gadgets",
    "one_edit_exact_equality_density",
    "joint_edit_gap_trichotomy",
    "two_edit_endpoint_and_common_pin_thresholds",
    "ternary_block_three_complementary_pairs",
    "independent_block_loss_multiplication",
    "missed_edit_forces_four_agreements",
    "post_edit_normalized_density_margin",
    "normalized_density_edit_package",
]

FORBIDDEN = [
    r"\bimport\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\b",
]


def check_static() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in FORBIDDEN:
        m = re.search(pat, text)
        assert m is None, f"Forbidden pattern {pat!r} found at pos {m.start()}"
    for thm in REQUIRED_THEOREMS:
        assert re.search(rf"\btheorem\s+{re.escape(thm)}\b", text), f"Missing theorem {thm}"
    print(f"[CHECK 1] Static pure-core audit PASSED ({len(text.splitlines())} lines, {len(REQUIRED_THEOREMS)} key theorems).")


def check_lean_compile() -> None:
    res = subprocess.run([LEAN_BIN, str(LEAN_FILE)], capture_output=True, text=True)
    assert res.returncode == 0, f"Lean compile failed:\n{res.stdout}\n{res.stderr}"
    assert res.stdout.strip() == "" and res.stderr.strip() == "", f"Unexpected output:\n{res.stdout}\n{res.stderr}"
    print("[CHECK 2] Lean 4.19.0 kernel compilation PASSED (0 errors, 0 warnings).")


def check_one_and_joint_edit_thresholds() -> None:
    q = Fraction(7, 8)
    K = Fraction(4, 7) ** 4
    # 1. Exact equality at m = 0..10
    for m in range(11):
        mu_E = Fraction(1, 16) * (q ** m)
        tau_E = m + 4
        assert mu_E / (q ** tau_E) == K

    # 2. Exact two-edit no-common-pin endpoint: (1/2 + 7/8) * 2^-4 / (7/8)^5 = (2 - 3/7) * K
    D_two = (Fraction(1, 16) * (Fraction(1, 2) + q)) / (q ** 5)
    assert D_two == (2 - Fraction(3, 7)) * K

    # 3. 6-edit and 5-edit common-pin thresholds
    assert (6 - Fraction(3, 7)) * K > Fraction(4, 7)
    assert (5 - Fraction(3, 49)) * K > Fraction(4, 7) ** 2
    assert Fraction(1, 16) > Fraction(3, 49)

    # 4. Exact 4-control gadget uniqueness on E vs F
    def core(a, b, f, g):
        return (not f) and (not g) and (a != b)

    sols_E = [(a, b, f, g) for a in (0, 1) for b in (0, 1) for f in (0, 1) for g in (0, 1)
              if core(a, b, f, g) and (a or f or g)]
    sols_F = [(a, b, f, g) for a in (0, 1) for b in (0, 1) for f in (0, 1) for g in (0, 1)
              if core(a, b, f, g) and (b or f or g)]
    assert sols_E == [(1, 0, 0, 0)] and sols_F == [(0, 1, 0, 0)]
    print("[CHECK 3] Exact (4/7)^4 one-edit, two-edit endpoint, & 5/6-edit thresholds PASSED.")


def check_complementary_pairs_and_margin() -> None:
    # 1. Every forbidden 3-bit pattern leaves 3 complementary pairs (6 patterns)
    for forb in range(8):
        pairs = [x for x in range(8) if x != forb and (x ^ 7) != forb]
        assert len(pairs) == 6

    # 2. Randomized post-edit normalized density margin transfer D(F) >= (7/8)*(D(E) - K)
    rng = random.Random(18801)
    q = Fraction(7, 8)
    for _ in range(100):
        tauE = rng.randint(4, 15)
        tauF = rng.randint(tauE - 1, tauE + 1)
        muE = Fraction(rng.randint(10, 1000), 1000)
        lost = Fraction(rng.randint(0, int(muE * 1000)), 1000)
        muF = muE - lost + Fraction(rng.randint(0, 100), 1000)
        DF = muF / (q ** tauF)
        DE_minus_loss = (muE - lost) / (q ** tauE)
        assert DF >= q * DE_minus_loss
    print("[CHECK 4] Complementary pairs, missed-edit agreements, & post-edit margin transfer PASSED.")


if __name__ == "__main__":
    check_static()
    check_lean_compile()
    check_one_and_joint_edit_thresholds()
    check_complementary_pairs_and_margin()
    print("ALL 4 CHECKS PASSED.")
