#!/usr/bin/env python3
"""Independent adversarial audit for Batch 154:
lean/MixedTapeWilliamsScheduleAndQuinticCurve.lean

Verifies:
  1. Static zero-trust check + Lean 4.19.0 kernel compile (zero imports, zero sorry/admit/axiom/
     native_decide/Classical, zero warnings, all key theorems present).
  2. Independent exact `fractions.Fraction` replay of ALL 7 steps of the two-use three-level
     schedule at d = 2, om = 1/4, c = 541/500 = 1.082, a = 59/50, v = 1007/1000
     (e1 = 8/7, e2 = 30722/26509, e3 = 116770214/100389583, c^2*v = 294729767/250000000 < 59/50),
     checking EVERY spatial, temporal, retention, and slowdown guard!
  3. Exact general `(d, om)` Williams Quintic curve sweep across d in {1, 2, 3, 4} and
     rational om in [0, 1/d): verifies the exact crossing identity `b(c) - E(c)/c == 0 <=> W(D,d,c) == 0`,
     strict improvement over the single-iteration limit `c_0`, root brackets at `d=2,om=1/4`
     (`1.082755 < r < 1.082756`), `d=2,om=0` (`1.188789 < r < 1.188790`), `d=1,om=0`
     (`1.300942 < r < 1.300943`), AND exact saturation `W(d+2, d, 1) == 0` at `om = 1/d`!
  4. Constructive finite-level crossing-chart convergence check: verifies that at `c = 1.082755`
     a finite level k suffices to push `e_k` past BOTH `c * max(1, b)` and `c^2 / v`!
"""

from __future__ import annotations

import fractions
import pathlib
import re
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "lean" / "MixedTapeWilliamsScheduleAndQuinticCurve.lean"
LEAN_BIN = pathlib.Path(
    "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"
)

FORBIDDEN = [
    r"^\s*import\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\.",
]

REQUIRED_THEOREMS = [
    "qLe_trans",
    "qLt_trans_le",
    "qMul_le_mul_of_nonneg_left",
    "crossing_chart_base_ex",
    "crossing_chart_base_fa",
    "crossing_chart_step_ex",
    "crossing_chart_step_fa",
    "planar_quarter_scratch_1_082_certified",
    "hybrid_time_hierarchy_contradiction",
    "quintic_crossing_identity",
    "quintic_root_brackets_verified",
    "saturation_at_omega_inv_d",
    "sample_mixed_tape_williams_verified",
]


def check_1_static_and_lean_compile() -> None:
    src = LEAN_FILE.read_text(encoding="utf-8")
    lines = src.splitlines()
    for pat in FORBIDDEN:
        m = re.search(pat, src, flags=re.MULTILINE)
        assert m is None, f"Forbidden pattern {pat!r} found in {LEAN_FILE}"
    for thm in REQUIRED_THEOREMS:
        assert re.search(rf"\b(?:theorem|def)\s+{re.escape(thm)}\b", src), (
            f"Missing required declaration: {thm}"
        )
    proc = subprocess.run(
        [str(LEAN_BIN), str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, (
        f"Lean compile failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    )
    assert proc.stdout.strip() == "" and proc.stderr.strip() == "", (
        f"Unexpected Lean warnings/output:\nSTDOUT:{proc.stdout}\nSTDERR:{proc.stderr}"
    )
    print(
        f"[CHECK 1 PASS] Static zero-trust + Lean 4.19.0 kernel compile clean "
        f"({len(lines)} lines, {len(REQUIRED_THEOREMS)} core theorems, 0 warnings)"
    )


def check_2_exact_two_use_1_082_replay() -> None:
    F = fractions.Fraction
    d = 2
    om = F(1, 4)
    D = d + 1 + d * om  # 7/2
    c = F(541, 500)
    a = F(59, 50)
    v = F(1007, 1000)

    def side(t):
        return (1 + om) * t - 1

    def space(t):
        return d * side(t)

    e1 = F(d + 2, 1) / D
    e2 = (F(d + 1, 1) + e1 / c) / D
    e3 = (F(d + 1, 1) + e2 / c) / D
    assert e1 == F(8, 7)
    assert e2 == F(30722, 26509)
    assert e3 == F(116770214, 100389583)

    # Check every spatial and temporal guard for levels 1..3
    for idx, ek in enumerate([e1, e2, e3], start=1):
        sk = space(ek)
        assert om * ek <= side(ek) <= ek
        assert sk <= 1 and sk <= ek
        rem = ek - (1 - sk)
        assert sk <= rem and 1 <= rem
        if idx == 1:
            assert rem == 1
        elif idx == 2:
            assert c * rem == e1
        else:
            assert c * rem == e2

    sA = space(a)
    assert sA == F(19, 20)
    x = v - sA
    y = 1 - sA
    assert x == F(57, 1000) and y == F(1, 20)
    rem1 = a - x
    rem2 = rem1 - y
    assert rem2 == F(1073, 1000)
    assert sA <= rem2
    assert c * rem2 == F(580493, 500000) < e3
    assert v <= c
    assert c * c < v * e3
    t_final = c * c * v
    assert t_final == F(294729767, 250000000) < a
    assert (7 * 541 - 500) ** 2 > 43 * 500 ** 2  # beats single-iteration (1+sqrt(43))/7

    print(
        f"[CHECK 2 PASS] Exact 7-step two-use 3-level schedule at c=541/500=1.082: "
        f"c^2*v = {float(t_final):.9f} < a = {float(a):.2f}, strictly above (1+sqrt(43))/7!"
    )


def check_3_general_quintic_curve_and_saturation() -> None:
    F = fractions.Fraction

    def W(D, d, c):
        u = D * c - 1
        return ((2 * D - 1) * c * c - 1) * c * u * u - (2 * d + 1) * (d + 1) * u - (d + 1) ** 2

    # Verify exact algebraic identity b(c) - E(c)/c == W(D, d, c) / ((d+1)*(D*c - 1)) across 40 test points
    id_checks = 0
    for d in (1, 2, 3, 4):
        for om_num in range(0, 4):
            om = F(om_num, 4 * d)
            D = d + 1 + d * om
            for c_num in (105, 115, 125):
                c = F(c_num, 100)
                u = D * c - 1
                E_over_c = F(d + 1, 1) / u
                v = c * u / (d + 1)
                a = c * c * v
                sA = (D - 1) * a - d
                b = a - v + 2 * sA - 1
                diff = b - E_over_c
                assert diff * (d + 1) * u == W(D, d, c)
                id_checks += 1
        # Exact saturation at om = 1/d: D = d + 2, W(d+2, d, 1) == 0!
        assert W(F(d + 2, 1), d, F(1, 1)) == 0

    # Exact root brackets matching Lean theorem
    assert W(F(7, 2), 2, F(1082755, 1000000)) < 0 < W(F(7, 2), 2, F(1082756, 1000000))
    assert W(F(3, 1), 2, F(1188789, 1000000)) < 0 < W(F(3, 1), 2, F(1188790, 1000000))
    assert W(F(2, 1), 1, F(1300942, 1000000)) < 0 < W(F(2, 1), 1, F(1300943, 1000000))

    print(
        f"[CHECK 3 PASS] General (d, om) Williams quintic identity ({id_checks} points), "
        f"3 exact 6-digit root brackets, & exact om=1/d saturation wall W(d+2, d, 1) == 0!"
    )


def check_4_finite_level_convergence_at_1_082755() -> None:
    F = fractions.Fraction
    d = 2
    om = F(1, 4)
    D = F(7, 2)
    c = F(1082755, 1000000)
    E = c * (d + 1) / (D * c - 1)
    # Perturb v and a slightly upward inside the strict slack!
    v0 = c * (D * c - 1) / (d + 1)
    v = v0 + F(1, 10_000_000)
    a = c * c * v + F(1, 10_000_000)
    sA = (D - 1) * a - d
    b = a - v + 2 * sA - 1
    assert 1 <= v < c and 0 < v - sA and 0 < 1 - sA and sA < b
    target = max(c * max(F(1, 1), b), c * c / v)
    assert target < E

    ek = F(d + 2, 1) / D
    levels = 1
    while ek <= target:
        ek = (F(d + 1, 1) + ek / c) / D
        levels += 1
        assert levels < 50
    assert c * max(F(1, 1), b) < ek and c * c < v * ek and c * c * v < a

    print(
        f"[CHECK 4 PASS] Constructive finite-level convergence at c = 1.082755: "
        f"level k = {levels} achieves e_k = {float(ek):.8f} > target = {float(target):.8f} with c^2*v < a!"
    )


def main() -> None:
    check_1_static_and_lean_compile()
    check_2_exact_two_use_1_082_replay()
    check_3_general_quintic_curve_and_saturation()
    check_4_finite_level_convergence_at_1_082755()
    print("ALL 4 AUDIT CHECKS PASSED.")


if __name__ == "__main__":
    main()
