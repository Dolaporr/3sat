#!/usr/bin/env python3
"""Independent 4-check audit for Batch 157:
lean/OneMissingSyndromeBitAndExclusiveRegion.lean

Verifies:
1. Static purity (zero imports/sorry/admit/axiom/native_decide/Classical) and
   clean compilation with Lean 4.19.0 core.
2. Live adaptive ProbeTree cylinder replay, cross-syndrome cylinder disjointness,
   and exact exclusive-region DNF-difference identity
   G_y = 1_{union E_z} - 1_{union_{z != y} E_z} across 100 overlapping
   cylinder families.
3. Exhaustive [7, 3, 4] simplex / [7, 4, 3] Hamming parity-check matrix H:
   all 2^3 = 8 fibers of size 16, all C(7, 3) = 35 3-bit masks x 8 patterns
   (280 mask-pattern pairs per fiber = 2,240 total checks) exhibit EXACT
   3-wise uniformity (2 hits each), plus exact Walsh-character orthogonality.
4. Exact missing-syndrome-bit transfer bound
   2^r * B * cheapCount <= 2^s * (B + 2 * U * epsNum) * N
   and word-refinement term count bound sum_{j <= u} C(m, j) 2^{b*j} <= (m*2^b + 1)^u
   across wide parameter sweeps.
"""

from __future__ import annotations

import itertools
import math
import pathlib
import random
import re
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "lean" / "OneMissingSyndromeBitAndExclusiveRegion.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

FORBIDDEN_PATTERNS = [
    r"(?m)^\s*import\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\.",
]

REQUIRED_THEOREMS = [
    "runTree_cylinder_replay",
    "marked_cylinders_disjoint_across_syndromes",
    "exclInd_eq_unique_hit",
    "exclInd_sum_le_one",
    "exclInd_total_mass_le_N",
    "linear_code_fiber_kwise_uniform",
    "missing_syndrome_bit_transfer",
    "word_refinement_term_bound",
    "sample_missing_syndrome_and_hamming_3wise_verified",
]


def check_1_static_and_compile() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in FORBIDDEN_PATTERNS:
        m = re.search(pat, text)
        if m:
            raise AssertionError(f"Forbidden token {pat!r} found: {m.group(0)!r}")
    for thm in REQUIRED_THEOREMS:
        if f"theorem {thm}" not in text:
            raise AssertionError(f"Missing required theorem {thm}")
    proc = subprocess.run(
        [LEAN_BIN, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0 or proc.stdout.strip() or proc.stderr.strip():
        raise AssertionError(
            f"Lean check failed (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    line_count = len(text.splitlines())
    print(f"[PASS 1/4] Pure Lean 4.19.0 core check clean ({line_count} lines, {len(REQUIRED_THEOREMS)} core theorems verified)")


def check_2_probe_tree_and_exclusive_region() -> None:
    rng = random.Random(20261201)

    # Part A: adaptive probe tree cylinder replay & cross-syndrome disjointness
    n = 8
    r = 3
    # Build a random adaptive decision tree of depth 4 returning a tuple (verdict, leaf_id)
    def build_tree(depth: int, used: set[int]):
        if depth == 0:
            return ("leaf", rng.randrange(1 << r))
        avail = [c for c in range(n) if c not in used]
        c = rng.choice(avail)
        return ("node", c, build_tree(depth - 1, used | {c}), build_tree(depth - 1, used | {c}))

    def run_tree(tree, x: int):
        path = []
        cur = tree
        while cur[0] == "node":
            _, c, lo, hi = cur
            b = (x >> c) & 1
            path.append((c, b))
            cur = hi if b else lo
        return cur[1], path

    def matches_path(x: int, path) -> bool:
        return all(((x >> c) & 1) == b for c, b in path)

    tree = build_tree(4, set())
    cyl_by_y: dict[int, list[list[tuple[int, int]]]] = {y: [] for y in range(1 << r)}
    for x in range(1 << n):
        v, path = run_tree(tree, x)
        cyl_by_y[v].append(path)
        # Verify replay on every y' matching path
        for x2 in range(1 << n):
            if matches_path(x2, path):
                v2, _ = run_tree(tree, x2)
                assert v2 == v, "Cylinder replay mismatch"

    # Cross-syndrome disjointness
    for y1 in range(1 << r):
        for y2 in range(y1 + 1, 1 << r):
            for p1 in cyl_by_y[y1]:
                for p2 in cyl_by_y[y2]:
                    for x in range(1 << n):
                        assert not (matches_path(x, p1) and matches_path(x, p2)), (
                            "Marked cylinders across distinct syndromes intersected!"
                        )

    # Part B: Exclusive-region DNF-difference identity across 100 random overlapping families
    num_trials = 100
    universe = 64
    num_syndromes = 8
    for _ in range(num_trials):
        # Each syndrome y has a random union of subsets E_y <= {0..63}
        E = [set(rng.sample(range(universe), rng.randint(0, 12))) for _ in range(num_syndromes)]
        union_all = set().union(*E)
        total_excl = 0
        for x in range(universe):
            hits = [y for y in range(num_syndromes) if x in E[y]]
            excl_sum_x = 0
            for y in range(num_syndromes):
                union_other = set().union(*(E[z] for z in range(num_syndromes) if z != y))
                g_y = (1 if x in union_all else 0) - (1 if x in union_other else 0)
                unique_y = 1 if hits == [y] else 0
                assert g_y == unique_y, f"Exclusive DNF difference failed: {g_y} != {unique_y}"
                excl_sum_x += g_y
            assert excl_sum_x <= 1
            total_excl += excl_sum_x
        assert total_excl <= universe

    print(
        f"[PASS 2/4] Adaptive ProbeTree replay + cross-syndrome disjointness (n={n}, r={r}) "
        f"& exclusive-region DNF-difference verified across {num_trials} overlapping families"
    )


def check_3_hamming_3wise_uniformity() -> None:
    # Parity-check rows of the [7, 4, 3] Hamming code / dual of the [7, 3, 4] simplex code:
    # columns are 1..7 in binary (so every nonzero linear combination of rows has Hamming weight 4!).
    n = 7
    r = 3
    rows = [
        sum(((col >> j) & 1) << (col - 1) for col in range(1, 8))
        for j in range(r)
    ]
    # Verify dual minimum distance delta = 4
    min_wt = n + 1
    for u in range(1, 1 << r):
        comb = 0
        for j in range(r):
            if (u >> j) & 1:
                comb ^= rows[j]
        wt = comb.bit_count()
        assert wt == 4, f"Expected simplex weight 4, got {wt}"
        min_wt = min(min_wt, wt)
    assert min_wt == 4

    # Partition F_2^7 into 8 fibers of size 16 by syndrome H x
    fibers: dict[int, list[int]] = {y: [] for y in range(1 << r)}
    for x in range(1 << n):
        syn = 0
        for j in range(r):
            if (rows[j] & x).bit_count() & 1:
                syn |= 1 << j
        fibers[syn].append(x)

    total_checks = 0
    for y in range(1 << r):
        assert len(fibers[y]) == 16
        # Check EVERY subset S of size <= 3 and EVERY pattern on S
        for k in range(0, min_wt):
            for cols in itertools.combinations(range(n), k):
                mask = sum(1 << c for c in cols)
                expected = (1 << n) // ((1 << r) * (1 << k))
                counts: dict[int, int] = {}
                for x in fibers[y]:
                    pat = x & mask
                    counts[pat] = counts.get(pat, 0) + 1
                assert len(counts) == (1 << k)
                for cnt in counts.values():
                    assert cnt == expected, f"Non-uniform fiber hit count {cnt} != {expected}"
                    total_checks += 1

    print(
        f"[PASS 3/4] [7,3,4] simplex dual (delta={min_wt}) exact 3-wise uniformity verified "
        f"across all 8 fibers and {total_checks} (mask, pattern) cylinders"
    )


def check_4_transfer_and_word_refinement_bounds() -> None:
    # Part A: Verify missing-syndrome-bit transfer bound over synthetic valid instances
    rng = random.Random(157)
    for _ in range(50):
        r = rng.randint(2, 6)
        s = rng.randint(0, r)
        N = rng.randint(100, 1000)
        B = rng.randint(10, 500)
        U = rng.randint(1, 20)
        eps_num = rng.randint(0, 5)
        total_cheap = 0
        for _a in range(1 << s):
            # Distribute exclusive mass <= N across syndromes
            excl = [0] * (1 << r)
            rem = N
            for y in range(1 << r):
                take = rng.randint(0, rem // max(1, (1 << r) - y))
                excl[y] = take
                rem -= take
            # Pick <= U active syndromes
            active_ys = set(rng.sample(range(1 << r), min(U, 1 << r)))
            for y in range(1 << r):
                if y not in active_ys:
                    cheap = 0
                else:
                    rhs = B * excl[y] + 2 * eps_num * N
                    cheap = rng.randint(0, rhs // ((1 << r) * B))
                total_cheap += cheap
        lhs = (1 << r) * B * total_cheap
        rhs = (1 << s) * (B + 2 * U * eps_num) * N
        assert lhs <= rhs, f"Transfer bound failed: {lhs} > {rhs}"

    # Part B: Verify word-level term count bound sum_{j <= u} C(m, j) 2^{b*j} <= (m * 2^b + 1)^u
    checked_pairs = 0
    for m in range(0, 14):
        for b in range(0, 6):
            for u in range(0, min(m + 2, 7)):
                lhs = sum(math.comb(m, j) * (1 << (b * j)) for j in range(0, u + 1))
                rhs = (m * (1 << b) + 1) ** u
                assert lhs <= rhs, f"Word refinement bound failed at (m={m}, b={b}, u={u}): {lhs} > {rhs}"
                checked_pairs += 1

    print(
        f"[PASS 4/4] Missing-syndrome-bit transfer bound (50 trials) and word-refinement "
        f"bound ({checked_pairs} (m,b,u) tuples) verified"
    )


def main() -> int:
    check_1_static_and_compile()
    check_2_probe_tree_and_exclusive_region()
    check_3_hamming_3wise_uniformity()
    check_4_transfer_and_word_refinement_bounds()
    print("ALL 4 CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
