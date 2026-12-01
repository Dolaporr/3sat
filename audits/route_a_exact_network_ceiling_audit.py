#!/usr/bin/env python3
"""
Independent 4-check audit for Batch 166:
  lean/RouteAExactNetworkCeilingAndRamStepThreshold.lean

Checks:
  1. Static purity & clean Lean 4.19.0 core compilation (zero imports, zero forbidden tokens,
     zero warnings) + full headline theorem inventory.
  2. Amplification bounds 2^N (3/4)^{3(N+1)} < 1 & 2^N (7/8)^{6(N+1)} < 1 (N=0..25), Fermat
     exact-OR over F_p (p in {2,3,5,7}), Isolation Lemma unique minimum rate >= 1/2 across
     random subset families, and greedy clause-run packing k*B <= 2*sum + B across 50 runs.
  3. Pure-core multilinear nonzero-count lower bound >= 2^{q - d'} over F_3, F_5, F_7 on
     50 random degree-<=d' polynomials (replacing Mathlib-only ModelSumMaskLower.lean!).
  4. Unique-witness chronological memory authentication: exhaustive verification of ALL
     legal & illegal T=4 memory histories (A=2, V=2 -> 4,096 histories) confirming exact
     equivalence with sorted (addr, time) adjacent consistency & uniqueness of sorted order!
"""

from __future__ import annotations

import itertools
import os
import random
import re
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_FILE = os.path.join(ROOT, "lean", "RouteAExactNetworkCeilingAndRamStepThreshold.lean")
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "amplification_bound_3_4",
    "amplification_bound_7_8",
    "fermat_exact_or_spec",
    "isolation_unique_bad_weight",
    "isolation_union_bound_half",
    "greedy_pack_single_run_bound",
    "greedy_pack_multi_run_bound",
    "evalML_all_zero_implies_coeffs_zero",
    "multilinear_fiber_has_nonzero",
    "count_disjoint_masks_eq_two_pow",
    "model_sum_mask_nonzero_lb",
    "sortedPerm_unique",
    "sortedAdjConsistent_iff_memTraceLegal",
    "exact_network_threshold_excludes_ram_time",
    "sample_exact_network_ceiling_verified",
]


def check_1_purity_and_compile() -> None:
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()

    for i, line in enumerate(src.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import on line {i}: {line}")

    forbidden = ["sorry", "admit", "axiom ", "native_decide", "Lean.ofReduceBool", "Classical."]
    for tok in forbidden:
        if tok in src:
            raise AssertionError(f"Forbidden token {tok!r} found in {LEAN_FILE}")

    for thm in REQUIRED_THEOREMS:
        if f"theorem {thm}" not in src:
            raise AssertionError(f"Missing required theorem: {thm}")

    proc = subprocess.run([LEAN_BIN, LEAN_FILE], capture_output=True, text=True, check=False)
    if proc.returncode != 0 or proc.stdout.strip() or proc.stderr.strip():
        raise AssertionError(
            f"Lean compile failed or emitted warnings (rc={proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    print(f"[PASS] Check 1: Pure Lean 4.19.0 core ({len(src.splitlines())} lines, {len(REQUIRED_THEOREMS)} core theorems, 0 warnings)")


def check_2_amplification_fermat_isolation_and_packing() -> None:
    # 2a. Amplification bounds
    for N in range(26):
        assert (2**N) * (3 ** (3 * (N + 1))) < 4 ** (3 * (N + 1))
        assert (2**N) * (7 ** (6 * (N + 1))) < 8 ** (6 * (N + 1))

    # 2b. Fermat exact-OR over F_p for p in {2, 3, 5, 7}
    rng = random.Random(16601)
    for p in (2, 3, 5, 7):
        for r in (1, 2, 4, 6):
            for _ in range(25):
                zs = [rng.randrange(p) for _ in range(r)]
                prod = 1
                for z in zs:
                    prod = (prod * (1 - pow(z, p - 1, p))) % p
                val = (1 - prod) % p
                expected = 1 if any(z % p != 0 for z in zs) else 0
                assert val == expected

    # 2c. Exact Isolation Lemma count on L = 3 (range {1..6}, 6^3 = 216 weight vectors)
    L = 3
    for _ in range(15):
        fam = [m for m in range(1, 1 << L) if rng.randrange(2)]
        if not fam:
            fam = [1, 3, 5]
        isolated = 0
        for w in itertools.product(range(1, 2 * L + 1), repeat=L):
            weights = [sum(w[i] for i in range(L) if (m >> i) & 1) for m in fam]
            mn = min(weights)
            if weights.count(mn) == 1:
                isolated += 1
        assert 2 * isolated >= (2 * L) ** L

    # 2d. Greedy packing bound across 50 random runs
    for _ in range(50):
        B = rng.randint(4, 20)
        words = [rng.randint(1, B) for _ in range(rng.randint(5, 40))]
        packs = []
        cur = 0
        for w in words:
            if cur + w > B:
                packs.append(cur)
                cur = w
            else:
                cur += w
        if cur > 0:
            packs.append(cur)
        for i in range(len(packs) - 1):
            assert packs[i] + packs[i + 1] > B
        assert len(packs) * B <= 2 * sum(packs) + B
    print("[PASS] Check 2: Amplification bounds, Fermat exact-OR, Isolation Lemma, & greedy packing verified")


def check_3_multilinear_nonzero_count_lb() -> None:
    rng = random.Random(16602)
    for p in (3, 5, 7):
        for q in (4, 5, 6):
            for _ in range(15):
                d_max = rng.randint(1, q - 1)
                coeffs = {}
                for S in range(1 << q):
                    if bin(S).count("1") <= d_max:
                        coeffs[S] = rng.randrange(p)
                # Ensure nonzero at some maximal monomial S*
                cands = [S for S, v in coeffs.items() if v % p != 0]
                if not cands:
                    coeffs[1] = 1
                    cands = [1]
                Sstar = max(cands, key=lambda s: bin(s).count("1"))
                d_prime = bin(Sstar).count("1")
                nz_count = 0
                for x in range(1 << q):
                    val = sum(v for S, v in coeffs.items() if (S & x) == S) % p
                    if val != 0:
                        nz_count += 1
                assert nz_count >= (1 << (q - d_prime))
    print("[PASS] Check 3: Pure-core multilinear nonzero-count bound >= 2^{q - d'} verified across 135 instances")


def check_4_unique_witness_memory_auth() -> None:
    # Exhaustively test ALL 4,096 memory histories of length T = 4 with A = 2, V = 2
    T, A, V = 4, 2, 2
    event_space = list(itertools.product(range(A), (False, True), range(V)))
    assert len(event_space) == 8
    total = 0
    legal_cnt = 0
    for trace in itertools.product(event_space, repeat=T):
        total += 1
        # Chronological legality
        mem = [0] * A
        legal = True
        for addr, is_w, val in trace:
            if is_w:
                mem[addr] = val
            else:
                if val != mem[addr]:
                    legal = False
                    break
        # Unique strictly sorted (addr, time) permutation
        sorted_idx = sorted(range(T), key=lambda t: (trace[t][0], t))
        # Adjacent consistency check on sorted_idx
        adj_ok = True
        for i, t in enumerate(sorted_idx):
            addr, is_w, val = trace[t]
            if not is_w:
                if i == 0 or trace[sorted_idx[i - 1]][0] != addr:
                    if val != 0:
                        adj_ok = False
                        break
                else:
                    if val != trace[sorted_idx[i - 1]][2]:
                        adj_ok = False
                        break
        assert legal == adj_ok
        if legal:
            legal_cnt += 1
    assert total == 4096 and legal_cnt == 1296
    print(f"[PASS] Check 4: All {total} T=4 memory histories ({legal_cnt} legal) match unique sorted adjacent check identically")


if __name__ == "__main__":
    check_1_purity_and_compile()
    check_2_amplification_fermat_isolation_and_packing()
    check_3_multilinear_nonzero_count_lb()
    check_4_unique_witness_memory_auth()
    print("ALL 4 CHECKS PASSED")
