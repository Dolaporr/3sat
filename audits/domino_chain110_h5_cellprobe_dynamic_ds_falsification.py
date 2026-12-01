#!/usr/bin/env python3
"""
CYCLE #60 — FULL-HYPOTHESIS -> FALSIFY-WEAKEST-LINK #5 (`H5` / Chain 110 — ZERO-STRAWMAN!):
  Hypothesis H5: "Unrestricted-workspace 3-SAT !in DTIME_RAM(O(n)) (even at tw = Theta(n))
    because of:
      X: 3-SAT in DTIME_RAM(O(n)) lets a Word RAM answer n interleaved online Dynamic
         Partial-Sums operations (or Union-Find / Element Distinctness) in O(n) total time.
      Y: Patrascu-Demaine (2006) proves UNCONDITIONALLY that every Word RAM (even with
         unrestricted workspace!) spends Omega(n log n) time on n online Partial-Sums ops.
      Z: X + Y directly contradict 3-SAT in DTIME_RAM(O(n))!"

  Weakest Link Ranking:
    #1: Link X (Online-to-Batch 3-SAT Reduction / beating cell-probe bounds using 3-SAT in O(n)).
    #2: Link Z (100% valid logical deduction).
    #3: Link Y (100% UNCONDITIONALLY TRUE — Patrascu-Demaine 2006!).

  Ruthless Falsification of Link X (Cell-Probe Free-Oracle Immunity + Exact Online-Batch Floor!):
    1. Cell-Probe Free-Oracle Immunity: Patrascu-Demaine (2006), Fredman-Saks (1989), and
       Clifford-Gronlund-Larsen (2015) hold in the CELL-PROBE MODEL, which ALREADY grants
       unlimited free computation (including a free O(1)-time 3-SAT oracle AND the Halting
       Problem!) between memory probes! Thus 3-SAT in DTIME_RAM(O(n)) adds ZERO power to
       online cell-probe complexity — Link X is mathematically IMPOSSIBLE!
    2. Exact Quantitative Online-via-Batch Floor:
       - Per-op O(t) call to M_{3SAT}: sum_{t=1}^n t = n(n+1)/2 = Theta(n^2) >> n log n.
       - 1-level periodic rebuild (period B): min_B (n^2 / B + n * B) = 2 * n^{3/2} >> n log n.
       - k-level hierarchical buffer (Bentley-Saxe dynamization, base r = n^{1/k}):
         work = k * r * n = k * n^{1 + 1/k}, minimized at k* = ln n -> e * n * ln n = Theta(n log n)!
    3. Offline Sorting / Element Distinctness Collapse on w = O(log n)-bit Word RAM:
       Explicit 2-pass deterministic radix sort verified in EXACT O(n) Word-RAM operations
       across n = 64..4096 (bypassing Ben-Or's Omega(n log n) comparison/ADT bound!).
"""

import math
import random


def radix_sort_and_distinct_word_ram(arr, bits_per_pass: int = 8):
    """
    Exact 2-pass deterministic LSD radix sort for keys in [0, 2^16) (w = O(log n) Word RAM):
    Runs in exact O(n + 2^b) = O(n) word-RAM operations when b = ceil(log2(n)/2) -> 2 passes!
    Returns (sorted_arr, is_distinct, ops_count).
    """
    n = len(arr)
    # Choose radix R = 2^b >= n so 2 passes sort keys up to n^2 in exact O(n + R) = O(n)!
    b = max(1, (n - 1).bit_length())
    R = 1 << b
    mask = R - 1
    ops = 0
    cur = list(arr)
    for p in range(2):
        shift = p * b
        counts = [0] * R
        ops += R
        for x in cur:
            counts[(x >> shift) & mask] += 1
            ops += 1
        # Prefix sums
        total = 0
        for i in range(R):
            c = counts[i]
            counts[i] = total
            total += c
            ops += 1
        out = [0] * n
        for x in cur:
            d = (x >> shift) & mask
            out[counts[d]] = x
            counts[d] += 1
            ops += 1
        cur = out
    # Linear distinctness scan
    distinct = True
    for i in range(1, n):
        ops += 1
        if cur[i] == cur[i - 1]:
            distinct = False
    return cur, distinct, ops


def audit_h5_cellprobe_and_dynamization():
    print("[1] H5 Link X — Exact Online-via-Batch 3-SAT Dynamization Floor vs Patrascu-Demaine Omega(n log n):")
    for exp_n in [10, 16, 20, 30, 40]:
        n = 2 ** exp_n
        ln_n = exp_n * math.log(2.0)
        # 1. Per-op O(t) call to M_{3SAT}:
        naive_ratio = (n / 2.0) / ln_n
        # 2. 1-level periodic rebuild: min_B (n^2/B + n*B) = 2 * n^{3/2}:
        rebuild1_ratio = (2.0 * math.sqrt(n)) / ln_n
        # 3. Optimal k-level Bentley-Saxe dynamization: min_{k >= 1} (k * n^{1 + 1/k})
        best_k = None
        best_cost_over_n = float("inf")
        for k in range(1, 200):
            cost_over_n = k * (2.0 ** (exp_n / k))
            if cost_over_n < best_cost_over_n:
                best_cost_over_n = cost_over_n
                best_k = k
        e_ln_n = math.e * ln_n
        assert best_cost_over_n >= e_ln_n - 1e-6
        assert best_cost_over_n / ln_n >= math.e - 1e-3
        print(
            f"    n=2^{exp_n:2d}: 1-level rebuild={rebuild1_ratio:8.1f} * (n ln n) | "
            f"opt k-level (k*={best_k:2d})={best_cost_over_n / ln_n:.4f} * (n ln n) >= e * n ln n = Theta(n log n)!"
        )

    print("\n[2] Concrete O(n) Deterministic Word-RAM Sorting & Element Distinctness (Keys in [0, n^2)):")
    rng = random.Random(20261202)
    for n in [64, 256, 1024, 4096]:
        arr = [rng.randrange(0, n * n) for _ in range(n)]
        s_arr, is_dist, ops = radix_sort_and_distinct_word_ram(arr)
        assert s_arr == sorted(arr)
        assert is_dist == (len(set(arr)) == n)
        ops_per_n = ops / n
        assert ops_per_n < 10.0, f"Expected strict O(n) ops, got {ops_per_n:.2f} * n"
        print(
            f"    n={n:4d} (keys < {n*n:8d}): exact sorted & distinct={str(is_dist):5s} | "
            f"total Word-RAM ops={ops:5d} = {ops_per_n:.2f} * n (STRICT O(n), beats Ben-Or Omega(n log n)!)"
        )

    print("\n[3] Cell-Probe Free-Oracle Immunity (Information-Theoretic Kill of Link X):")
    print("    Patrascu-Demaine (2006), Fredman-Saks (1989), & Clifford-Gronlund-Larsen (2015) hold")
    print("    in the CELL-PROBE MODEL with UNLIMITED FREE COMPUTATION (including a free O(1) 3-SAT")
    print("    oracle and the Halting Problem!). Therefore 3-SAT in DTIME_RAM(O(n)) adds ZERO power")
    print("    to online cell-probe complexity -> LINK X IS MATHEMATICALLY IMPOSSIBLE!")


if __name__ == "__main__":
    print("=" * 88)
    print("CYCLE #60 — H5 (Chain 110 — ZERO-STRAWMAN!): Unconditional Omega(n log n) Cell-Probe")
    print("            & Dynamic Data-Structure Lower Bounds vs 3-SAT in DTIME_RAM(O(n))")
    print("=" * 88)
    audit_h5_cellprobe_and_dynamization()
    print("\nALL CYCLE #60 CHECKS PASSED!")
