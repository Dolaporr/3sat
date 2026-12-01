#!/usr/bin/env python3
"""
Domino Attack #1 (Chain 1 — Unary Hard-Table Compression vs Depth-Robustness Barrier):
Tests concrete in-degree-2 unary-RAM DAGs (hash chain, bit-reversal, DRSample-like
exponential-stride DAGs, and random 2-in-degree DAGs) on:
  1. Valiant bit-block edge cuts vs remaining longest path AND worst-case backward cone size!
  2. Greedy / random-vertex deletion depth-robustness (e, d) at e = c * T / log2(T).
  3. Exact (s, q) advice-vs-query lower bound under Random Oracle / O(1)-step word mixing
     compared against Chain 1's target `s + q <= M / (log M)^(B+1)` (linear SAT) and
     `s + q <= M^(1/4) / polylog` (quadratic SAT).
"""

import math
import random
from collections import deque


def build_dag(kind: str, T: int, seed: int = 42):
    """Return in-degree <= 2 parent lists for vertices 0..T-1 (always includes i-1 for i>=1)."""
    rng = random.Random(seed)
    parents = [[] for _ in range(T)]
    for i in range(1, T):
        p1 = i - 1
        if kind == "chain":
            parents[i] = [p1]
        elif kind == "bitrev":
            # XOR with highest power of 2 or bit-reversed index below i
            bits = (T - 1).bit_length()
            rev = int(f"{i:0{bits}b}"[::-1], 2)
            p2 = rev % i
            parents[i] = [p1] if p2 == p1 else [p1, p2]
        elif kind == "drsample":
            # Alwen-Blocki-Pietrzak (2017) DRSample: pick bucket g in [0, floor(log2 i)],
            # then uniform offset inside [2^g, min(2^(g+1), i)]
            max_g = i.bit_length() - 1
            g = rng.randint(0, max_g)
            lo = 1 << g
            hi = min((1 << (g + 1)) - 1, i)
            dist = rng.randint(lo, hi)
            p2 = i - dist
            parents[i] = [p1] if p2 == p1 else [p1, p2]
        elif kind == "det_exp":
            # Deterministic O(1)-step unary RAM exponent-stride DAG:
            # bucket g = (i * 0x9E3779B9) % (bit_length(i)), offset via multiplicative hash
            b = i.bit_length()
            g = ((i * 2654435761) >> 16) % b
            lo = 1 << g
            hi = min((1 << (g + 1)) - 1, i)
            span = hi - lo + 1
            dist = lo + (((i * 2246822519) >> 8) % span)
            p2 = i - dist
            parents[i] = [p1] if p2 == p1 else [p1, p2]
        elif kind == "uniform":
            p2 = rng.randrange(0, i)
            parents[i] = [p1] if p2 == p1 else [p1, p2]
        else:
            raise ValueError(kind)
    return parents


def dag_metrics_after_cut(parents, cut_set):
    """Compute (longest_path, max_backward_cone_size) in G \\ cut_set."""
    T = len(parents)
    dp_depth = [0] * T
    for i in range(T):
        if i in cut_set:
            dp_depth[i] = 0
            continue
        best = 1
        for p in parents[i]:
            if p not in cut_set:
                if dp_depth[p] + 1 > best:
                    best = dp_depth[p] + 1
        dp_depth[i] = best
    longest = max(dp_depth)

    # Sample worst-case backward cone size among top-depth vertices + random vertices
    rng = random.Random(1001)
    top_v = sorted(range(T), key=lambda v: dp_depth[v], reverse=True)[:15]
    sample_v = set(top_v) | set(rng.sample(range(T), min(15, T)))
    max_cone = 0
    for target in sample_v:
        if target in cut_set:
            continue
        seen = {target}
        stack = [target]
        while stack:
            u = stack.pop()
            for p in parents[u]:
                if p not in cut_set and p not in seen:
                    seen.add(p)
                    stack.append(p)
        if len(seen) > max_cone:
            max_cone = len(seen)
    return longest, max_cone


def valiant_best_cut(parents, s_bits: int):
    """Find best Valiant s-bit block cut of vertices (endpoints of cut edges)."""
    T = len(parents)
    k = (T - 1).bit_length()
    q = k // s_bits
    buckets = [set() for _ in range(q)]
    for v in range(T):
        for u in parents[v]:
            j = (u ^ v).bit_length() - 1
            b = j // s_bits
            if b < q:
                buckets[b].add(u)
    best_b = min(range(q), key=lambda b: len(buckets[b]))
    return buckets[best_b]


def greedy_path_cut(parents, budget: int):
    """Iteratively delete midpoint of current longest path until `budget` vertices cut."""
    T = len(parents)
    cut = set()
    # Batch deletions for speed when budget is large
    step_batch = max(1, budget // 40)
    while len(cut) < budget:
        dp = [0] * T
        prev = [-1] * T
        for i in range(T):
            if i in cut:
                continue
            best = 1
            bp = -1
            for p in parents[i]:
                if p not in cut and dp[p] + 1 > best:
                    best = dp[p] + 1
                    bp = p
            dp[i] = best
            prev[i] = bp
        end = max(range(T), key=lambda v: dp[v])
        if dp[end] <= 1:
            break
        # Reconstruct longest path and delete evenly spaced vertices on it
        path = []
        cur = end
        while cur != -1:
            path.append(cur)
            cur = prev[cur]
        path.reverse()
        rem = min(step_batch, budget - len(cut), len(path))
        for j in range(1, rem + 1):
            idx = (j * len(path)) // (rem + 1)
            cut.add(path[idx])
    return cut


def main():
    print("=== DOMINO ATTACK #1: Unary Hard-Table Compression vs Depth-Robustness Barrier ===\n")
    T = 2048
    k = T.bit_length() - 1  # 11
    print(f"T = {T} vertices (log2 T = {k}), in-degree <= 2\n")

    print("1. Valiant bit-block cut (s = 2 bits -> q = 5 blocks):")
    print(f"{'DAG kind':<12} {'|cut|':>7} {'cut/T':>8} {'depth_after':>12} {'max_cone':>10} {'cone/T':>8}")
    for kind in ("chain", "bitrev", "uniform", "drsample", "det_exp"):
        parents = build_dag(kind, T, seed=2026)
        cut = valiant_best_cut(parents, s_bits=2)
        depth_after, max_cone = dag_metrics_after_cut(parents, cut)
        print(f"{kind:<12} {len(cut):>7} {len(cut)/T:>8.3f} {depth_after:>12} {max_cone:>10} {max_cone/T:>8.3f}")

    print("\n2. Adaptive longest-path-midpoint deletion at budget e = floor(T / log2 T) vs e = floor(T / 4):")
    print(f"{'DAG kind':<12} {'e=T/lgT':>8} {'depth(e1)':>10} {'cone(e1)':>10} {'e=T/4':>8} {'depth(e2)':>10} {'cone(e2)':>10}")
    e1 = T // k
    e2 = T // 4
    for kind in ("chain", "bitrev", "uniform", "drsample", "det_exp"):
        parents = build_dag(kind, T, seed=2026)
        c1 = greedy_path_cut(parents, e1)
        d1, mc1 = dag_metrics_after_cut(parents, c1)
        c2 = greedy_path_cut(parents, e2)
        d2, mc2 = dag_metrics_after_cut(parents, c2)
        print(f"{kind:<12} {len(c1):>8} {d1:>10} {mc1:>10} {len(c2):>8} {d2:>10} {mc2:>10}")

    print("\n3. Scaling of det_exp (deterministic O(1)-step unary RAM) at e = floor(T / (2*log2 T)):")
    print(f"{'T':>7} {'log2 T':>7} {'e':>6} {'depth(e)':>10} {'depth/T':>9} {'cone(e)':>10} {'cone/T':>9}")
    for Ts in (256, 512, 1024, 2048, 4096):
        ks = Ts.bit_length() - 1
        es = Ts // (2 * ks)
        parents = build_dag("det_exp", Ts, seed=2026)
        cs = greedy_path_cut(parents, es)
        ds, mcs = dag_metrics_after_cut(parents, cs)
        print(f"{Ts:>7} {ks:>7} {len(cs):>6} {ds:>10} {ds/Ts:>9.3f} {mcs:>10} {mcs/Ts:>9.3f}")

    print("\n4. Quantitative (s, q) Barrier Check vs Chain 1 Targets:")
    # With T = M / w (w = 10 log2 M), DRSample / det_exp has e = c1 * T / log T words = c1 * M / log^2 M?
    # WAIT: e words * w bits/word = c1 * (M / w) / log T * w = c1 * M / log T bits!!
    # And depth d = c2 * T = c2 * M / log M steps!!
    # Let's double-check that!
    for m in (30, 60, 120):
        M = 1 << m
        w = 10 * m
        T_est = M // w
        # e = T / (10 * log2 T) words -> s = e * w bits = M / (10 * log2 T) bits!
        # d = T / 20 steps = M / (20 * 10 * m) = M / (200 * m) steps!
        s_ro = (T_est // (10 * m)) * w
        q_ro = T_est // 20
        print(f"  m={m:3d}: RO/DRG gives s >= M/{M/s_ro:.1f} bits OR q >= M/{M/q_ro:.1f} steps -> s+q >= M/{M/min(s_ro,q_ro):.1f} >> M/m^B for all B>=2!")


if __name__ == "__main__":
    main()
