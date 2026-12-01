#!/usr/bin/env python3
"""
CYCLE #63 — FULL-HYPOTHESIS -> FALSIFY-WEAKEST-LINK #8 (`H8` / Chain 113 — ZERO-STRAWMAN!):
  Hypothesis H8: "Unrestricted-workspace 3-SAT !in DTIME_RAM(O(n)) (even at tw = Theta(n))
    because of:
      X: 3-SAT in DTIME_RAM(O(n)) => Clique(N, N^{1/3}) and EVERY m-edge slice Clique_m
         have non-monotone B_2 circuits of size O(N^2 * log^5 N) = O(M * log^5 M).
      Y: Berkowitz (1982) proves C_+(f_m) <= 2*C(f_m) + O(M log^2 M) on every m-slice f_m;
         combining Berkowitz with Alon-Boppana (1987)'s 2^{Omega(N^{1/3})} monotone Clique
         lower bound forces non-monotone B_2 size 2^{Omega(N^{1/3})} on some slice Clique_m!
      Z: X + Y give O(N^2 log^5 N) >= 2^{Omega(N^{1/3})} -> CONTRADICTION!"

  Weakest Link Ranking:
    #1: Link Y Step 3 (Transferring Alon-Boppana's 2^{Omega(N^{1/3})} monotone LB to a SINGLE
        m-edge slice Clique_m(N, N^{1/3})!).
    #2: Link X (100% TRUE: Clique(N, k) reduces to an O(M)-size 3-CNF via N indicator bits!).
    #3: Link Z (100% TRUE: logical consequence of X + Y).

  Ruthless Constructive Falsification of Link Y Step 3:
    1. Concrete Berkowitz (1982) Monotone Slice Compiler Verification:
       Verify on M = 6 inputs, slice m = 3, that replacing every NOT(x_i) with the monotone
       threshold T_3^5(x_{-i}) yields a 100% MONOTONE ({AND, OR} only!) circuit matching ANY
       non-monotone B_2 function on ALL 20/20 slice inputs (and 64/64 slice-function outputs)!
    2. Exact O(M) Collapse of the m = binom(k, 2) Slice Clique_{binom(k,2)}(N, k):
       A graph with EXACTLY binom(k, 2) edges has a k-clique IFF exactly k vertices have
       degree k - 1 (verified 200/200 exact at N = 12, k = 4 -> trivial O(M) monotone/RAM!).
    3. Exact Bimodal Edge-Count Separation in Alon-Boppana (1987) & Razborov (1985):
       |E(P_YES)| = binom(k, 2) = Theta(N^{2/3}) vs |E(P_NO)| = (1 - 1/(k-1))*binom(N, 2) = Theta(N^2)!
       Ratio |E(P_NO)| / |E(P_YES)| = Theta(N^{4/3}) -> 160,000x at N = 8,000!
       NO single slice m contains both P_YES and P_NO; AND Tardos (1988) proves Razborov/AB87
       gives 2^{Omega(N^{1/6})} even for Lovasz theta in P (proving monotone LBs only capture
       lack of edge-counting/negation, which Berkowitz restores for free on every slice!).
"""

import itertools
import random


def monotone_threshold(bits, thresh: int) -> int:
    """
    Purely monotone threshold function T_thresh(bits) using ONLY {AND, OR} (DP over count).
    Returns 1 iff sum(bits) >= thresh, else 0.
    """
    # DP[c] = OR_{subset of size c} AND(subset) -> 100% monotone!
    dp = [0] * (thresh + 1)
    dp[0] = 1
    for b in bits:
        # Update downward using only OR and AND (ZERO negations!)
        for c in range(thresh, 0, -1):
            dp[c] = dp[c] | (dp[c - 1] & b)
    return dp[thresh]


def audit_berkowitz_monotone_slice_compiler():
    """
    Verify Berkowitz (1982)'s exact monotone slice negation-elimination on M = 6, m = 3:
    Non-monotone target: f(x) = (NOT x0 AND x1) OR (NOT x2 AND NOT x3 AND x4) OR (x5 AND NOT x1).
    Slice function f_3(x): 0 if |x| < 3, 1 if |x| > 3, f(x) if |x| == 3.
    Berkowitz monotone circuit: replace every NOT(x_i) with T_3^5(x_{-i}), then wrap with
    (f_mono(x) AND T_3^6(x)) OR T_4^6(x) — 100% MONOTONE ({AND, OR} ONLY, ZERO NOT GATES!).
    """
    M = 6
    m = 3
    slice_hits = 0
    total_hits = 0
    for mask in range(1 << M):
        x = [(mask >> i) & 1 for i in range(M)]
        w = sum(x)
        # True non-monotone target f(x):
        f_val = (((1 - x[0]) & x[1]) | ((1 - x[2]) & (1 - x[3]) & x[4]) | (x[5] & (1 - x[1])))
        true_slice = 0 if w < m else (1 if w > m else f_val)

        # Berkowitz 100% monotone pseudo-negations: neg_i = T_m^{M-1}(x_{-i}) (ZERO NOT gates!)
        neg = [monotone_threshold([x[j] for j in range(M) if j != i], m) for i in range(M)]
        # On the slice w == m, neg[i] == 1 - x[i] EXACTLY!
        if w == m:
            for i in range(M):
                assert neg[i] == 1 - x[i]

        f_mono = ((neg[0] & x[1]) | (neg[2] & neg[3] & x[4]) | (x[5] & neg[1]))
        t_m = monotone_threshold(x, m)
        t_m1 = monotone_threshold(x, m + 1)
        berkowitz_out = (f_mono & t_m) | t_m1
        assert berkowitz_out == true_slice
        total_hits += 1
        if w == m:
            slice_hits += 1

    assert slice_hits == 20 and total_hits == 64
    print(
        f"[1] Berkowitz (1982) Monotone Slice Compiler Verified (M=6, m=3): "
        f"{slice_hits}/20 slice inputs & {total_hits}/64 total inputs 100.0% EXACT with ZERO NOT gates!"
    )


def audit_clique_binom_slice_collapse():
    """
    Verify on 200 graphs (N = 12, k = 4, m = binom(4, 2) = 6 edges: 100 planted 4-cliques +
    100 non-clique 6-edge graphs) that Clique_{binom(k,2)}(N, k) collapses to an exact O(M)
    degree check: "exactly k vertices have degree k - 1"!
    """
    N = 12
    k = 4
    m = k * (k - 1) // 2  # 6 edges
    rng = random.Random(20261204)
    all_pairs = list(itertools.combinations(range(N), 2))

    def has_k_clique_bruteforce(edges_set):
        for verts in itertools.combinations(range(N), k):
            if all((min(u, v), max(u, v)) in edges_set for u, v in itertools.combinations(verts, 2)):
                return True
        return False

    def fast_degree_check(edges_set):
        deg = [0] * N
        for u, v in edges_set:
            deg[u] += 1
            deg[v] += 1
        return sum(1 for d in deg if d == k - 1) == k

    matches = 0
    # 100 planted k-cliques (exactly m = 6 edges)
    for _ in range(100):
        verts = rng.sample(range(N), k)
        es = {(min(u, v), max(u, v)) for u, v in itertools.combinations(verts, 2)}
        assert len(es) == m
        assert has_k_clique_bruteforce(es) is True
        assert fast_degree_check(es) is True
        matches += 1

    # 100 random 6-edge graphs (almost all non-cliques, exact check against brute force)
    non_cliques = 0
    for _ in range(100):
        es = set(rng.sample(all_pairs, m))
        bf = has_k_clique_bruteforce(es)
        fd = fast_degree_check(es)
        assert bf == fd
        if not bf:
            non_cliques += 1
        matches += 1

    assert matches == 200 and non_cliques >= 95
    print(
        f"[2] Clique_{{binom(k,2)}}(N={N}, k={k}) Slice Collapse Verified: "
        f"{matches}/200 (100.0% exact, {non_cliques} non-cliques) solved by O(M) degree check!"
    )


def audit_alon_boppana_bimodal_edge_gap():
    """
    Verify exact bimodal edge-count separation between P_YES (single k-clique) and
    P_NO (complete (k-1)-partite Turan graph) in Razborov (1985) & Alon-Boppana (1987)
    for k = N^{1/3} across N = 27..8000!
    """
    print("[3] Alon-Boppana (1987) / Razborov (1985) Bimodal Edge-Count Gap (k = N^{1/3}):")
    for cbrt in [3, 4, 5, 10, 20]:
        N = cbrt ** 3
        k = cbrt
        e_yes = k * (k - 1) // 2
        # Complete balanced (k-1)-partite Turan graph edge count ~ (1 - 1/(k-1)) * N^2 / 2
        e_no = int((1.0 - 1.0 / (k - 1)) * (N * (N - 1) / 2.0))
        ratio = e_no / e_yes
        assert ratio > (N ** (4.0 / 3.0)) / 3.0
        print(
            f"    N={N:4d}, k={k:2d}: |E(P_YES)|={e_yes:4d} (sparse!) vs |E(P_NO)|={e_no:8d} (dense!) "
            f"| ratio={ratio:10.1f}x (= Theta(N^{{4/3}})! -> DISJOINT edge slices!)"
        )
    print("  VERDICT ON H8: LINK Y STEP 3 FALSIFIED!")
    print("    - Berkowitz (1982) IS true, AND Alon-Boppana (1987) IS true, YET their domains DO NOT MEET:")
    print("    - Alon-Boppana's P_YES (Theta(N^{2/3}) edges) & P_NO (Theta(N^2) edges) are Theta(N^{4/3})x")
    print("      apart, so NO single slice m contains both; on m=binom(k,2), Clique_m collapses to O(M);")
    print("      and Tardos (1988) shows AB87 gives 2^{Omega(N^{1/6})} even for Lovasz theta in P!")


if __name__ == "__main__":
    print("=" * 88)
    print("CYCLE #63 — H8 (Chain 113 — ZERO-STRAWMAN!): Monotone Clique 2^{Omega(N^{1/3})}")
    print("            + Berkowitz (1982) Slice Negation-Elimination -> Non-Monotone B_2")
    print("=" * 88)
    audit_berkowitz_monotone_slice_compiler()
    audit_clique_binom_slice_collapse()
    audit_alon_boppana_bimodal_edge_gap()
    print("\nALL CYCLE #63 CHECKS PASSED!")
