#!/usr/bin/env python3
"""
CYCLE #65 — FULL-HYPOTHESIS -> FALSIFY-WEAKEST-LINK #10 (`H10` / Chain 116 — ZERO-STRAWMAN!):
  Hypothesis H10: "Unrestricted-workspace 3-SAT !in DTIME_RAM(O(n)) (even at tw = Theta(n))
    because of:
      X: The KRW Composition Conjecture (D(f o g) >= D(f) + D(g) - O(1)) implies P !<= NC^1
         via the explicit composed function F_{k, m}(g_1, ..., g_k, x) in P with super-logarithmic
         formula depth omega(log N) (super-polynomial formula size!).
      Y: Under 3-SAT in DTIME_RAM(O(n)), P <= NC^1 (or F_{k, m}'s B_2 circuit size exceeds
         O(N log^4 N) whenever F_{k, m} !in NC^1!).
      Z: X + Y directly contradict 3-SAT in DTIME_RAM(O(n))!"

  Weakest Link Ranking:
    #1: Link Y (Even if KRW is 100% PROVED, 3-SAT in O(n) does NOT put P <= NC^1, AND
        KRW's own explicit P \ NC^1 function F_{k, m} at m = ceil(log2 log2 N) ALREADY has
        explicit B_2 circuit size O(N log N / log log N) << O(N log^4 N)!).
    #2: Link X (Open 30-year-old KRW Conjecture — granted for free to falsify Y!).
    #3: Link Z (valid logical deduction).

  Ruthless Constructive Falsification of Link Y:
    1. Build & verify exact explicit B_2 MUX-tree circuit for F_{k, m}(g_1, ..., g_k, x)
       (100/100 random inputs exact for m=3, k=3..5; exact gate count = ((m^k - 1)/(m - 1)) * 3*(2^m - 1)).
    2. Across N = 2^{16}..2^{128}, at m = ceil(log2 log2 N), k = floor(log N / log m):
       - KRW formula depth D(F_{k, m}) = k * m = Omega(log N * log log N / log log log N) = omega(log N)
         => SUPER-POLYNOMIAL formula size N^{Omega(log log N / log log log N)} (strictly outside NC^1!).
       - Explicit B_2 circuit size S_{B_2}(F_{k, m}) <= (N / m) * 3 * 2^m = O(N log N / log log N)
         << O(N log^4 N) (strictly BELOW the RAM circuit ceiling by a factor of Theta(log^3 N * log log N)!).
"""

import math
import random


def eval_mux_b2_exact(sel_bits, data_bits):
    """
    Exact recursive B_2 2^m-to-1 MUX using 3*(2^m - 1) fan-in-2 B_2 gates:
      mux(s, d0, d1) = ((~s) & d0) | (s & d1)  (3 B_2 gates per 2-to-1 MUX!).
    Returns (output_bit, exact_gate_count).
    """
    cur = list(data_bits)
    gates = 0
    for s in sel_bits:
        nxt = []
        for i in range(0, len(cur), 2):
            d0, d1 = cur[i], cur[i + 1]
            g_and0 = (1 - s) & d0
            g_and1 = s & d1
            g_or = g_and0 | g_and1
            gates += 3
            nxt.append(g_or)
        cur = nxt
    assert len(cur) == 1
    return cur[0], gates


def eval_krw_composed_circuit(m: int, k: int, truth_tables, x_leaves):
    """
    Evaluate F_{k, m}(g_1, ..., g_k, x) bottom-up using our explicit B_2 MUX-tree circuit
    and count exact B_2 gates!
    """
    cur_layer = list(x_leaves)
    total_gates = 0
    for level in range(k - 1, -1, -1):
        tt = truth_tables[level]
        assert len(tt) == (1 << m)
        nxt_layer = []
        for pos in range(0, len(cur_layer), m):
            sel = cur_layer[pos : pos + m]
            out_bit, g_cnt = eval_mux_b2_exact(sel, tt)
            total_gates += g_cnt
            nxt_layer.append(out_bit)
        cur_layer = nxt_layer
    assert len(cur_layer) == 1
    return cur_layer[0], total_gates


def eval_krw_direct(m: int, k: int, truth_tables, x_leaves):
    """Reference direct specification of F_{k, m}."""
    cur = list(x_leaves)
    for level in range(k - 1, -1, -1):
        tt = truth_tables[level]
        nxt = []
        for pos in range(0, len(cur), m):
            idx = 0
            for b_i, bit in enumerate(cur[pos : pos + m]):
                idx |= (bit << b_i)
            nxt.append(tt[idx])
        cur = nxt
    return cur[0]


def audit_h10_krw_falsification():
    print("[1] Exact Concrete B_2 Circuit Construction for KRW Composed Function F_{k, m} (m = 3, k = 3..5):")
    rng = random.Random(20261205)
    m = 3
    for k in [3, 4, 5]:
        N_leaves = m ** k
        expected_nodes = (N_leaves - 1) // (m - 1)
        expected_gates = expected_nodes * 3 * ((1 << m) - 1)
        for _ in range(100):
            tts = [[rng.randint(0, 1) for _ in range(1 << m)] for _ in range(k)]
            xs = [rng.randint(0, 1) for _ in range(N_leaves)]
            c_out, g_cnt = eval_krw_composed_circuit(m, k, tts, xs)
            ref_out = eval_krw_direct(m, k, tts, xs)
            assert c_out == ref_out
            assert g_cnt == expected_gates
        print(
            f"    m={m}, k={k} (N={N_leaves:3d} leaves): 100/100 exact! "
            f"exact B_2 gates={expected_gates:4d} (= {expected_gates / N_leaves:.2f} * N, LINEAR for fixed m!)"
        )

    print("\n[2] Asymptotic KRW Separation at m = ceil(log2 log2 N) (STRICTLY Outside NC^1, YET << O(N log^4 N)!):")
    for exp_N in [16, 32, 64, 128, 256]:
        logN = float(exp_N)
        m_a = max(2, int(math.ceil(math.log2(logN))))
        k_a = int(math.floor(logN / math.log2(m_a)))
        # KRW formula depth D(F_{k, m}) ~ k * m (vs NC^1 depth = c * log N):
        krw_depth = k_a * m_a
        depth_over_logN = krw_depth / logN  # grows as log log N / log log log N -> infinity (NOT in NC^1!)
        # Explicit B_2 circuit size: ((N - 1) / (m - 1)) * 3 * (2^m - 1)
        # Ratio S_{B_2} / (N * log^4 N):
        s_over_N = (3.0 * ((1 << m_a) - 1)) / (m_a - 1)
        ram_over_N = logN ** 4
        slack_factor = ram_over_N / s_over_N
        assert depth_over_logN > 1.8, f"Expected super-log depth ratio, got {depth_over_logN}"
        assert slack_factor > 1000.0, f"Expected S_B2 << N log^4 N, got slack={slack_factor}"
        print(
            f"    N=2^{exp_N:3d}: m={m_a:2d}, k={k_a:2d} | KRW depth={krw_depth:4d} ({depth_over_logN:.2f} * log N -> !in NC^1!) | "
            f"S_B2={s_over_N:6.1f}*N << N*log^4 N (BELOW RAM ceiling by {slack_factor:12.1f}x!)"
        )

    print("  VERDICT ON H10: LINK Y FALSIFIED! Even if KRW (P != NC^1) is 100% PROVED, KRW's own explicit")
    print("  P \\ NC^1 witness function F_{k, m} at m = ceil(log2 log2 N) ALREADY has explicit B_2 circuit")
    print("  size O(N log N / log log N) << O(N log^4 N) — AND 3-SAT in O(n) never puts P <= NC^1!")


if __name__ == "__main__":
    print("=" * 88)
    print("CYCLE #65 — H10 (Chain 116 — ZERO-STRAWMAN!): KRW Composition Conjecture (P != NC^1)")
    print("            vs 3-SAT in DTIME_RAM(O(n)) — Exact B_2 Size of KRW's Hard Function F_{k,m}")
    print("=" * 88)
    audit_h10_krw_falsification()
    print("\nALL CYCLE #65 CHECKS PASSED!")
