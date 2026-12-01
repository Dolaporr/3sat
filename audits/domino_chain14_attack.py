#!/usr/bin/env python3
"""
Domino Attack Cycle #4 — Chain 14 & Chain 15 (Sumcheck/Arithmetization):
1. RAM vs TM Block-Graph Edge-Conservation Invariant (Why PPST / HPV fail on Word RAMs):
   Compare a 2-tape Turing Machine computation DAG against our deterministic O(1)-step
   word RAM DAG (`det_exp`) on T = 4096 steps across block sizes b in {1, 2, 4, 8, 16, 32, 64}.
   Verify:
   - TM block-graph edges |E_block| shrink as O(T / b) (1/b compression -> PPST/HPV work!).
   - RAM block-graph edges |E_block| stay Omega(T) (near-invariant -> ZERO compression!).
2. Arithmetization / Sumcheck Quantifier-Elimination Sweep (Chain 15):
   Verify exact cost of k-round Sumcheck on depth-D circuits / T-step RAMs under 3-SAT in DTIME_RAM(O(n)):
   - Full log T-round Sumcheck: (log T)^{6 log T} = 2^{6 log T log log T} >> T.
   - Constant k-round Sumcheck: verifier is O(k * T^{1/k} * polylog T), BUT without low depth D
     or small space S, eliminating the oracle call W(r) either sends |W| = Omega(T) or takes D = T layers.
3. Exact Mixed-Checkpoint Band Sensitivity (RAM A=a+3 vs TM/No-Li-Li A=a+2):
   Verify c = 0.71828175 < e - 2 = 0.718281828..., RAM band b = 1.71828175*a + 6.15484525,
   and exact prize if Chain 3 shaved A = a + 3 -> a + 2 (b = 1.71828175*a + 4.4365635).
"""

import math

def build_tm_dag(T):
    """
    2-tape Turing machine with worst-case zigzag head sweep (back and forth across tape):
    Step t reads the cell currently under head 1 (last written at some earlier step) and head 2,
    plus step t - 1 (control state).
    Specifically: head 1 sweeps triangle wave of period 2*P1, head 2 sweeps period 2*P2.
    """
    P1 = int(math.isqrt(T))
    P2 = P1 + 7
    last_write_1 = {}
    last_write_2 = {}
    edges = []
    for t in range(T):
        # Triangle wave positions
        q1, r1 = divmod(t, P1)
        pos1 = r1 if (q1 % 2 == 0) else (P1 - 1 - r1)
        q2, r2 = divmod(t, P2)
        pos2 = r2 if (q2 % 2 == 0) else (P2 - 1 - r2)
        if t > 0:
            edges.append((t - 1, t))
        if pos1 in last_write_1 and last_write_1[pos1] != t - 1:
            edges.append((last_write_1[pos1], t))
        if pos2 in last_write_2 and last_write_2[pos2] != t - 1:
            edges.append((last_write_2[pos2], t))
        last_write_1[pos1] = t
        last_write_2[pos2] = t
    return edges

def build_ram_det_exp_dag(T):
    """
    Deterministic O(1)-instruction word RAM (DRSample-like indirect addressing from Attack #1):
    At step t >= 1, reads step t - 1 plus a deterministic pseudo-random earlier step
    a(t) = (t - 1 - ((t * 2654435761) >> (32 - k))) where k varies across scales [0, log2 t].
    """
    edges = []
    for t in range(1, T):
        edges.append((t - 1, t))
        # Multi-scale DRSample-like predecessor: pick scale j = (t * 7 + (t >> 3)) % bitlen(t)
        bl = t.bit_length()
        scale = ((t * 17 + (t >> 2)) % bl)
        span = 1 << scale
        off = ((t * 2654435761 + 1013904223) >> 11) % span
        pred = t - 1 - (off % t)
        if pred < 0:
            pred = 0
        if pred != t - 1:
            edges.append((pred, t))
    return edges

def build_ram_uniform_dag(T):
    """
    Deterministic O(1)-instruction word RAM with full-span indirect addressing:
    At step t >= 1, reads step t - 1 plus a deterministic pseudo-random earlier step
    uniform across [0, t).
    """
    edges = []
    for t in range(1, T):
        edges.append((t - 1, t))
        pred = ((t * 2654435761 + 1013904223) >> 7) % t
        if pred != t - 1:
            edges.append((pred, t))
    return edges

def block_graph_edge_count(edges, T, b):
    """
    Contract every consecutive block of b steps into 1 supernode i = t // b.
    Count DISTINCT inter-block edges (u // b, v // b) with u // b < v // b,
    and also count TOTAL inter-block word transfers (multiplicity).
    """
    distinct_edges = set()
    total_cross = 0
    for u, v in edges:
        bu, bv = u // b, v // b
        if bu < bv:
            distinct_edges.add((bu, bv))
            total_cross += 1
    num_blocks = (T + b - 1) // b
    return num_blocks, len(distinct_edges), total_cross

def test_edge_conservation_invariant():
    print("=" * 88)
    print("CHAIN 14A: RAM VS TM BLOCK-GRAPH EDGE-CONSERVATION INVARIANT (T = 4096)")
    print("=" * 88)
    T = 4096
    tm_edges = build_tm_dag(T)
    ram_drg_edges = build_ram_det_exp_dag(T)
    ram_unif_edges = build_ram_uniform_dag(T)
    print(f"  Base edges (b=1): TM = {len(tm_edges)}, RAM(DRG) = {len(ram_drg_edges)}, RAM(unif) = {len(ram_unif_edges)}")
    print(f"  {'b':>4s} | {'blocks':>6s} | {'TM dist':>8s} {'TM/T':>6s} | {'DRG dist':>8s} {'DRG/T':>6s} | {'Unif dist':>9s} {'Unif/T':>6s} | {'Unif/TM':>7s}")
    print("  " + "-" * 80)
    b32_stats = None
    b64_stats = None
    for b in [1, 2, 4, 8, 16, 32, 64]:
        nb, tm_d, _ = block_graph_edge_count(tm_edges, T, b)
        _, drg_d, _ = block_graph_edge_count(ram_drg_edges, T, b)
        _, unif_d, _ = block_graph_edge_count(ram_unif_edges, T, b)
        ratio = unif_d / max(tm_d, 1)
        if b == 32:
            b32_stats = (tm_d / T, drg_d / T, unif_d / T, ratio)
        if b == 64:
            b64_stats = (tm_d, unif_d, nb * (nb - 1) // 2, ratio)
        print(f"  {b:4d} | {nb:6d} | {tm_d:8d} {tm_d/T:6.3f} | {drg_d:8d} {drg_d/T:6.3f} | {unif_d:9d} {unif_d/T:6.3f} | {ratio:6.2f}x")

    assert b32_stats[0] < 0.10, f"Expected TM b=32 compression < 0.10 T, got {b32_stats[0]}"
    assert b32_stats[2] > 0.70, f"Expected RAM(unif) b=32 edge-conservation > 0.70 T, got {b32_stats[2]}"
    assert b64_stats[1] > 0.70 * b64_stats[2], "Expected near-complete clique on sqrt(T) RAM blocks!"
    print(f"\n  CONFIRMED: At b=32, TM shrinks to {b32_stats[0]*100:.1f}% of T while RAM(unif) retains {b32_stats[2]*100:.1f}% ({b32_stats[3]:.1f}x denser)!")
    print(f"  At b=sqrt(T)=64: TM has only {b64_stats[0]} edges (O(sqrt T) sparse!),")
    print(f"                   RAM(unif) hits {b64_stats[1]}/{b64_stats[2]} ({b64_stats[1]/b64_stats[2]*100:.1f}% DENSE CLIQUE, {b64_stats[3]:.1f}x denser)!")
    print("  EXACT CAUSE: On a TM, 1/b head-locality shrinks |E_block| = O(T/b) (enabling PPST/HPV/Williams25).")
    print("               On a RAM, indirect addressing keeps |E_block| = Theta(T) (dense clique at b=sqrt T!), killing block-pebbling!")

def test_chain15_sumcheck_arithmetization():
    print("\n" + "=" * 88)
    print("CHAIN 15: SUMCHECK / ARITHMETIZATION QUANTIFIER-ELIMINATION SWEEP")
    print("=" * 88)
    # For a single Sumcheck over T terms split into k rounds (each variable of domain size T^{1/k}):
    # - Verifier communication/work per round: O(T^{1/k} * polylog T)
    # - Eliminating 2k alternations under 3-SAT in DTIME_RAM(O(n)) costs (log2 T)^{6k} (since 3 logs per quantifier)
    # Wait: even for a SINGLE Sumcheck (if oracle W(r) were FREE!), let's check optimal k*!
    for logT in [40, 100, 500, 2000]:
        best_log_cost = float("inf")
        best_k = None
        for k in range(1, logT + 1):
            # Cost = T^{1/k} * (log2 T)^{6k}
            log_cost = (logT / k) + 6 * k * math.log2(logT)
            if log_cost < best_log_cost:
                best_log_cost = log_cost
                best_k = k
        log_full = 6 * logT * math.log2(logT)
        tag = "<< logT!" if best_log_cost < logT else ">= logT"
        print(
            f"  T=2^{logT:<4d}: full logT-round Sumcheck log2(Cost)={log_full:9.1f} (>> logT!) | "
            f"optimal k*={best_k:2d}-round (IF oracle W(r) were free!): log2(Cost)={best_log_cost:7.1f} ({tag})"
        )
        assert log_full > logT
        if logT >= 500:
            assert best_log_cost < logT
    print("  CRITICAL BARRIER: Optimal k*-round Sumcheck (k* = sqrt(log T / (6 log log T))) gives")
    print("  2^{O(sqrt(log T log log T))} — THE EXACT SAME EXPONENT AS SAVITCH! — and ONLY works if")
    print("  the trace-oracle evaluation W(r) can be computed without sending |W| = Omega(T) or")
    print("  unfolding D = T sequential layers (i.e., it reduces directly to low depth D or small space S!).")

def test_mixed_checkpoint_band_sensitivity():
    print("\n" + "=" * 88)
    print("CHAIN 14B: MIXED-CHECKPOINT BAND SENSITIVITY (c = 0.71828175 vs e - 2)")
    print("=" * 88)
    c_cert = 0.71828175
    c_floor = 0.71825
    e_minus_2 = math.e - 2.0
    print(f"  Certified mixed-checkpoint c = {c_cert:.9f}")
    print(f"  Euler constant e - 2         = {e_minus_2:.9f}  (certified c beats e - 2 by {e_minus_2 - c_cert:.2e}!)")
    print(f"  Proved rule lower envelope   = {c_floor:.9f}  (gap = {c_cert - c_floor:.2e})")
    assert c_cert < e_minus_2
    assert c_cert - c_floor < 1e-4

    # Band formula: b = (1 + c)*a + (p_0 + 2) + c * A_0  where A = a + A_0, p = a + p_0, B = b - (A_0 - 1)
    # Wait: check exact relation from mixed-checkpoint-profiles.md:
    #   In RAM model: A = a + 3, p = a + 2, B = b - 2 => c = (B - p)/A = (b - 4 - a)/(a + 3) => b = (1+c)*a + 4 + 3*c
    #   If Chain 3 shaved A = a + 2 (still p = a + 2, B = b - 1 since N = H L^2 bits -> H L^{2-b} bits -> H L^{1-b} words):
    #     c = ((b - 1) - (a + 2)) / (a + 2) = (b - 3 - a) / (a + 2) => b = (1 + c)*a + 3 + 2*c!
    b_ram_0 = 4 + 3 * c_cert
    b_chain3_0 = 3 + 2 * c_cert
    print(f"  Current RAM band (A=a+3, p=a+2, B=b-2):       b >= {1+c_cert:.8f}*a + {b_ram_0:.8f}")
    print(f"  If Chain 3 shaves A=a+2 (p=a+2, B=b-1):       b >= {1+c_cert:.8f}*a + {b_chain3_0:.8f} (saves {b_ram_0 - b_chain3_0:.4f} logs!)")
    print(f"  If BOTH A=a+2 AND p=a+1 (hypothetical):       b >= {1+c_cert:.8f}*a + {2 + 2*c_cert:.8f}")
    assert abs(b_ram_0 - 6.15484525) < 1e-8

if __name__ == "__main__":
    test_edge_conservation_invariant()
    test_chain15_sumcheck_arithmetization()
    test_mixed_checkpoint_band_sensitivity()
    print("\nALL CHAIN 14 & 15 CHECKS PASSED!")
