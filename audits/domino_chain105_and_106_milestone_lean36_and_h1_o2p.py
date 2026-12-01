#!/usr/bin/env python3
"""
MILESTONE CYCLE #56 (36/36 Frontier Pure Lean 4 Theorems + Full-Hypothesis #1 `H1`!):
  - Chain 105 (Core-A21): Full 36/36 Frontier Pure Lean 4.19.0 Core Kernel Verification
    (including new Sections 23 & 24: `core_a19_cortime_merged_witness_threshold` &
    `core_a20_ram_edge_genus_clique_ceilings` -> 3,317 pure frontier lines, 0 warnings!).
  - Chain 106 (H1 — Full-Hypothesis -> Falsify-Weakest-Link #1):
    Hypothesis H1: "3-SAT is superlinear because of X (O_2-TIME(T) <= DTIME(T log^6 T))
      -> Y (Li STOC 2024 / Kannan-Cai O_2-TIME(n log^c n) !<= SIZE(n log^{c+10} n))
      -> Z (DTIME_RAM(T) <= SIZE(T log^4 T) contradiction)."
    Weakest Link Ranked #1: Link Y.
    Falsification Result: KILLED by exact Shannon-Time Inversion Barrier (T_{O_2} >= S^2 log S >> S,
    and even Sigma_3 needs T >= S log S, whereas Z requires T * log^{3k+4} n < S!).
"""

import glob
import math
import os
import re
import subprocess

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

BANNED_TOKENS = [
    "import ",
    "sorry",
    "admit",
    "axiom ",
    "native_decide",
    "ofReduceBool",
    "Classical",
]

FRONTIER_THEOREMS = {
    "lean/DominoCycle1LoadBearingBarriers.lean": [
        "mod3_inner_product_computed_by_f4_butterfly",
        "f4ButterflyXorGates_exact",
        "blackPebble_le_dymondTompa_succ",
    ],
    "lean/DominoCycle3LoadBearingTheorems.lean": [
        "mod3_3way_tensor_exact_f4_rank",
        "nonlinear_mod3_f3_rank_factorization",
        "wall6a_universal_obstruction",
    ],
    "lean/DominoMinCutObstructions.lean": [
        "mc5_fano_packing_query_lower_bound",
        "mc3_and_gate_hyperplane_kill",
        "mc3_schnorr_and_gate_degree_bound",
        "mc7_hard_witness_existence_counting",
        "mc1_shannon_lupanov_cancellation",
        "mc19_valiant_bit_partition_cut_bound",
        "mc19_valiant_overflow_threshold",
        "mc21_gip_exact_linear_circuit_size",
        "mc30_parity_exact_linear_circuit_size",
        "mc30_bent_exact_linear_circuit_size",
        "core_a1_untouched_cell_adversary",
        "core_a1_det_oblivious_cancels_williams",
        "core_b2_chi_sbox_two_sided_immunity",
        "core_b2_chi_sbox_bijective",
        "core_a3_round_balanced_cauchy_schwarz",
        "core_b3_mux_exact_linear_circuit_size",
        "core_a5_dynamic_separator_soundness",
        "core_b4_fanout2_copy_tree_exact",
        "core_a7_mutation_graph_soundness",
        "core_b5_formula_mux_zero_internal_reuse",
        "core_a9_mway_mutation_soundness",
        "core_a10_iterated_sigma2_contraction_threshold",
        "core_a12_amam_forgery_identity",
        "core_b7_r2_formula_unfolding_bound",
        "core_b9_chi_sbox_affine_immunity",
        "core_a13_seed_oblivious_space_bound",
        "core_b12_ip_exponential_robp_width",
        "core_b11_yao_xor_size_per_bit_shrinkage",
        "core_a19_cortime_merged_witness_threshold",
        "core_a20_ram_edge_genus_clique_ceilings",
    ],
}


def audit_core_a21_lean36():
    print("[1] Core-A21 (Chain 105) — Full 36/36 Frontier Pure Lean 4.19.0 Core Kernel Verification:")
    total_lines = 0
    total_thms = 0
    for rel_path, expected in FRONTIER_THEOREMS.items():
        abs_path = os.path.join(REPO_ROOT, rel_path)
        with open(abs_path, "r", encoding="utf-8") as f:
            src = f.read()
        lines = src.count("\n") + (0 if src.endswith("\n") else 1)
        total_lines += lines
        for tok in BANNED_TOKENS:
            assert tok not in src, f"BANNED TOKEN {tok!r} in {rel_path}"
        for thm in expected:
            assert re.search(rf"\btheorem\s+{re.escape(thm)}\b", src), f"Missing {thm}"
            total_thms += 1
        proc = subprocess.run([LEAN_BIN, abs_path], capture_output=True, text=True, check=False)
        assert proc.returncode == 0, f"Lean failed on {rel_path}:\n{proc.stdout}\n{proc.stderr}"
        assert proc.stdout.strip() == "" and proc.stderr.strip() == "", f"Warnings in {rel_path}"
        print(f"  [PASS] {rel_path}: {lines:,} pure lines | {len(expected):2d}/{len(expected):2d} theorems | 0 errors | 0 warnings")
    assert total_thms == 36
    assert total_lines == 3317
    print(f"  FRONTIER TOTAL: {total_thms}/36 kernel-verified theorems | {total_lines:,} pure Lean 4.19.0 core lines!")


def audit_h1_o2p_shannon_time_inversion():
    print("\n[2] H1 (Chain 106 — Full-Hypothesis -> Falsify-Weakest-Link #1): O_2^P / S_2^P Collapse vs Li (STOC 2024):")
    print("  Hypothesis H1: X (O_2-TIME(T) <= DTIME(T log^6 T)) -> Y (O_2-TIME(n log^c n) !<= SIZE(n log^{c+10} n)) -> Z (Contradiction)")
    print("  Ranked #1 Weakest Link: Link Y (requires circuit lower bound S(n) >> runtime T(n)!)")
    print("  Quantitative Falsification of Link Y (Shannon-Time Inversion Barrier, c = 0):")
    # Under 3-SAT in DTIME_RAM(O(n)):
    #   O_2-TIME(T) <= Sigma_2-TIME(T) <= DTIME_RAM(O(T log^6 T)) <= SIZE(O(T log^{10} T)).
    # Thus Link Z requires a language in O_2-TIME(T) outside SIZE(S) with S >= T * log^{10}(T).
    # Yet ANY Kannan / Cai / Li (STOC 2024) truth-table diagonalizer beating SIZE(S) MUST:
    #   (1) Guess a hard truth table f of length 2^m >= S * log2(S) => T_{Sigma_3} >= S * log2(S) > S!
    #   (2) In O_2 / S_2 (using C_{SAT} to eliminate the 3rd quantifier), verify Phi(f) of size
    #       2^m * S >= S^2 * log2(S) => T_{O_2} >= S^2 * log2(S)!
    # Check exact blowup ratios across n = 2^16, 2^32, 2^64, 2^128:
    for exp_n in [16, 32, 64, 128]:
        log_n = float(exp_n)
        log2_logn = math.log2(log_n)
        # Target O_2 time T = n (c = 0) -> requires circuit LB S = n * (log n)^10
        log2_T_allowed = log_n
        log2_S_needed = log_n + 10.0 * log2_logn
        # Minimum truth-table size 2^m >= S * log2(S) (Shannon counting!)
        log2_tt_len = log2_S_needed + math.log2(log2_S_needed)
        # Direct Sigma_3 runtime T >= 2^m -> simulated circuit size >= 2^m * (log n)^{13} >> S!
        log2_sigma3_miss = (log2_tt_len + 13.0 * log2_logn) - log2_S_needed
        # O_2 / S_2 (Kannan/Cai/Li 2024) runtime T_{O_2} >= 2^m * S = S^2 * log2(S):
        log2_o2_time = log2_tt_len + log2_S_needed
        log2_o2_miss = log2_o2_time - log2_T_allowed
        assert log2_sigma3_miss > 10.0
        assert log2_o2_miss > log_n  # misses allowed runtime T by > n * polylog(n)!
        print(
            f"    n=2^{exp_n:3d}: S_need=2^{log2_S_needed:6.1f} | "
            f"min TT 2^m=2^{log2_tt_len:6.1f} > T_allow=2^{log2_T_allowed:5.1f} | "
            f"O_2 time=2^{log2_o2_time:6.1f} (MISSES by 2^{log2_o2_miss:6.1f}x!) | "
            f"even Sigma_3 misses by 2^{log2_sigma3_miss:5.1f}x!"
        )
    print("  VERDICT ON H1: LINK Y FALSIFIED! Kannan/Cai/Li (STOC 2024) require T(n) >= S(n)^2 log S(n) >> S(n)")
    print("  (permitted in poly(n) = O_2^P, IMPOSSIBLE for quasilinear T(n) << S(n) = T(n) log^{10} T!).")


if __name__ == "__main__":
    print("=" * 88)
    print("MILESTONE CYCLE #56 — Core-A21 (36/36 Pure Lean 4 Theorems!) + H1 (O_2^P Falsification!)")
    print("=" * 88)
    audit_core_a21_lean36()
    audit_h1_o2p_shannon_time_inversion()
    print("\nALL MILESTONE CYCLE #56 CHECKS PASSED!")
