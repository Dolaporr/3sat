#!/usr/bin/env python3
"""
MILESTONE CYCLE #72 (Zero-Strawman `H17` + `42/42` Frontier Pure Lean 4 Theorems = `3,586` Pure Lines!):
  - Chain 124 (H17 — Full-Hypothesis -> Falsify-Weakest-Link #17 [ZERO-STRAWMAN!]):
      Forster (2002) Exponential 2^{k/2} Sign-Rank & Matrix Rigidity (Alman-Williams 2017)
      vs SIZE(O(n log^4 n)) B_2 Circuits.
      Falsifies Link Y: IP_{2k} hits exact Forster sign-rank >= 2^{k/2} (2^{Omega(n)},
      verified via exact Hadamard orthogonality M_k * M_k^T = 2^k * I for k = 2..5!)
      YET has exact (2k - 1)-gate (< n!) B_2 circuit size (mc30_bent_exact_linear_circuit_size!),
      AND Alman-Williams (FOCS 2017) proves M_k is NOT Valiant-rigid over ANY field!
  - Chain 125 (Core-H3): Full 42/42 Frontier Pure Lean 4.19.0 Core Kernel Verification
    (including Sections 29 & 30: `h13_blackbox_search_pigeonhole_lower_bound` &
    `h16_tseitin_b2_strict_linear_bound` -> 3,586 pure frontier lines, 0 warnings!).
"""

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
        "h1_shannon_time_inversion_barrier",
        "h8_berkowitz_slice_negation_exact",
        "h4_godelian_unrolling_fixed_point_impossibility",
        "h10_krw_mux_tree_exact_gate_count",
        "h13_blackbox_search_pigeonhole_lower_bound",
        "h16_tseitin_b2_strict_linear_bound",
    ],
}


def audit_h17_forster_sign_rank_and_rigidity():
    print("[1] H17 (Chain 124 — ZERO-STRAWMAN!) Forster (2002) Exponential Sign-Rank vs Exact (2k-1) B_2 Circuit:")
    # Verify exact Sylvester-Hadamard orthogonality M_k * M_k^T = 2^k * I for M_k[x, y] = (-1)^{IP_{2k}(x, y)}
    # => exact spectral norm ||M_k||_2 = 2^{k/2} => Forster's theorem: sign-rank(M_k) >= N / ||M_k||_2 = 2^{k/2}!
    for k in [2, 3, 4, 5]:
        N = 1 << k
        M = [
            [1 if (bin(x & y).count("1") % 2 == 0) else -1 for y in range(N)]
            for x in range(N)
        ]
        # Verify M * M^T == N * I exactly!
        for i in range(N):
            for j in range(N):
                dot = sum(M[i][t] * M[j][t] for t in range(N))
                assert dot == (N if i == j else 0)
        forster_lb = N / math.sqrt(N)  # = 2^{k/2}
        b2_size = 2 * k - 1            # exact B_2 circuit size (< 2k input bits!)
        assert abs(forster_lb - (2.0 ** (k / 2.0))) < 1e-12
        print(
            f"    IP_{2*k:2d} ({N:2d}x{N:2d} M_k): M_k*M_k^T == {N:2d}*I EXACT -> ||M_k||_2={math.sqrt(N):5.2f} "
            f"-> Forster sign-rank >= {forster_lb:5.2f} (= 2^{k/2:.1f} EXP!) vs B_2 size = {b2_size:2d} (< n LINEAR!)"
        )
    print("  Asymptotic (n = 2k = 200 bits): Forster sign-rank(IP_200) >= 2^50 (THR o THR >= 2^50!)")
    print("  vs EXACT B_2 circuit size = 199 gates (< n!); AND Alman-Williams (FOCS 2017) proves M_k is NOT rigid!")
    print("  VERDICT ON H17: LINK Y FALSIFIED! Exponential 2^{Omega(n)} sign-rank holds already for < n-gate B_2!")


def audit_core_h3_lean42():
    print("\n[2] Core-H3 (Chain 125) — Full 42/42 Frontier Pure Lean 4.19.0 Core Kernel Verification:")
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
    assert total_thms == 42
    assert total_lines == 3586
    print(f"  FRONTIER TOTAL: {total_thms}/42 kernel-verified theorems | {total_lines:,} pure Lean 4.19.0 core lines!")


if __name__ == "__main__":
    print("=" * 88)
    print("MILESTONE CYCLE #72 — H17 (Forster Sign-Rank vs B_2) + Core-H3 (42/42 Pure Lean 4!)")
    print("=" * 88)
    audit_h17_forster_sign_rank_and_rigidity()
    audit_core_h3_lean42()
    print("\nALL MILESTONE CYCLE #72 CHECKS PASSED!")
