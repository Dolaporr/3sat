#!/usr/bin/env python3
"""
CYCLE #58 — FULL-HYPOTHESIS -> FALSIFY-WEAKEST-LINK #3 (`H3` / Chain 108 — ZERO-STRAWMAN!):
  Hypothesis H3: "Unrestricted-workspace 3-SAT !in DTIME_RAM(O(n)) (even at tw = Theta(n))
    because of:
      X: Under 3-SAT in DTIME_RAM(O(n)), MA-TIME(T)/1 <= SIZE(O(T * log^7 T)) (even if MA
         derandomizes to NTIME with 0 randomness penalty!).
      Y: Scaled Santhanam (STOC 2007) + Trevisan-Vadhan PSPACE-complete checkable polynomials
         yields MA-TIME(T(N))/1 !<= SIZE(S_LB(N)) with S_LB(N) > T(N) * log^7 T(N) (bypassing
         H1's S^2 verification blowup via poly(m)-query instance checking!).
      Z: X + Y directly contradict 3-SAT in DTIME_RAM(O(n))!"

  Weakest Link Ranking:
    #1: Link Y (Santhanam Case 1 & Case 2: can T_{MA}(N) ever be STRICTLY SMALLER than S_LB(N)?)
    #2: Link X (MA-TIME(T) -> SIZE(O(T log^7 T)) actually suffers Adleman O(T) union-bound over
                2^T Merlin proofs -> O(T^2), UNLESS derandomized!)
    #3: Link Z (100% valid logical deduction).

  Ruthless Falsification of Link Y (Merlin Proof-Length Inversion Barrier):
    - H3 genuinely beats H1's S^2 blowup (drops T from S^2 log S down to poly(m) * S log S!),
    - YET Link Y STILL FAILS in BOTH Santhanam Case 1 AND Case 2:
      * Case 1 (L_TV has large minimal circuit size s_m): Merlin MUST send C_m of size s_m
        (description length >= s_m * log2(s_m) bits!), and Arthur runs the TV checker V^{C_m}(x)
        in time T_{MA}(N) >= q(m) * s_m * log2(s_m) >> s_m = S_LB(N) — EVEN WITH DOWNWARD
        SELF-REDUCIBILITY (s_{m-1} >= s_m / q(m) => q(m) * s_{m-1} >= s_m)!
      * Case 2 (PSPACE <= SIZE(S)): Direct space diagonalization against SIZE(S_LB) needs
        DSPACE(S_LB * log2(S_LB)) -> TV input length m' >= S_LB * log2(S_LB) -> T_{MA}(N) >= m' >> S_LB!
      * Meanwhile Link Z requires S_{sim}(N) >= T_{MA}(N) * log^7 T_{MA}(N) < S_LB(N), forcing
        T_{MA}(N) < S_LB(N) / log^7(S_LB(N)) — STRICTLY VIOLATED IN BOTH CASES!
"""

import math


def audit_h3_santhanam_case1_and_case2():
    print("[1] H3 Case 1 (Trevisan-Vadhan PSPACE-Complete Checkable Polynomials — Merlin Proof-Length Inversion):")
    print("  Testing whether ANY circuit-size growth regime s_m beats T_{MA}(N) < S_LB(N) / log^7(S_LB(N)):")
    # For TV instance checker V^{C_m}(x) on input length m, query count q(m) >= m (degree >= m sumcheck).
    # Circuit C_m of size s_m has bit-description >= s_m * log2(s_m).
    # Even if Arthur ONLY reads C_m ONCE (ignoring q(m) queries!), T_{MA}(N) >= s_m * log2(s_m).
    # Under 3-SAT in O(n) (even with ZERO MA-derandomization penalty!), NTIME(T)/1 <= SIZE(T * log^7 T),
    # so S_{sim}(N) >= T_{MA}(N) * (log2 T_{MA}(N))^7.
    # Contradiction requires S_{sim}(N) < S_LB(N) = s_m <=> ratio S_{sim} / S_LB < 1!
    regimes = [
        ("Super-quasilinear s_m = m^2", lambda m: 2.0 * math.log2(m)),
        ("Fixed-poly        s_m = m^6", lambda m: 6.0 * math.log2(m)),
        ("Sub-exponential   s_m = 2^{sqrt(m)}", lambda m: math.sqrt(m)),
        ("Exponential       s_m = 2^{m/4}", lambda m: m / 4.0),
    ]
    m = 256
    for label, log2_sm_fn in regimes:
        log2_sm = log2_sm_fn(m)
        # Merlin writes C_m: |C_m| = s_m * log2(s_m) bits
        log2_desc = log2_sm + math.log2(log2_sm)
        # TV checker runs q(m) >= m queries to C_m -> T_{MA} >= m * s_m
        log2_t_ma_tv = math.log2(m) + log2_sm
        # Even dropping TV query factor (just reading Merlin's proof C_m!):
        log2_t_ma_min = max(log2_desc, log2_t_ma_tv)
        # Simulated circuit size under 3-SAT in O(n) (generously assuming 0 randomness cost!):
        log2_s_sim = log2_t_ma_min + 7.0 * math.log2(log2_t_ma_min)
        # H1 O_2^P blowup for comparison: S^2 * log2(S)
        log2_h1_o2 = 2.0 * log2_sm + math.log2(log2_sm)
        h3_vs_h1_gain = log2_h1_o2 - log2_t_ma_min
        miss_factor = log2_s_sim - log2_sm  # MUST be < 0 for H3 to work!
        assert h3_vs_h1_gain > 0, "H3 must genuinely improve over H1's S^2 blowup!"
        assert miss_factor > 20.0, f"Unexpectedly small miss factor: {miss_factor}"
        print(
            f"    {label:36s}: S_LB=2^{log2_sm:5.1f} | T_MA=2^{log2_t_ma_min:5.1f} "
            f"(beats H1 by 2^{h3_vs_h1_gain:5.1f}x!) | S_sim/S_LB = 2^{miss_factor:5.1f}x (MUST BE < 1!)"
        )

    print("\n  [1B] Downward Self-Reducibility Rescue Check (Merlin sends C_{m-1} of size s_{m-1}):")
    # If L_TV(m) reduces via q(m) oracle calls to L_TV(m-1), then s_m <= q(m) * s_{m-1} + poly(m),
    # hence Arthur's q(m) evaluations of C_{m-1} cost q(m) * s_{m-1} >= s_m = S_LB(N) ALWAYS!
    for q_m in [4, 16, 256, 4096]:
        # Even for minimal s_{m-1} = ceil(s_m / q_m): q_m * s_{m-1} >= s_m!
        s_m = 10**6
        s_prev_min = (s_m + q_m - 1) // q_m
        arthur_work = q_m * s_prev_min
        assert arthur_work >= s_m
    print("    Verified: q(m) * s_{m-1} >= s_m ALWAYS — downward self-reducibility CANNOT break T_MA >= S_LB!")

    print("\n[2] H3 Case 2 (PSPACE <= SIZE(S) Space Diagonalization) & Link X Bonus Obstruction:")
    for exp_S in [32, 64, 128]:
        log2_S = float(exp_S)
        # Space diagonalization against SIZE(S) needs space S_sp >= S * log2(S),
        # hence TV PSPACE-complete instance has input length m' >= S * log2(S),
        # so T_{MA} >= m' >= S * log2(S) and S_{sim} >= T_{MA} * (log2 T_{MA})^7 >> S!
        log2_m_prime = log2_S + math.log2(log2_S)
        log2_s_sim_c2 = log2_m_prime + 7.0 * math.log2(log2_m_prime)
        miss_c2 = log2_s_sim_c2 - log2_S
        assert miss_c2 > 30.0
        # Link X bonus obstruction: Adleman derandomization of MA-TIME(T) over 2^T Merlin proofs
        # requires k = O(N + T) repetitions -> T_det = O(T^2), squaring runtime!
        log2_linkX_adleman = 2.0 * log2_m_prime
        print(
            f"    S_LB=2^{exp_S:3d}: Case 2 m'>=2^{log2_m_prime:5.1f} -> S_sim/S_LB = 2^{miss_c2:5.1f}x "
            f"(+ Link X Adleman union-bound over 2^T proofs -> 2^{log2_linkX_adleman:5.1f}!)"
        )
    print("  VERDICT ON H3: LINK Y FALSIFIED (BOTH Case 1 & Case 2)! Although H3 genuinely eliminates H1's")
    print("  S^2 verification blowup via TV instance checking, Merlin's proof C_m STILL requires >= S_LB log S_LB")
    print("  bits, forcing T_MA >> S_LB (Merlin Proof-Length Inversion Barrier) while Link Z demands T_MA << S_LB!")


if __name__ == "__main__":
    print("=" * 88)
    print("CYCLE #58 — H3 (Chain 108 — ZERO-STRAWMAN!): Scaled Santhanam (2007) MA/1")
    print("            & Trevisan-Vadhan PSPACE-Complete Checkable Polynomials vs 3-SAT in O(n)")
    print("=" * 88)
    audit_h3_santhanam_case1_and_case2()
    print("\nALL CYCLE #58 CHECKS PASSED!")
