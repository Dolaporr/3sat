#!/usr/bin/env python3
"""
Cycle #78 — Zero-Strawman Full Hypothesis H23 (Chain 132):
Boolean Fourier Analysis (KKL 1988 + Friedgut 1999 Sharp 3-SAT Threshold +
OSSS 2005 Influence Inequality + LMN / Tal 2017 Fourier Tails) vs SIZE(O(n log^4 n)) & O(n) RAM.

Full Hypothesis H23:
  X: At critical density alpha_c ~= 4.267, 3-SAT has a sharp threshold (Friedgut 1999),
     high total influence, high Fourier degree, and high noise sensitivity.
  Y: Fourier tail decay (LMN / Tal / CHRT) and OSSS influence inequalities rule out
     SIZE(O(n log^4 n)) circuits and O(n)-time RAMs achieving maximal influence, Fourier
     degree, L1 norm, and noise sensitivity.
  Z: Contradiction ==> 3-SAT not in DTIME_RAM(O(n)).

Weakest Link Ranked #1: Y — FALSIFIED BY 4 CONSTRUCTIVE EXACT SPECTRAL COUNTEREXAMPLES:
  1. Non-Monotone Exact Maxima in < n B_2 Gates:
     - Parity_n (n - 1 B_2 gates, O(n) RAM) hits the ABSOLUTE global max total influence
       I(Parity_n) = n, max degree W^{=n} = 1.000000, and NS_{1/n} -> (1 - e^{-2})/2 = 0.4323!
     - IP_{2k} (2k - 1 < n B_2 gates) hits the EXACT Cauchy-Schwarz global max Fourier L1 norm
       L1(IP_{2k}) = 2^k = 2^{n/2} (flat spectrum |f_hat(S)| = 2^{-k} on all 2^{2k} subsets)!
  2. Monotone Global Maxima in <= 5 n B_2 Gates:
     - Maj_n (explicit <= 5 n-gate B_2 adder-tree circuit, verified exhaustively on all 2^n
       inputs for n = 5, 7, 9, 11!) hits the EXACT global max total influence I(Maj_n) among
       ALL monotone Boolean functions (Harper/Kruskal-Katona ceiling ~ sqrt(2/pi) * sqrt(n))!
     - Recursive Maj_3 (explicit 2n - 2-gate MONOTONE AND/OR circuit, verified 512/512 exact
       at n = 9!) hits exact I(RMaj_3) = (3/2)^d = n^{0.369} and NS_delta = Omega(1) at n^{-0.369}!
  3. OSSS Linear Ceiling: For EVERY Boolean function f: {0,1}^n -> {0,1},
     Var(f) / max_i Inf_i(f) <= n (NEVER superlinear omega(n)!).
  4. LMN / Tal Fourier-Tail Vacuity: At S = n log^4 n, Tal's bound 2*exp(-n/(log2 S)^{d-1})
     exceeds 1.0 (100% vacuous!) already at depth d = 6 (vs RAM depth d = Theta(n))!
"""

import math
import random


def fast_wht(vals):
    """Exact Walsh-Hadamard Transform of f: {0,1}^n -> {-1, +1} (normalized by 2^n)."""
    N = len(vals)
    a = [float(v) for v in vals]
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return [x / N for x in a]


def exact_influences_and_var(n: int, pm_vals):
    """Compute exact coordinate influences Inf_i(f) and Var(f) from +-1 truth table."""
    N = 1 << n
    assert len(pm_vals) == N
    mean = sum(pm_vals) / N
    var = 1.0 - mean * mean  # exact Var for +-1 valued f
    infs = []
    for i in range(n):
        bit = 1 << i
        flips = 0
        for x in range(N):
            if pm_vals[x] != pm_vals[x ^ bit]:
                flips += 1
        infs.append(flips / N)
    return infs, var


def audit_1_nonmonotone_spectral_maxima():
    print("=" * 78)
    print("AUDIT 1: Non-Monotone Exact Spectral Maxima in n - 1 B_2 Gates (Parity_n & IP_{2k})")
    print("=" * 78)

    # 1a. Parity_n: exact n - 1 XOR gates
    for n in [4, 6, 8, 10]:
        N = 1 << n
        pm_vals = [1 if (bin(x).count("1") % 2 == 0) else -1 for x in range(N)]
        wht = fast_wht(pm_vals)
        infs, var = exact_influences_and_var(n, pm_vals)
        tot_inf = sum(infs)
        top_weight = wht[N - 1] ** 2
        delta = 1.0 / n
        ns_delta = 0.5 * (1.0 - (1.0 - 2.0 * delta) ** n)
        assert abs(tot_inf - n) < 1e-12
        assert abs(top_weight - 1.0) < 1e-12
        assert abs(var - 1.0) < 1e-12
        print(
            f"  Parity_{n:2d}: gates={n-1:2d}, I(f)={tot_inf:6.3f} (100% max!), "
            f"W^{{=n}}={top_weight:.6f}, NS_{{1/n}}={ns_delta:.4f}"
        )

    # 1b. IP_{2k}: exact 2k - 1 B_2 gates (k AND + k-1 XOR) -> EXACT Cauchy-Schwarz max L1 = 2^k!
    for k in [2, 3, 4, 5]:
        n = 2 * k
        N = 1 << n
        pm_vals = []
        for x in range(N):
            a = x & ((1 << k) - 1)
            b = x >> k
            ip = bin(a & b).count("1") & 1
            pm_vals.append(-1 if ip else 1)
        wht = fast_wht(pm_vals)
        l1_norm = sum(abs(c) for c in wht)
        max_coeff = max(abs(c) for c in wht)
        min_coeff = min(abs(c) for c in wht)
        expected_coeff = 2.0 ** (-k)
        assert abs(max_coeff - expected_coeff) < 1e-12
        assert abs(min_coeff - expected_coeff) < 1e-12
        assert abs(l1_norm - (2 ** k)) < 1e-9
        print(
            f"  IP_{n:2d} (k={k}): gates={2*k - 1:2d} < n, |f_hat(S)|={expected_coeff:.5f} (EXACT FLAT!), "
            f"L1(f)={l1_norm:5.1f} = 2^{{n/2}} (100% Cauchy-Schwarz max!)"
        )


def eval_maj_b2_circuit(x_bits):
    """
    Explicit <= 5 n-gate B_2 circuit for Majority_n (odd n):
    Counts popcount(x_bits) via exact 5-gate Full Adders (and 2-gate Half Adders) in a
    carry-save / ripple counter tree, then compares count >= (n + 1) // 2 via a ripple subtractor.
    Returns (maj_bit, exact_b2_gate_count).
    """
    n = len(x_bits)
    assert n % 2 == 1
    gates = 0

    def half_adder(a, b):
        nonlocal gates
        s = a ^ b       # 1 XOR
        c = a & b       # 1 AND
        gates += 2
        return s, c

    def full_adder(a, b, cin):
        nonlocal gates
        t = a ^ b       # 1 XOR
        s = t ^ cin     # 1 XOR
        g1 = a & b      # 1 AND
        g2 = cin & t    # 1 AND
        cout = g1 | g2  # 1 OR
        gates += 5
        return s, cout

    # Column-wise carry-save reduction of bit-columns (each FA reduces total bits by 1 at cost 5 gates!)
    # Total bits starts at n, final binary count has L = bit_length(n) bits -> at most n - L reductions <= 5 n gates!
    cols = {0: list(x_bits)}
    bit_pos = 0
    while True:
        # Find lowest column with >= 2 bits
        found = None
        for k in sorted(cols.keys()):
            if len(cols[k]) >= 2:
                found = k
                break
        if found is None:
            break
        col = cols[found]
        cols.setdefault(found + 1, [])
        if len(col) >= 3:
            a, b, c = col.pop(), col.pop(), col.pop()
            s, cout = full_adder(a, b, c)
            col.append(s)
            cols[found + 1].append(cout)
        else:
            a, b = col.pop(), col.pop()
            s, cout = half_adder(a, b)
            col.append(s)
            cols[found + 1].append(cout)

    L = n.bit_length()
    count_bits = [cols.get(k, [0])[0] if cols.get(k) else 0 for k in range(L)]

    # Compare count >= thresh = (n + 1) // 2 in <= 3 * L B_2 gates (MSB-to-LSB comparator)
    thresh = (n + 1) // 2
    gt = 0
    eq = 1
    for k in range(L - 1, -1, -1):
        cb = count_bits[k]
        tb = (thresh >> k) & 1
        # If tb == 0: gt' = gt | (eq & cb), eq' = eq & (~cb)
        # If tb == 1: gt' = gt,             eq' = eq & cb
        if tb == 0:
            gt = gt | (eq & cb)
            eq = eq & (1 ^ cb)
            gates += 3
        else:
            eq = eq & cb
            gates += 1
    maj = gt | eq
    gates += 1
    return maj, gates


def eval_rmaj3_monotone_circuit(x_bits):
    """
    Explicit 2*(n - 1)-gate STRICTLY MONOTONE (AND/OR only!) circuit for Recursive Maj_3
    on n = 3^d bits: each node computes Maj_3(a,b,c) = (a & b) | (c & (a | b)) in EXACTLY 4 gates!
    """
    n = len(x_bits)
    if n == 1:
        return x_bits[0], 0
    assert n % 3 == 0
    step = n // 3
    a, ga = eval_rmaj3_monotone_circuit(x_bits[0:step])
    b, gb = eval_rmaj3_monotone_circuit(x_bits[step:2 * step])
    c, gc = eval_rmaj3_monotone_circuit(x_bits[2 * step:3 * step])
    # Exact 4 monotone gates: (a & b) | (c & (a | b))
    t1 = a & b
    t2 = a | b
    t3 = c & t2
    out = t1 | t3
    return out, ga + gb + gc + 4


def audit_2_monotone_global_maxima():
    print("\n" + "=" * 78)
    print("AUDIT 2: Monotone Global Maxima in <= 5 n B_2 Gates (Maj_n & 2n-2 Monotone RMaj_3)")
    print("=" * 78)

    # 2a. Exhaustive verification of explicit <= 5 n-gate B_2 Majority_n circuit for n = 5, 7, 9, 11
    for n in [5, 7, 9, 11]:
        N = 1 << n
        pm_vals = []
        g_count = None
        for mask in range(N):
            bits = [(mask >> i) & 1 for i in range(n)]
            maj_c, g = eval_maj_b2_circuit(bits)
            if g_count is None:
                g_count = g
            else:
                assert g == g_count
            maj_true = 1 if sum(bits) >= (n + 1) // 2 else 0
            assert maj_c == maj_true
            pm_vals.append(-1 if maj_true else 1)
        infs, var = exact_influences_and_var(n, pm_vals)
        tot_inf = sum(infs)
        exact_mon_max = n * math.comb(n - 1, (n - 1) // 2) / (2 ** (n - 1))
        assert abs(tot_inf - exact_mon_max) < 1e-12
        assert g_count <= 5 * n
        print(
            f"  Maj_{n:2d}: {N:4d}/{N:4d} exact, gates={g_count:2d} ({g_count/n:.2f}*n <= 5n), "
            f"I(Maj)={tot_inf:.5f} = EXACT global monotone max!"
        )

    # 2b. Exhaustive verification of 2(n-1)-gate strictly monotone RMaj_3 for d = 1 (n=3), d = 2 (n=9)
    for d in [1, 2]:
        n = 3 ** d
        N = 1 << n
        pm_vals = []
        g_count = None
        for mask in range(N):
            bits = [(mask >> i) & 1 for i in range(n)]
            out, g = eval_rmaj3_monotone_circuit(bits)
            assert g == 2 * (n - 1)
            g_count = g
            pm_vals.append(-1 if out else 1)
        infs, var = exact_influences_and_var(n, pm_vals)
        tot_inf = sum(infs)
        expected_inf = (1.5) ** d
        assert abs(tot_inf - expected_inf) < 1e-12
        assert abs(var - 1.0) < 1e-12
        print(
            f"  RMaj_3 (d={d}, n={n}): {N:3d}/{N:3d} exact, STRICTLY MONOTONE gates={g_count:2d} = 2(n-1), "
            f"exact I(RMaj_3)={tot_inf:.5f} = (3/2)^d!"
        )


def audit_3_osss_ceiling_and_tal_vacuity():
    print("\n" + "=" * 78)
    print("AUDIT 3: OSSS Exact Linear Ceiling (<= n) & Tal (2017) Fourier-Tail Vacuity")
    print("=" * 78)

    # 3a. Verify OSSS bound Var(f) / max_i Inf_i(f) <= n on 100 random balanced functions (n = 8)
    rng = random.Random(20261207)
    n = 8
    N = 1 << n
    max_osss = 0.0
    for _ in range(100):
        # Balanced random truth table
        vals = [1] * (N // 2) + [-1] * (N // 2)
        rng.shuffle(vals)
        infs, var = exact_influences_and_var(n, vals)
        osss_lb = var / max(infs)
        assert osss_lb <= n + 1e-12
        max_osss = max(max_osss, osss_lb)
    print(
        f"  [OSSS] 100/100 random balanced n={n} functions satisfy Var(f)/max_i Inf_i(f) <= {n} "
        f"(max observed = {max_osss:.4f} <= n; NEVER superlinear!)"
    )

    # 3b. Tal (2017) AC^0 Fourier tail bound: W^{>= k}(f) <= 2 * exp(-k / (log2 S)^{d-1})
    # For S = n * (log2 n)^4 at n = 2^20 and k = n:
    n_big = 1 << 20
    S_big = n_big * (20 ** 4)
    log_S = math.log2(S_big)
    print(f"  [Tal 2017] n=2^20, S=n*log^4(n) (log2 S = {log_S:.2f}), testing W^{{>= n}} tail bound:")
    for d in [2, 4, 6, 8, 12]:
        denom = log_S ** (d - 1)
        bound = 2.0 * math.exp(-n_big / denom)
        status = "VACUOUS (>= 1.0!)" if bound >= 1.0 else "nontrivial"
        print(f"    depth d={d:2d}: (log2 S)^(d-1) = {denom:.3e}, Tal tail bound = {bound:.4e} [{status}]")
        if d >= 6:
            assert bound >= 1.0


def main():
    audit_1_nonmonotone_spectral_maxima()
    audit_2_monotone_global_maxima()
    audit_3_osss_ceiling_and_tal_vacuity()
    print("\nALL H23 BOOLEAN FOURIER / OSSS / KKL FALSIFICATION AUDITS PASSED!")


if __name__ == "__main__":
    main()
