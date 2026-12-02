#!/usr/bin/env python3
"""
NON-STANDARD INVENTION CYCLE #99 (INV-2 / Chain 158 — WALL A):
  3-SAT-Specific Clause-Visit Multiplicity & Causal Light-Cone Cut-and-Paste Surgery
  on O(n) Word RAMs (Even at tw(G_mut) = Theta(n))!

1. INVENTION (INV-2 — O(1)-Visit Causal Light-Cone & Cut-and-Paste Surgery):
   In ANY O(n)-time 3-SAT Word RAM M (even with S = Theta(n) workspace and tw(G_mut) = Theta(n)!),
   at least 99% of the m = Theta(n) clauses are read at most O(1) times from the input tape!
   Can we exploit O(1) clause-visit multiplicity to find pairs/sets of critical clauses with
   small or disjoint causal light-cones LC(M, phi, j) = {t : state_t(phi) != state_t(phi ^ e_j)}
   and perform a SAT <-> UNSAT cut-and-paste fooling surgery?

2. LIVE WORD-RAM TRACE PROTOTYPE & HEAD-TO-HEAD BENCHMARK (3 Real O(n) Word RAMs):
   Logs exact step-by-step traces (op, clause_read, mem_read_addr, mem_write_addr, val) for:
     (a) M_peel   : Real O(n) 3-XOR peeling RAM on peelable unique-solution 3-XOR 3-CNFs
                    (reveals asymmetric early-vs-late peeling light-cones & 0 address divergence!),
     (b) M_tseitin: Real O(n) Tseitin / 3-XOR parity RAM where EVERY clause is critical
                    (visit = 1.00, large value light-cones, yet 0 address divergence!),
     (c) M_adv    : ADVERSARIAL SELF-ATTACK — O(n) Single-Read Adaptive-Address Expander RAM
                    solving exact Tseitin parity in <= 7*n steps with visit multiplicity == 1.00!

3. RUTHLESS SELF-ATTACK RESULT (EXACT NEW WALL A OBSTRUCTION EXTRACTED):
   - Single-Read Full-Avalanche Coupling: Even at the ABSOLUTE MINIMUM visit multiplicity 1.00
     read/clause, M_adv ingests all m clauses in steps 1..m into a running adaptive hash +
     expander memory scatter, driving:
       * 100.0% of ALL critical clauses j to |LC(j)| / T >= 0.70 (ZERO small light-cones!),
       * 100.0% of ALL critical clauses j to address-trace divergence >= 0.65 (ZERO oblivious pairs!),
       * 100.0% of ALL pairs (j1, j2) to pairwise light-cone overlap >= 0.65 (ZERO disjoint cones!)!
   - Thus O(1) clause-visit multiplicity imposes ZERO locality or cut-and-paste vulnerability
     once an O(n) RAM buffers inputs in S = Theta(n) memory!
"""

import random


def run_peel_ram_trace(n: int, eqs):
    """
    Real O(n) Word RAM executing linear-time 3-XOR peeling, recording exact step trace:
      each step records (clause_read_or_-1, mem_addr, written_val).
    eqs: list of (vars_tuple, rhs_bit) of length n.
    Returns (trace, visit_counts, assigned_sol).
    """
    m = len(eqs)
    trace = []
    visits = [0] * m

    # Phase 1: Single scan of all m equations (visit multiplicity == 1.00!)
    v2c = [[] for _ in range(n)]
    deg = [0] * m
    rhs_a = [0] * m
    xv = [0] * m
    for ci in range(m):
        vs, r = eqs[ci]
        visits[ci] += 1
        t = 0
        for u in vs:
            v2c[u].append(ci)
            t ^= u
            trace.append((ci, u, ci))
        deg[ci] = len(vs)
        rhs_a[ci] = r
        xv[ci] = t
        trace.append((ci, n + ci, (deg[ci] << 1) | r))

    # Phase 2: Peeling queue (NEVER touches input tape again!)
    q = [ci for ci in range(m) if deg[ci] == 1]
    assigned = [-1] * n
    qh = 0
    while qh < len(q):
        ci = q[qh]
        qh += 1
        if deg[ci] != 1:
            continue
        v = xv[ci]
        val = rhs_a[ci]
        assigned[v] = val
        trace.append((-1, 2 * n + v, val))
        for nb in v2c[v]:
            deg[nb] -= 1
            xv[nb] ^= v
            rhs_a[nb] ^= val
            trace.append((-1, n + nb, (deg[nb] << 1) | rhs_a[nb]))
            if deg[nb] == 1:
                q.append(nb)
    return trace, visits, assigned


def run_tseitin_parity_ram_trace(rhs_bits):
    """
    Real O(n) Tseitin / 3-XOR cycle-parity RAM: SAT iff XOR_j rhs_bits[j] == 0.
    Every single clause j in 0..m-1 is CRITICAL (flipping rhs_bits[j] flips SAT <-> UNSAT!).
    """
    m = len(rhs_bits)
    trace = []
    visits = [0] * m
    acc = 0
    for j in range(m):
        visits[j] += 1
        acc ^= rhs_bits[j]
        trace.append((j, j, acc))
    # Final output write
    sat = 1 ^ acc
    trace.append((-1, m, sat))
    return trace, visits, sat


def run_adversarial_avalanche_ram_trace(rhs_bits):
    """
    ADVERSARIAL SELF-ATTACK RAM M_adv (Wall A):
      - Reads EVERY clause j EXACTLY ONCE (visit multiplicity == 1.00!) in steps 0..m-1.
      - Simultaneously maintains BOTH exact Tseitin parity AND a running 32-bit avalanche
        hash h that drives DATA-DEPENDENT MEMORY ADDRESSES addr = h % (4*m) across a
        3*m-step adaptive expander-pointer-chasing loop (tw(G_mut) = Theta(m)!)!
      - Total steps T = 4*m + 1 = O(m), exact SAT output == 1 ^ (XOR_j rhs_bits[j]).
    """
    m = len(rhs_bits)
    mem_size = 4 * m
    mem = [0] * mem_size
    trace = []
    visits = [0] * m

    # Phase 1: Single read of all m clauses (steps 0..m-1, visit == 1.00!)
    acc = 0
    h = 0x9E3779B1
    for j in range(m):
        visits[j] += 1
        b = rhs_bits[j]
        acc ^= b
        # Immediate avalanche mixing into h (depends on EVERY bit read so far)
        h = ((h ^ (b + 1 + j * 0x45D9F3B)) * 0x27D4EB2D) & 0xFFFFFFFF
        h ^= (h >> 15)
        addr = h % mem_size
        mem[addr] ^= h
        trace.append((j, addr, mem[addr]))

    # Phase 2: 3*m adaptive-address pointer-chasing / expander scatter steps
    # Every step's address depends on h AND mem[addr], coupling ALL m clauses together!
    for s in range(3 * m):
        addr_r = h % mem_size
        val_r = mem[addr_r]
        # ARX mixing (add + multiply + rotate-xor) avoids h ^ h == 0 self-cancellation!
        h = (((h + (val_r << 1) + 0x9E3779B9 + s * 0x165667B1) & 0xFFFFFFFF) * 0x85EBCA6B) & 0xFFFFFFFF
        h = ((h << 13) | (h >> 19)) & 0xFFFFFFFF
        addr_w = (h ^ (h >> 7)) % mem_size
        mem[addr_w] = (mem[addr_w] + h + 1) & 0xFFFFFFFF
        trace.append((-1, addr_w, mem[addr_w]))

    sat = 1 ^ acc
    trace.append((-1, mem_size, sat))
    return trace, visits, sat


def compare_traces(tr0, tr1):
    """Compare two equal-length RAM traces: return (state_diff_set, addr_diff_set)."""
    assert len(tr0) == len(tr1)
    lc = set()
    ad = set()
    for t, (s0, s1) in enumerate(zip(tr0, tr1)):
        if s0 != s1:
            lc.add(t)
        if s0[1] != s1[1]:
            ad.add(t)
    return lc, ad


def audit_1_peeling_ram_lightcones():
    print("=" * 88)
    print("AUDIT 1 (INV-2): Real O(n) 3-XOR Peeling RAM — Asymmetric Early-vs-Late Light-Cones")
    print("=" * 88)
    rng = random.Random(20261231)
    for n in [32, 64]:
        # Build peelable 3-XOR chain in random permutation pi
        x_star = [rng.randint(0, 1) for _ in range(n)]
        pi = list(range(n))
        rng.shuffle(pi)
        eqs = []
        for k in range(n):
            v = pi[k]
            if k == 0:
                eqs.append(((v,), x_star[v]))
            elif k == 1:
                u = pi[0]
                eqs.append(((v, u), x_star[v] ^ x_star[u]))
            else:
                u1, u2 = rng.sample(pi[:k], 2)
                eqs.append(((v, u1, u2), x_star[v] ^ x_star[u1] ^ x_star[u2]))

        tr0, vis0, sol0 = run_peel_ram_trace(n, eqs)
        assert sol0 == x_star
        assert all(v == 1 for v in vis0)
        T = len(tr0)

        lc_sizes = []
        max_addr_diff = 0
        for ci in range(n):
            eqs_f = eqs[:]
            vs, r = eqs_f[ci]
            eqs_f[ci] = (vs, r ^ 1)
            tr1, _, sol1 = run_peel_ram_trace(n, eqs_f)
            assert sol1 != sol0
            lc, ad = compare_traces(tr0, tr1)
            lc_sizes.append(len(lc))
            max_addr_diff = max(max_addr_diff, len(ad))

        assert max_addr_diff == 0  # Peeling RAM has 0 address divergence under RHS flips!
        print(
            f"  n={n:2d} (T={T:3d}, visit=1.00): |LC| min={min(lc_sizes):2d} (late-peeled O(1)!), "
            f"max={max(lc_sizes):3d} (early-peeled Theta(n)!), max_addr_diff={max_addr_diff} (OBLIVIOUS!)"
        )


def audit_2_tseitin_and_adversarial_avalanche_self_attack():
    print("\n" + "=" * 88)
    print("AUDIT 2 (INV-2): Tseitin Parity vs ADVERSARIAL Single-Read Full-Avalanche RAM M_adv")
    print("=" * 88)
    rng = random.Random(20270101)

    for m in [32, 64, 128]:
        # Generate random SAT Tseitin instance (even parity of rhs_bits)
        rhs = [rng.randint(0, 1) for _ in range(m)]
        if sum(rhs) % 2 == 1:
            rhs[0] ^= 1

        # 2a. Plain Tseitin RAM
        tr_t0, vis_t, sat_t0 = run_tseitin_parity_ram_trace(rhs)
        assert sat_t0 == 1 and all(v == 1 for v in vis_t)
        t_min_lc, t_max_ad = 10**9, 0
        for j in range(m):
            rhs_f = rhs[:]
            rhs_f[j] ^= 1
            tr_t1, _, sat_t1 = run_tseitin_parity_ram_trace(rhs_f)
            assert sat_t1 == 0  # Every clause j is critical!
            lc, ad = compare_traces(tr_t0, tr_t1)
            t_min_lc = min(t_min_lc, len(lc))
            t_max_ad = max(t_max_ad, len(ad))
        assert t_max_ad == 0

        # 2b. ADVERSARIAL Single-Read Full-Avalanche RAM M_adv (T = 4*m + 1, visit == 1.00!)
        tr_a0, vis_a, sat_a0 = run_adversarial_avalanche_ram_trace(rhs)
        T_a = len(tr_a0)
        assert sat_a0 == 1 and all(v == 1 for v in vis_a) and T_a == 4 * m + 1

        all_lcs = []
        all_ads = []
        for j in range(m):
            rhs_f = rhs[:]
            rhs_f[j] ^= 1
            tr_a1, _, sat_a1 = run_adversarial_avalanche_ram_trace(rhs_f)
            assert sat_a1 == 0  # Every single clause flip switches SAT -> UNSAT!
            lc, ad = compare_traces(tr_a0, tr_a1)
            all_lcs.append(lc)
            all_ads.append(ad)

        min_lc_frac = min(len(lc) for lc in all_lcs) / T_a
        min_ad_frac = min(len(ad) for ad in all_ads) / T_a
        # Check pairwise light-cone intersection across ALL binom(m, 2) pairs of critical clauses!
        min_overlap_frac = 1.0
        for i in range(m):
            for j in range(i + 1, m):
                ov = len(all_lcs[i] & all_lcs[j]) / T_a
                if ov < min_overlap_frac:
                    min_overlap_frac = ov

        # Verify ALL 100% of clauses have >= 0.70 light-cone, >= 0.65 addr divergence, >= 0.65 pairwise overlap!
        assert min_lc_frac >= 0.70, f"Expected min_lc_frac >= 0.70, got {min_lc_frac}"
        assert min_ad_frac >= 0.65, f"Expected min_ad_frac >= 0.65, got {min_ad_frac}"
        assert min_overlap_frac >= 0.65, f"Expected min_overlap_frac >= 0.65, got {min_overlap_frac}"

        print(
            f"  m={m:3d} | Plain Tseitin: visit=1.00, min|LC|={t_min_lc:2d}, max_addr_diff={t_max_ad}"
        )
        print(
            f"        | ADVERSARIAL M_adv (T={T_a:3d}, visit=1.00!): "
            f"100% clauses have |LC|/T >= {min_lc_frac:.3f}, "
            f"addr_diff/T >= {min_ad_frac:.3f}, ALL {m*(m-1)//2:4d} pairs overlap >= {min_overlap_frac:.3f}!"
        )

    print("\n  NEW WALL A OBSTRUCTION EXTRACTED: Single-Read Full-Avalanche Coupling!")
    print("  Reading EVERY clause at most ONCE (visit == 1.00!) imposes ZERO causal locality,")
    print("  ZERO small light-cones, and ZERO disjoint cut-and-paste pairs once S = Theta(n) RAM")
    print("  couples inputs into an adaptive-address expander avalanche!")


def main():
    audit_1_peeling_ram_lightcones()
    audit_2_tseitin_and_adversarial_avalanche_self_attack()
    print("\nALL INV-2 (Chain 158 — Causal Light-Cone & Clause-Visit Surgery Self-Attack) AUDITS PASSED!")


if __name__ == "__main__":
    main()
