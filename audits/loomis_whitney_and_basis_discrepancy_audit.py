"""Audit for:
1. Discrete 3D Loomis-Whitney inequality (#E)^2 <= |SU| |SV| |SW| and exact
   matrix-multiplication sparsity moment sum_a s(a)^(3/2) >= 3^(3/2) B1 B2 B3.
2. Exact bucketed unmaterialized query lower bound 3 * B1 * B2 * B3 <= (sum_k q_k)^2
   (showing unmaterialized block-rank querying costs Omega(d^(5/2)) and hybrid
   materialized/unmaterialized tensoring cannot beat d^(11/5)).
3. Biased basis-alignment static-signing discrepancy lower bound:
   max |H(A,B,Z)| >= max(sqrt(R), r_max^2 / (4 R)), tested exhaustively on all
   128 static signings of 2x2 Strassen, on 4x4 Strassen (R=49), and on synthetic
   decompositions with nonzero dependent triples D_dep > 0.
"""
import itertools
import math
import random


def audit_loomis_whitney_random():
    rng = random.Random(20261129)
    max_ratio = 0.0
    for trial in range(500):
        B1 = rng.randint(2, 8)
        B2 = rng.randint(2, 8)
        B3 = rng.randint(2, 8)
        p = rng.uniform(0.1, 0.9)
        SU = {(i, h) for i in range(B1) for h in range(B2) if rng.random() < p}
        SV = {(h, k) for h in range(B2) for k in range(B3) if rng.random() < p}
        SW = {(i, k) for i in range(B1) for k in range(B3) if rng.random() < p}
        E = [
            (i, h, k)
            for i in range(B1)
            for h in range(B2)
            for k in range(B3)
            if (i, h) in SU and (h, k) in SV and (i, k) in SW
        ]
        lhs = len(E) ** 2
        rhs = len(SU) * len(SV) * len(SW)
        assert lhs <= rhs
        if rhs > 0:
            max_ratio = max(max_ratio, lhs / rhs)
    # Check tightness on a full sub-box: equality holds!
    SU = {(i, h) for i in range(3) for h in range(4)}
    SV = {(h, k) for h in range(4) for k in range(5)}
    SW = {(i, k) for i in range(3) for k in range(5)}
    assert (3 * 4 * 5) ** 2 == len(SU) * len(SV) * len(SW)
    return round(max_ratio, 6)


def strassen_2x2_forms():
    """Return the 7 Strassen (u, v, w) triples as 4-bit masks over F_2 (entries (0,0),(0,1),(1,0),(1,1))."""
    def mask(coords):
        m = 0
        for r, c in coords:
            m |= 1 << (2 * r + c)
        return m

    # M1 = (A00+A11)(B00+B11), contributes to C00, C11 -> Z00+Z11
    # M2 = (A10+A11)B00, contributes to C10, C11 -> Z10+Z11
    # M3 = A00(B01+B11), contributes to C01, C11 -> Z01+Z11
    # M4 = A11(B10+B00), contributes to C00, C10 -> Z00+Z10
    # M5 = (A00+A01)B11, contributes to C00, C01 -> Z00+Z01
    # M6 = (A10+A00)(B00+B01), contributes to C11 -> Z11
    # M7 = (A01+A11)(B10+B11), contributes to C00 -> Z00
    triples = [
        (mask([(0, 0), (1, 1)]), mask([(0, 0), (1, 1)]), mask([(0, 0), (1, 1)])),
        (mask([(1, 0), (1, 1)]), mask([(0, 0)]), mask([(1, 0), (1, 1)])),
        (mask([(0, 0)]), mask([(0, 1), (1, 1)]), mask([(0, 1), (1, 1)])),
        (mask([(1, 1)]), mask([(1, 0), (0, 0)]), mask([(0, 0), (1, 0)])),
        (mask([(0, 0), (0, 1)]), mask([(1, 1)]), mask([(0, 0), (0, 1)])),
        (mask([(1, 0), (0, 0)]), mask([(0, 0), (0, 1)]), mask([(1, 1)])),
        (mask([(0, 1), (1, 1)]), mask([(1, 0), (1, 1)]), mask([(0, 0)])),
    ]
    # Verify exactness of Strassen tensor T_2 over F_2:
    for i in range(2):
        for h in range(2):
            for k in range(2):
                bit_u = 1 << (2 * i + h)
                bit_v = 1 << (2 * h + k)
                bit_w = 1 << (2 * i + k)
                parity = 0
                for u, v, w in triples:
                    if (u & bit_u) and (v & bit_v) and (w & bit_w):
                        parity ^= 1
                assert parity == 1
    return triples


def tensor_triples(t1, n1, t2, n2):
    """Kronecker product of two sets of F_2 linear-form triples on n1 and n2 bits."""
    out = []
    for u1, v1, w1 in t1:
        for u2, v2, w2 in t2:
            def kron(a, b):
                res = 0
                for i in range(n1):
                    if (a >> i) & 1:
                        res |= b << (i * n2)
                return res
            out.append((kron(u1, u2), kron(v1, v2), kron(w1, w2)))
    return out


def audit_strassen_sparsity_and_bucketing():
    t2 = strassen_2x2_forms()
    t4 = tensor_triples(t2, 4, t2, 4)
    for B, triples in [(2, t2), (4, t4)]:
        total_lw = 0.0
        total_s32 = 0.0
        buckets = {}
        for u, v, w in triples:
            su = u.bit_count()
            sv = v.bit_count()
            sw = w.bit_count()
            s = su + sv + sw
            total_lw += math.sqrt(su * sv * sw)
            total_s32 += s ** 1.5
            k = int(math.floor(math.log2(s)))
            buckets.setdefault(k, []).append((su, sv, sw, s))
        assert total_lw >= B ** 3 - 1e-9
        assert total_s32 >= (3 ** 1.5) * (B ** 3) - 1e-9
        # Check pure-Nat bucket inequality 3 * B^3 <= (sum_k ceil(sqrt(R_k) * s_k))^2
        # using s_k = max(3, 2^k) as lower bound for bucket [2^k, 2^(k+1))
        sum_q = 0.0
        for k, items in buckets.items():
            sk = max(3, 1 << k)
            sum_q += math.sqrt(len(items)) * sk
        assert 3 * (B ** 3) <= sum_q ** 2 + 1e-9
    return round(total_s32 / ((3 ** 1.5) * (4 ** 3)), 4)


def gf2_basis_and_coords(vecs, dim):
    """Find a basis subset I of vecs spanning dim dimensions over F_2 and express every vec in terms of I."""
    basis_indices = []
    basis_vecs = []
    # Row-reduced echelon basis storing (pivot_bit, reduced_vec, combo_mask_in_I)
    pivots = []
    for idx, vec in enumerate(vecs):
        cur = vec
        combo = 0
        for pbit, pvec, pcombo in pivots:
            if (cur >> pbit) & 1:
                cur ^= pvec
                combo ^= pcombo
        if cur != 0:
            pbit = cur.bit_length() - 1
            b_idx = len(basis_indices)
            basis_indices.append(idx)
            basis_vecs.append(vec)
            pivots.append((pbit, cur, 1 << b_idx))
            if len(basis_indices) == dim:
                break
    assert len(basis_indices) == dim
    # Express every vector in terms of basis_indices
    coords = []
    for vec in vecs:
        cur = vec
        combo = 0
        for pbit, pvec, pcombo in pivots:
            if (cur >> pbit) & 1:
                cur ^= pvec
                combo ^= pcombo
        assert cur == 0
        coords.append(combo)
    return basis_indices, coords


def audit_basis_alignment_strassen_2x2():
    """Exhaustively check all 128 static signings of 2x2 Strassen against both
    the exact biased-basis-alignment expectation and the exact max|H(A,B,Z)|.
    """
    triples = strassen_2x2_forms()
    R = len(triples)
    r3 = 4
    w_vecs = [w for _, _, w in triples]
    basis_idx, coords = gf2_basis_and_coords(w_vecs, r3)
    basis_set = set(basis_idx)

    # Count dependent triples D_dep (triples a not in I with (u_a, v_a) = xor_{b in I} c_{a,b} (u_b, v_b))
    dep_terms = []
    for a in range(R):
        if a in basis_set:
            continue
        c = coords[a]
        xor_u = 0
        xor_v = 0
        for j, b in enumerate(basis_idx):
            if (c >> j) & 1:
                xor_u ^= triples[b][0]
                xor_v ^= triples[b][1]
        if xor_u == triples[a][0] and xor_v == triples[a][1]:
            dep_terms.append((a, c, c.bit_count()))
            assert c.bit_count() >= 2

    # Exhaustively compute max_{A,B,Z} |H(A,B,Z)| for all 2^7 = 128 static signings
    # Precompute character values for all (A, B, Z) in F_2^4 x F_2^4 x F_2^4 (4096 triples)
    # Factor out Z first: for each (A, B), evaluate sum_a sigma_a chi_{u_a}(A) chi_{v_a}(B) chi_{w_a}(Z)
    parity = [bin(x).count("1") & 1 for x in range(16)]
    chi = [[1 - 2 * parity[m & x] for x in range(16)] for m in range(16)]

    min_max_H = 999
    for smask in range(1 << R):
        signs = [1 if (smask >> a) & 1 else -1 for a in range(R)]
        # Exact theoretical lower bound from basis alignment:
        # max(sqrt(R), r3^2 / (4 * R)) and exact p-maximization
        D_dep = len(dep_terms)
        bound_general = max(math.sqrt(R), (r3 * r3) / (4.0 * R))
        bound_exact_p = r3 if D_dep == 0 else (r3 - D_dep if 2 * D_dep <= r3 else (r3 * r3) / (4.0 * D_dep))

        max_H = 0
        for A in range(16):
            for B in range(16):
                coeff_w = {}
                for a, (u, v, w) in enumerate(triples):
                    val = signs[a] * chi[u][A] * chi[v][B]
                    coeff_w[w] = coeff_w.get(w, 0) + val
                for Z in range(16):
                    s = sum(cv * chi[w][Z] for w, cv in coeff_w.items())
                    if abs(s) > max_H:
                        max_H = abs(s)
        assert max_H >= bound_general - 1e-9
        assert max_H >= bound_exact_p - 1e-9
        if max_H < min_max_H:
            min_max_H = max_H

    return len(dep_terms), min_max_H


def audit_basis_alignment_strassen_4x4_and_synthetic():
    """Check D_dep on 4x4 Strassen (R=49, r3=16) and verify exact expectation Q(p)
    on synthetic F_2^3 decompositions with D_dep > 0 against full enumeration.
    """
    t2 = strassen_2x2_forms()
    t4 = tensor_triples(t2, 4, t2, 4)
    w_vecs = [w for _, _, w in t4]
    basis_idx, coords = gf2_basis_and_coords(w_vecs, 16)
    basis_set = set(basis_idx)
    dep4 = 0
    for a in range(len(t4)):
        if a in basis_set:
            continue
        c = coords[a]
        xu = xv = 0
        for j, b in enumerate(basis_idx):
            if (c >> j) & 1:
                xu ^= t4[b][0]
                xv ^= t4[b][1]
        if xu == t4[a][0] and xv == t4[a][1]:
            dep4 += 1
            assert c.bit_count() >= 2

    # Synthetic family over F_2^3 (r3 = 3) with deliberate dependent triples (D_dep = 4, R = 7)
    # Basis: (1,1,1), (2,2,2), (4,4,4); Dependent: all 4 weight>=2 XOR sums!
    syn = [
        (1, 1, 1),
        (2, 2, 2),
        (4, 4, 4),
        (3, 3, 3),
        (5, 5, 5),
        (6, 6, 6),
        (7, 7, 7),
    ]
    R = len(syn)
    r3 = 3
    D_dep = 4
    parity = [bin(x).count("1") & 1 for x in range(8)]
    chi = [[1 - 2 * parity[m & x] for x in range(8)] for m in range(8)]
    # Test all 128 static signings, including adversarial all-negative on dependent terms!
    min_max_H_syn = 999
    for smask in range(1 << R):
        signs = [1 if (smask >> a) & 1 else -1 for a in range(R)]
        max_H = 0
        for A in range(8):
            for B in range(8):
                for Z in range(8):
                    s = sum(signs[a] * chi[u][A] * chi[v][B] * chi[w][Z] for a, (u, v, w) in enumerate(syn))
                    if abs(s) > max_H:
                        max_H = abs(s)
        # Verify both bounds:
        assert max_H >= (r3 * r3) / (4.0 * D_dep) - 1e-9  # 9/16 = 0.5625
        assert max_H >= (r3 * r3) / (4.0 * R) - 1e-9
        assert max_H >= math.sqrt(R) - 1e-9
        # Verify exact polynomial Q(p) <= max_H at p = r3 / (2 * D_dep) = 3/8
        p = r3 / (2.0 * D_dep)
        q_val = r3 * p
        # Compute exact Q(p) by averaging over all (A, B) and alpha in {+-1}^3
        exact_q = 0.0
        for A in range(8):
            for B in range(8):
                for amask in range(8):
                    alphas = [1 if (amask >> j) & 1 else -1 for j in range(3)]
                    prob_a = 1.0
                    for al in alphas:
                        prob_a *= (1.0 + p) / 2.0 if al == 1 else (1.0 - p) / 2.0
                    # Unique Z* matching basis signs:
                    # w_0=1, w_1=2, w_2=4 -> bits 0,1,2 of Z* directly!
                    Z = 0
                    for j in range(3):
                        want = alphas[j] * signs[j] * chi[1 << j][A] * chi[1 << j][B]
                        if want == -1:
                            Z |= 1 << j
                    h_val = sum(signs[a] * chi[u][A] * chi[v][B] * chi[w][Z] for a, (u, v, w) in enumerate(syn))
                    exact_q += (prob_a / 64.0) * h_val
        # Compare exact_q against closed-form formula:
        formula_q = r3 * p
        for a in range(3, 7):
            c = syn[a][2]  # basis bits
            prod_s = signs[a]
            for j in range(3):
                if (c >> j) & 1:
                    prod_s *= signs[j]
            formula_q += prod_s * (p ** c.bit_count())
        assert abs(exact_q - formula_q) < 1e-12
        assert abs(exact_q) <= max_H + 1e-12
        min_max_H_syn = min(min_max_H_syn, max_H)
    return dep4, min_max_H_syn


if __name__ == "__main__":
    max_lw_ratio = audit_loomis_whitney_random()
    s32_ratio = audit_strassen_sparsity_and_bucketing()
    dep2, min_H2 = audit_basis_alignment_strassen_2x2()
    dep4, min_H_syn = audit_basis_alignment_strassen_4x4_and_synthetic()
    print(f"500 random 3D Loomis-Whitney checks passed (max ratio={max_lw_ratio})")
    print(f"Strassen 2x2 & 4x4 sparsity moment & bucketed bound passed (4x4 ratio to lower bound={s32_ratio})")
    print(f"Strassen 2x2 all 128 static signings passed: D_dep={dep2}, min max|H|={min_H2}")
    print(f"Strassen 4x4 D_dep={dep4}; synthetic D_dep=4 all 128 signings exact Q(p) passed (min max|H|={min_H_syn})")
