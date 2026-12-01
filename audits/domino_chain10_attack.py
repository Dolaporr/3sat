#!/usr/bin/env python3
"""
Domino Attack Cycle #3 — Chains 10 & 11:
1. Test Nonlinear-Embedded Mod-3 Bilinear Form M_NL(x, y) = [<u(x), v(y)> == 0 (mod 3)]
   with r = 2d quadratic F_3-features on BOTH sides (so rank_{F_3} <= 2d^2 + d + 1,
   while ambient Kronecker K_{3,w}^{tensor 2d} has dimension 9^d = N^{3.17} >> N!).
2. Compare M_I, M_A (Chain 7), M_NL (Chain 10), Tr(Cauchy) over F_{2^d}, and Random N x N on:
   - Exact rank_{F_2} and rank_{F_3}
   - Exact rank_{F_4} of phase matrix Phi(x, y) = omega^{<u(x), v(y)>}
   - 2D F_2-Mobius (ANF) AND F_4-Mobius spectrum density (especially high-degree mass!)
   - Random submatrix F_2-rank (N/2 x N/2 and N/4 x N/4)
   - Low-degree F_2/F_4 polynomial approximation test (Alman-Williams vulnerability check)
3. Verify Chain 11: T_d(x, y, z) = [sum x_i y_i z_i == 0 (mod 3)] collapses to exact F_4 tensor rank 2^d
   (and F_2 tensor rank <= 2 * 2^d + 1), and check 1-sided vs 2-sided nonlinear Kronecker escape!
"""

import random
import math

# --- Fast F_2 linear algebra (bitsets) ---
def gf2_rank(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)

# --- Fast F_3 linear algebra ---
def gf3_rank(mat):
    m = [row[:] for row in mat]
    rows = len(m)
    cols = len(m[0])
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if m[i][c] % 3 != 0:
                piv = i
                break
        if piv == -1:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = 1 if m[r][c] % 3 == 1 else 2
        row_r = [(v * inv) % 3 for v in m[r]]
        m[r] = row_r
        for i in range(r + 1, rows):
            f = m[i][c] % 3
            if f != 0:
                ri = m[i]
                for j in range(c, cols):
                    ri[j] = (ri[j] - f * row_r[j]) % 3
        r += 1
        if r == rows:
            break
    return r

# --- F_4 arithmetic: elements in {0, 1, 2 (w), 3 (w+1 = w^2)}, w^2 + w + 1 = 0 ---
F4_MUL = [
    [0, 0, 0, 0],
    [0, 1, 2, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
]
F4_INV = [0, 1, 3, 2]
# omega^0 = 1, omega^1 = 2 (w), omega^2 = 3 (w^2)
OMEGA_POW = [1, 2, 3]
# Trace_{F_4/F_2}(a): Tr(0)=0, Tr(1)=0, Tr(w)=1, Tr(w^2)=1
F4_TR = [0, 0, 1, 1]

def gf4_rank(mat):
    m = [row[:] for row in mat]
    rows = len(m)
    cols = len(m[0])
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if m[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = F4_INV[m[r][c]]
        row_r = [F4_MUL[v][inv] for v in m[r]]
        m[r] = row_r
        for i in range(r + 1, rows):
            f = m[i][c]
            if f != 0:
                ri = m[i]
                for j in range(c, cols):
                    ri[j] ^= F4_MUL[f][row_r[j]]
        r += 1
        if r == rows:
            break
    return r

# --- 2D Mobius transform over F_2 (and F_4, since char(F_4) = 2!) ---
def mobius_2d_char2(mat, d):
    N = 1 << d
    a = [row[:] for row in mat]
    # Along rows (x)
    for bit in range(d):
        step = 1 << bit
        for x in range(N):
            if x & step:
                rx = a[x]
                rp = a[x ^ step]
                for y in range(N):
                    rx[y] ^= rp[y]
    # Along cols (y)
    for bit in range(d):
        step = 1 << bit
        for x in range(N):
            rx = a[x]
            for y in range(N):
                if y & step:
                    rx[y] ^= rx[y ^ step]
    return a

def bits_of(x, d):
    return [(x >> i) & 1 for i in range(d)]

def popcount(x):
    return bin(x).count("1")

# --- Feature maps & matrix builders ---
def build_M_I(d):
    N = 1 << d
    M = [[0] * N for _ in range(N)]
    Phi = [[0] * N for _ in range(N)]
    for x in range(N):
        for y in range(N):
            ip = popcount(x & y) % 3
            M[x][y] = 1 if ip == 0 else 0
            Phi[x][y] = OMEGA_POW[ip]
    return M, Phi

def build_M_A(d, seed=42):
    rng = random.Random(seed)
    # Random invertible A in GL_d(F_3)
    while True:
        A = [[rng.randrange(3) for _ in range(d)] for _ in range(d)]
        if gf3_rank(A) == d:
            break
    N = 1 << d
    xs = [bits_of(x, d) for x in range(N)]
    Ay = [[sum(A[i][j] * xs[y][j] for j in range(d)) % 3 for i in range(d)] for y in range(N)]
    M = [[0] * N for _ in range(N)]
    Phi = [[0] * N for _ in range(N)]
    for x in range(N):
        bx = xs[x]
        for y in range(N):
            ay = Ay[y]
            ip = sum(bx[i] * ay[i] for i in range(d)) % 3
            M[x][y] = 1 if ip == 0 else 0
            Phi[x][y] = OMEGA_POW[ip]
    return M, Phi

def build_M_NL(d, r_mult=2, seed=1337, deg=2):
    """
    Nonlinear-embedded mod-3 bilinear form:
    u(x), v(y) in F_3^r (r = r_mult * d), where each coordinate is a random degree-`deg`
    polynomial in x (or y) over F_3.
    Guaranteed rank_{F_3}(M_NL) <= 1 + r*(r+1)//2!
    """
    rng = random.Random(seed)
    r = r_mult * d
    N = 1 << d
    xs = [bits_of(x, d) for x in range(N)]

    def make_map():
        # Each coordinate k in [r]: linear + quadratic (+ cubic if deg==3) terms
        # Use sparse or dense degree-2 polynomials over F_3
        lin = [[rng.randrange(3) for _ in range(d)] for _ in range(r)]
        quad = [[[rng.randrange(3) for _ in range(d)] for _ in range(d)] for _ in range(r)]
        cub = None
        if deg >= 3:
            cub = [
                [(rng.randrange(d), rng.randrange(d), rng.randrange(d), rng.choice([1, 2]))
                 for _ in range(d)]
                for _ in range(r)
            ]
        feats = []
        for x in range(N):
            bx = xs[x]
            vec = []
            for k in range(r):
                val = 0
                lk = lin[k]
                qk = quad[k]
                for i in range(d):
                    if bx[i]:
                        val += lk[i]
                        qki = qk[i]
                        for j in range(i + 1, d):
                            if bx[j]:
                                val += qki[j]
                if cub is not None:
                    for i1, i2, i3, c in cub[k]:
                        if bx[i1] and bx[i2] and bx[i3]:
                            val += c
                vec.append(val % 3)
            feats.append(vec)
        return feats

    U = make_map()
    V = make_map()
    M = [[0] * N for _ in range(N)]
    Phi = [[0] * N for _ in range(N)]
    for x in range(N):
        ux = U[x]
        for y in range(N):
            vy = V[y]
            ip = sum(ux[k] * vy[k] for k in range(r)) % 3
            M[x][y] = 1 if ip == 0 else 0
            Phi[x][y] = OMEGA_POW[ip]
    return M, Phi, r

# --- GF(2^d) arithmetic for explicit Tr(Cauchy) matrix ---
IRRED_POLY = {
    4: 0b10011,      # x^4 + x + 1
    5: 0b100101,     # x^5 + x^2 + 1
    6: 0b1000011,    # x^6 + x + 1
    7: 0b10001001,   # x^7 + x^3 + 1
}

def gf2d_mul(a, b, d):
    poly = IRRED_POLY[d]
    res = 0
    for _ in range(d):
        if b & 1:
            res ^= a
        a <<= 1
        if a & (1 << d):
            a ^= poly
        b >>= 1
    return res

def gf2d_pow(a, e, d):
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = gf2d_mul(res, base, d)
        base = gf2d_mul(base, base, d)
        e >>= 1
    return res

def gf2d_trace(a, d):
    t = 0
    cur = a
    for _ in range(d):
        t ^= cur
        cur = gf2d_mul(cur, cur, d)
    return t & 1

def build_Tr_Cauchy(d):
    """Explicit F_2 matrix C(x, y) = Tr_{F_{2^d}/F_2}(1 / (x ^ y ^ c)) for x, y in F_{2^d}
    Wait: x ^ y = 0 on diagonal, so use (x ^ y)^{-1} with 0^{-1} := 0 (classical Kloosterman/inv-Cauchy)."""
    N = 1 << d
    inv_tab = [0] * N
    for a in range(1, N):
        inv_tab[a] = gf2d_pow(a, N - 2, d)
    tr_tab = [gf2d_trace(a, d) for a in range(N)]
    M = [[tr_tab[inv_tab[x ^ y]] for y in range(N)] for x in range(N)]
    return M

def build_Random(d, seed=999):
    rng = random.Random(seed)
    N = 1 << d
    return [[rng.randrange(2) for _ in range(N)] for _ in range(N)]

def mat_to_bitrows(M):
    rows = []
    for row in M:
        v = 0
        for j, b in enumerate(row):
            if b:
                v |= (1 << j)
        rows.append(v)
    return rows

def avg_submatrix_rank(M, k, trials=20, seed=7):
    rng = random.Random(seed)
    N = len(M)
    tot = 0
    for _ in range(trials):
        rs = rng.sample(range(N), k)
        cs = rng.sample(range(N), k)
        bitrows = []
        for i in rs:
            v = 0
            ri = M[i]
            for idx, j in enumerate(cs):
                if ri[j]:
                    v |= (1 << idx)
            bitrows.append(v)
        tot += gf2_rank(bitrows)
    return tot / trials

def low_degree_approx_error_f2(M, d, max_deg):
    """
    Project columns of M onto the space of degree-<=max_deg Boolean functions of x in {0,1}^d
    via exact 2D-Mobius truncation (and measure Hamming weight of residual M - L).
    Also check if ANY linear combination of low-degree functions approximates M well in Hamming distance
    via exact Walsh/Reed-Muller nearest-codeword check for small d, or Mobius truncation + degree spectrum.
    """
    N = 1 << d
    # Exact Mobius transform along x ONLY (each column y is a Boolean function f_y(x))
    # Wait: Mobius truncation is NOT optimal in Hamming distance (unlike Reed-Muller decoding),
    # so let's ALSO check:
    # (1) Degree-<=max_deg Mobius density in x (how many (S, y) have |S| > max_deg)
    # (2) Exact minimum-Hamming-distance over ALL degree-<=1 (affine!) functions of x (using Walsh-Hadamard!)
    # For degree-1 (affine) functions of x, Walsh-Hadamard finds the EXACT global minimum Hamming error!
    # For general degree <= max_deg, compute exact column-wise Mobius high-degree fraction
    # AND test subspace rank of M modulo low-degree x-polynomials!
    mob = mobius_2d_char2(M, d)
    nz_total = sum(1 for x in range(N) for y in range(N) if mob[x][y] != 0)
    nz_high = sum(
        1 for x in range(N) for y in range(N)
        if mob[x][y] != 0 and popcount(x) > max_deg and popcount(y) > max_deg
    )
    return nz_total / (N * N), nz_high / (N * N)

def affine_approx_sparsity(M, d):
    """Exact minimum Hamming distance of each column of M to ALL affine functions of x (via WHT)."""
    N = 1 << d
    min_errs = []
    for y in range(N):
        # f(x) = (-1)^{M[x][y]}
        a = [1 if M[x][y] == 0 else -1 for x in range(N)]
        h = 1
        while h < N:
            for i in range(0, N, h * 2):
                for j in range(i, i + h):
                    u, v = a[j], a[j + h]
                    a[j] = u + v
                    a[j + h] = u - v
            h <<= 1
        max_corr = max(abs(v) for v in a)
        min_err = (N - max_corr) // 2
        min_errs.append(min_err)
    return min(min_errs), sum(min_errs) / N

def test_chain10():
    print("=" * 84)
    print("DOMINO ATTACK CYCLE #3 — CHAIN 10: NONLINEAR-EMBEDDED MOD-3 M_NL (r = 2d)")
    print("=" * 84)

    for d in [4, 5, 6]:
        N = 1 << d
        M_I, Phi_I = build_M_I(d)
        M_A, Phi_A = build_M_A(d, seed=42 + d)
        M_NL, Phi_NL, r = build_M_NL(d, r_mult=2, seed=1337 + d, deg=2)
        M_C = build_Tr_Cauchy(d)
        M_R = build_Random(d, seed=999 + d)

        print(f"\n--- d = {d}, N = {N}, r = 2d = {r} (F_3 rank upper bound = {1 + r*(r+1)//2}) ---")
        entries = [
            ("M_I (diag)", M_I, Phi_I),
            ("M_A (GL_d)", M_A, Phi_A),
            ("M_NL (r=2d)", M_NL, Phi_NL),
            ("Tr(Cauchy)", M_C, None),
            ("Random", M_R, None),
        ]
        for name, M, Phi in entries:
            rk2 = gf2_rank(mat_to_bitrows(M))
            rk3 = gf3_rank(M)
            rk4 = gf4_rank(Phi) if Phi is not None else -1
            mob_tot, mob_hi = low_degree_approx_error_f2(M, d, d // 2)
            phi_mob_tot = -1.0
            if Phi is not None:
                pm = mobius_2d_char2(Phi, d)
                phi_mob_tot = sum(1 for x in range(N) for y in range(N) if pm[x][y] != 0) / (N * N)
            sub_rk = avg_submatrix_rank(M, N // 2, trials=15)
            min_aff, avg_aff = affine_approx_sparsity(M, d)
            print(
                f"  {name:12s}: rk_F2={rk2:3d}/{N:<3d}  rk_F3={rk3:3d}  rk_F4(Phi)={rk4:3d}  "
                f"Mob2={mob_tot*100:5.1f}% (hi={mob_hi*100:4.1f}%)  Mob4(Phi)={phi_mob_tot*100:5.1f}%  "
                f"sub({N//2})={sub_rk:5.2f}  affErr(min/avg)={min_aff:2d}/{avg_aff:4.1f}"
            )
            if name == "M_NL (r=2d)":
                assert rk3 <= 1 + r * (r + 1) // 2, f"rk_F3 exceeded bound: {rk3}"
                assert rk2 >= N - 2, f"Expected near-full F_2 rank for M_NL, got {rk2}"
                assert rk4 >= N - 2, f"Expected near-full F_4 rank for Phi_NL, got {rk4}"

    # Larger d = 7 check for M_NL vs M_A vs Random (skip slow gf3_rank on 128x128? No, 128x128 gf3 is ~0.1s!)
    d = 7
    N = 1 << d
    M_A, Phi_A = build_M_A(d, seed=42 + d)
    M_NL, Phi_NL, r = build_M_NL(d, r_mult=2, seed=1337 + d, deg=2)
    M_R = build_Random(d, seed=999 + d)
    print(f"\n--- d = {d}, N = {N}, r = 2d = {r} (F_3 rank bound = {1 + r*(r+1)//2}) ---")
    for name, M, Phi in [("M_A (GL_7)", M_A, Phi_A), ("M_NL (r=14)", M_NL, Phi_NL), ("Random", M_R, None)]:
        rk2 = gf2_rank(mat_to_bitrows(M))
        rk3 = gf3_rank(M)
        rk4 = gf4_rank(Phi) if Phi is not None else -1
        mob_tot, mob_hi = low_degree_approx_error_f2(M, d, d // 2)
        phi_mob_tot = -1.0
        if Phi is not None:
            pm = mobius_2d_char2(Phi, d)
            phi_mob_tot = sum(1 for x in range(N) for y in range(N) if pm[x][y] != 0) / (N * N)
        sub_rk = avg_submatrix_rank(M, 32, trials=15)
        min_aff, avg_aff = affine_approx_sparsity(M, d)
        print(
            f"  {name:12s}: rk_F2={rk2:3d}/{N:<3d}  rk_F3={rk3:3d}  rk_F4(Phi)={rk4:3d}  "
            f"Mob2={mob_tot*100:5.1f}% (hi={mob_hi*100:4.1f}%)  Mob4(Phi)={phi_mob_tot*100:5.1f}%  "
            f"sub(32)={sub_rk:5.2f}  affErr(min/avg)={min_aff:2d}/{avg_aff:4.1f}"
        )
        if name == "M_NL (r=14)":
            assert rk3 <= 1 + r * (r + 1) // 2
            assert rk2 >= N - 2

def test_chain11_3way_collapse():
    print("\n" + "=" * 84)
    print("DOMINO ATTACK CYCLE #3 — CHAIN 11: 3-WAY MOD-3 TENSOR COLLAPSE & TWIST CHECK")
    print("=" * 84)
    # Verify exact identity for T_d(x, y, z) = [sum x_i y_i z_i == 0 (mod 3)]:
    # B_3(a, b, c) = omega^{a*b*c} = 1 + (omega - 1)*a*b*c = 1*1*1 + (omega+1)*a*b*c in F_4!
    # Note: in F_4, omega - 1 = omega + 1 = 3 (omega^2).
    # So B_3^{tensor d}(x, y, z) = sum_{S subset [d]} (omega+1)^{|S|} * 1_{S subset x} * 1_{S subset y} * 1_{S subset z}
    # This is an EXPLICIT 2^d-term rank-1 tensor decomposition over F_4!
    for d in [3, 4]:
        N = 1 << d
        mismatches = 0
        for x in range(N):
            for y in range(N):
                for z in range(N):
                    ip = popcount(x & y & z) % 3
                    target = 1 if ip == 0 else 0
                    # Evaluate rank-2^d F_4 tensor decomposition
                    acc = 0
                    # S must be a subset of x & y & z
                    m = x & y & z
                    # sum_{S subset m} (w^2)^{|S|}
                    # Wait: sum over all S subset [d]:
                    for S in range(N):
                        if (S & x) == S and (S & y) == S and (S & z) == S:
                            # (w^2)^{|S|} in F_4: pow(3, k) -> 1, 3, 2 repeating
                            k = popcount(S) % 3
                            term = [1, 3, 2][k]
                            acc ^= term
                    pred = 1 ^ F4_TR[acc]
                    if pred != target:
                        mismatches += 1
        print(f"  d = {d} (N = {N}): T_d = 1 ^ Tr(sum_{{S in 2^d}} (w^2)^{{|S|}} * e_S^3) mismatches = {mismatches}/{N**3}")
        assert mismatches == 0
    print("  CONFIRMED: T_d has exact F_4 tensor rank <= 2^d = N (and F_2 tensor rank <= 2N + 1)!")

    # Also check: Wait — does M_NL(x, y) have a HIDDEN small-rank approximation via F_3-polynomial?
    # Crucial sanity check: over F_2, how does M_NL compare to Random on column-pair Hamming distances
    # and GF(2) rank of M_NL + S for random sparse perturbations?
    d = 6
    N = 1 << d
    M_NL, Phi_NL, _ = build_M_NL(d, r_mult=2, seed=1337 + d, deg=2)
    M_R = build_Random(d, seed=999 + d)
    # Check pairwise row Hamming distance distribution
    def row_dist_stats(M):
        br = mat_to_bitrows(M)
        dists = []
        for i in range(N):
            for j in range(i + 1, N):
                dists.append(popcount(br[i] ^ br[j]))
        return min(dists), sum(dists) / len(dists), max(dists)
    print(f"\n  d = 6 row pairwise Hamming distances:")
    print(f"    M_NL (r=12): min/avg/max = {row_dist_stats(M_NL)}")
    print(f"    Random:      min/avg/max = {row_dist_stats(M_R)}")

    # WAIT A SECOND! CHECK ALMAN-WILLIAMS "INTERIOR POLYNOMIAL" / "RANK OVER F_3 -> F_2?"
    # Wait: M_NL has rank_{F_3}(M_NL) <= 2d^2 + d + 1 = O(d^2)!
    # Does low rank over F_3 imply ANY low-rank+sparse approximation over F_2?!
    # TEST THIS DIRECTLY: What is the Hamming weight of M_NL (fraction of 1s)?
    ones_nl = sum(sum(row) for row in M_NL) / (N * N)
    print(f"    M_NL density of 1s = {ones_nl:.4f} (expected ~1/3 = 0.3333 since Pr[<u,v>=0 mod 3] ~ 1/3)")
    # Note: 1/3 density means even the all-0 matrix has ~N/3 errors per row (way above N^eps)!

if __name__ == "__main__":
    test_chain10()
    test_chain11_3way_collapse()
    print("\nALL CHAIN 10 & 11 CHECKS PASSED!")
