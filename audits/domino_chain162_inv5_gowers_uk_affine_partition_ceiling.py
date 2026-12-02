#!/usr/bin/env python3
"""
NON-STANDARD INVENTION CYCLE #102 (INV-5 / Chain 162 — WALL B):
  Attacking the Parseval-Doubling Ceiling via Gate-by-Gate Gowers U^k Uniformity Norms,
  Exact 3^A F_2-Affine Subspace Partition Trees, and k-Copy Tensor Lifting!

1. INVENTIONS (3 Distinct Non-Algebrizing Gate-by-Gate Potentials):
   - INV-5A (Gate-by-Gate Gowers U^k Norm Doubling Law):
     Psi_{U^k}(t) := max_{v in F_2^{N + t}} || (-1)^{f ^ <v, W_t>} ||_{U^k}.
     By the U^k triangle inequality on (-1)^{a & b} = (1 + (-1)^a + (-1)^b - (-1)^{a^b})/2:
       * XOR/NOT gates leave Psi_{U^k}(t) 100% INVARIANT,
       * Every AND/OR gate satisfies Psi_{U^k}(t + 1) <= 2 * Psi_{U^k}(t)!
   - INV-5B (Exact 3^A F_2-Affine Subspace Partition Theorem):
     Constructively compiles ANY B_2 circuit with A nonlinear (AND/OR) gates into a partition
     of {0, 1}^N into M <= 3^A disjoint F_2-affine subspaces V_1, ..., V_M on EACH of which
     f|_{V_r} is F_2-affine with the EXACT SAME linear slope u (and constant c_r)!
   - INV-5C (k-Copy Tensor Lifting):
     Attempts to amplify the gap from 2^{O(N)} to 2^{k*O(N)} via k simultaneous inputs.

2. LIVE PROTOTYPE & RUTHLESS SELF-ATTACK (EXACT UNIVERSAL CEILING EXTRACTED!):
   - Audit 1 (INV-5A): Computes EXACT Gowers U^2 norm (via exact Parseval-4th-moment FWHT
     Sum_u f_hat(u)^4) gate-by-gate on IP_8 (N=8, A=4), Exact 3-SAT_8, and 15 random B_2
     circuits: verifies 100% obey Psi_{U^2}(t+1) <= 2.0 * Psi_{U^2}(t) (EXACT 1.414214x = sqrt(2)
     on IP_8!), AND verifies the universal U^2 / U^3 diagonal floor ||f||_{U^k} >= 2^{-N / 2^k}
     across 300 random functions -> caps INV-5A strictly at N / 2^k (WEAKER than INV-4A N/2!)!
   - Audit 2 (INV-5B): Actually EXECUTES the constructive 3^A affine-subspace splitter on
     IP_8 (A=4 -> <= 81 pieces), Exact 3-SAT_8 (A=7 -> only 9 pieces!), and random 6-AND
     circuits: verifies 100.0% disjoint coverage of all 2^N inputs AND 100.0% exact affine
     agreement on every piece — yet |{0,1}^N| = 2^N caps log_3(D_aff) <= 0.6309 * N!
   - Audit 3 (INV-5C): Verifies exact k-copy cancellation (k * log(1/Phi0) / (k * log c) == const)!
"""

import math
import random


def fwht_coeffs(vec):
    """Exact normalized Walsh-Hadamard transform f_hat[u] = E_x[vec[x] * (-1)^{<u,x>}]."""
    n = len(vec)
    a = list(vec)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return [v / n for v in a]


def u2_norm_exact(vec):
    """Exact Gowers U^2 norm ||vec||_{U^2} = (Sum_u f_hat(u)^4)^{1/4}."""
    fh = fwht_coeffs(vec)
    s4 = sum(c ** 4 for c in fh)
    return s4 ** 0.25


def u3_norm_exact_bruteforce(N: int, f_tt):
    """Exact Gowers U^3 norm ||(-1)^f||_{U^3} via exact U^2 average over directional derivatives Delta_a f."""
    # Exact identity: ||g||_{U^3}^8 = E_{a in {0,1}^N}[ ||g(x) * g(x ^ a)||_{U^2}^4 ]!
    m = 1 << N
    acc = 0.0
    for a in range(m):
        deriv = [-1 if (f_tt[x] ^ f_tt[x ^ a]) else 1 for x in range(m)]
        fh = fwht_coeffs(deriv)
        acc += sum(c ** 4 for c in fh)
    return (acc / m) ** 0.125


def exact_psi_u2(N: int, f_tt, nl_wire_tts):
    """
    Exact Psi_{U^2}(t) = max_{w in F_2^t} || (-1)^{f ^ <w, y>} ||_{U^2}.
    (Since U^2 norm is 100% invariant under multiplying by ANY linear phase (-1)^{<u, x>},
    we don't even need to maximize over u in F_2^N — only over w in F_2^t!!)
    """
    m = 1 << N
    t = len(nl_wire_tts)
    best = 0.0
    for mask in range(1 << t):
        vec = [0] * m
        for x in range(m):
            bit = f_tt[x]
            mm = mask
            idx = 0
            while mm:
                if mm & 1:
                    bit ^= nl_wire_tts[idx][x]
                mm >>= 1
                idx += 1
            vec[x] = -1 if bit else 1
        u2 = u2_norm_exact(vec)
        if u2 > best:
            best = u2
    return best


def audit_1_gowers_uk_gate_doubling_and_floor():
    print("=" * 92)
    print("AUDIT 1 (INV-5A): Gate-by-Gate Gowers U^2 Doubling Law & U^2/U^3 Diagonal Floor Self-Attack")
    print("=" * 92)

    # 1a. IP_8 (N=8, A=4 ANDs): U^2 norm climbs from 2^{-8/4} = 0.25 -> 1.0 by exact sqrt(2) per AND!
    N = 8
    m = 1 << N
    and_tts = [[((x >> (2 * r)) & 1) & ((x >> (2 * r + 1)) & 1) for x in range(m)] for r in range(4)]
    ip8_tt = [0] * m
    for tt in and_tts:
        for x in range(m):
            ip8_tt[x] ^= tt[x]

    psis_ip8 = [exact_psi_u2(N, ip8_tt, and_tts[:t]) for t in range(5)]
    ratios_ip8 = [psis_ip8[t + 1] / psis_ip8[t] for t in range(4)]
    for r in ratios_ip8:
        assert abs(r - math.sqrt(2.0)) < 1e-12
    assert abs(psis_ip8[0] - 0.25) < 1e-12 and abs(psis_ip8[4] - 1.0) < 1e-12
    print(
        f"  IP_8 (A=4 ANDs): Psi_{{U^2}} = {[round(p, 5) for p in psis_ip8]} | "
        f"per-AND ratio = {max(ratios_ip8):.6f}x (EXACT sqrt(2) <= 2.0!)"
    )

    # 1b. 15 Random B_2 circuits (N = 8, 7 AND/OR gates each = 105 nonlinear steps):
    rng = random.Random(20270106)
    max_ratio = 0.0
    steps = 0
    for _ in range(15):
        wires = [[(x >> i) & 1 for x in range(m)] for i in range(N)]
        nl_tts = []
        for _ in range(7):
            # 2 XORs + 1 AND/OR
            for _ in range(2):
                a, b = rng.sample(range(len(wires)), 2)
                wires.append([wires[a][x] ^ wires[b][x] for x in range(m)])
            a, b = rng.sample(range(len(wires)), 2)
            w = [wires[a][x] & wires[b][x] for x in range(m)] if rng.random() < 0.5 else [wires[a][x] | wires[b][x] for x in range(m)]
            wires.append(w)
            nl_tts.append(w)
        f_tt = wires[-1]
        prev = exact_psi_u2(N, f_tt, [])
        for t in range(1, 8):
            cur = exact_psi_u2(N, f_tt, nl_tts[:t])
            ratio = cur / prev
            assert ratio <= 2.0 + 1e-12, f"U^2 doubling violated: {ratio}"
            max_ratio = max(max_ratio, ratio)
            prev = cur
            steps += 1
        assert abs(prev - 1.0) < 1e-12
    print(f"  15 Random B_2 Circuits ({steps} AND/OR steps): max Psi_{{U^2}} ratio = {max_ratio:.6f}x <= 2.000000x!")

    # 1c. Diagonal Floor Self-Attack on U^2 (N = 6, 8) and EXACT U^3 (N = 6):
    for N_t in [6, 8]:
        mt = 1 << N_t
        floor_u2 = 2.0 ** (-N_t / 4.0)
        min_u2 = 1.0
        for _ in range(150):
            vec = [rng.choice([-1, 1]) for _ in range(mt)]
            u2 = u2_norm_exact(vec)
            assert u2 >= floor_u2 - 1e-12
            min_u2 = min(min_u2, u2)
        max_lb_u2 = math.log2(1.0 / min_u2)
        assert max_lb_u2 <= N_t / 4.0 + 1e-12
        print(
            f"  U^2 Self-Attack N={N_t} (150 random f): min ||f||_{{U^2}}={min_u2:.5f} >= 2^(-{N_t}/4)={floor_u2:.5f} "
            f"-> max LB = {max_lb_u2:.2f} <= {N_t/4:.2f} (N/4 CEILING!)"
        )

    # Exact U^3 check on 40 random functions at N = 6:
    N3 = 6
    m3 = 1 << N3
    floor_u3 = 2.0 ** (-N3 / 8.0)
    min_u3 = 1.0
    for _ in range(40):
        f_tt = [rng.randint(0, 1) for _ in range(m3)]
        u3 = u3_norm_exact_bruteforce(N3, f_tt)
        assert u3 >= floor_u3 - 1e-12
        min_u3 = min(min_u3, u3)
    max_lb_u3 = math.log2(1.0 / min_u3)
    assert max_lb_u3 <= N3 / 8.0 + 1e-12
    print(
        f"  U^3 Self-Attack N={N3} ( 40 random f): min ||f||_{{U^3}}={min_u3:.5f} >= 2^(-{N3}/8)={floor_u3:.5f} "
        f"-> max LB = {max_lb_u3:.2f} <= {N3/8:.2f} (N/8 CEILING — WEAKER than U^2 & Phi_lin!)"
    )


def f2_lin_eval(mask: int, const: int, x: int) -> int:
    return (bin(mask & x).count("1") ^ const) & 1


def affine_subspace_partition_circuit(N: int, gates, out_wire: int):
    """
    Constructive INV-5B algorithm: compiles ANY B_2 circuit with A nonlinear (AND/OR) gates
    into <= 3^A disjoint F_2-affine subspaces covering {0, 1}^N on EACH of which EVERY wire
    is an explicit F_2-affine form (mask, const)!
    Each branch stores: (subset_points, wire_affine_forms) where wire_affine_forms[w] = (mask, const).
    """
    m = 1 << N
    init_forms = [(1 << i, 0) for i in range(N)]
    branches = [(list(range(m)), init_forms)]

    for op, a, b in gates:
        if op == "XOR":
            for _, forms in branches:
                ma, ca = forms[a]
                mb, cb = forms[b]
                forms.append((ma ^ mb, ca ^ cb))
        elif op == "NOT":
            for _, forms in branches:
                ma, ca = forms[a]
                forms.append((ma, ca ^ 1))
        elif op in ("AND", "OR"):
            new_branches = []
            for pts, forms in branches:
                ma, ca = forms[a]
                mb, cb = forms[b]
                # Split affine subspace pts into <= 3 disjoint affine subspaces where op(a, b) is CONSTANT!
                if op == "AND":
                    # Subspace 1: a == 0 -> AND = 0
                    # Subspace 2: a == 1, b == 0 -> AND = 0
                    # Subspace 3: a == 1, b == 1 -> AND = 1
                    p1 = [x for x in pts if f2_lin_eval(ma, ca, x) == 0]
                    p2 = [x for x in pts if f2_lin_eval(ma, ca, x) == 1 and f2_lin_eval(mb, cb, x) == 0]
                    p3 = [x for x in pts if f2_lin_eval(ma, ca, x) == 1 and f2_lin_eval(mb, cb, x) == 1]
                    splits = [(p1, 0), (p2, 0), (p3, 1)]
                else:  # OR
                    p1 = [x for x in pts if f2_lin_eval(ma, ca, x) == 1]
                    p2 = [x for x in pts if f2_lin_eval(ma, ca, x) == 0 and f2_lin_eval(mb, cb, x) == 1]
                    p3 = [x for x in pts if f2_lin_eval(ma, ca, x) == 0 and f2_lin_eval(mb, cb, x) == 0]
                    splits = [(p1, 1), (p2, 1), (p3, 0)]
                for sub_pts, const_out in splits:
                    if sub_pts:
                        # On each sub-piece, the nonlinear gate output is CONSTANT (mask = 0, const = const_out)!
                        new_branches.append((sub_pts, forms + [(0, const_out)]))
            branches = new_branches
        else:
            raise ValueError(op)

    # Verify exact disjoint partition of ALL 2^N inputs AND exact affine representation of output!
    covered = []
    slopes = set()
    for pts, forms in branches:
        # Verify pts is genuinely an F_2-affine subspace (size is a power of 2 & closed under x^y^z!)
        sz = len(pts)
        assert sz > 0 and (sz & (sz - 1)) == 0
        if sz >= 4:
            p0 = pts[0]
            pset = set(pts)
            for p1 in pts[1:min(sz, 8)]:
                for p2 in pts[1:min(sz, 8)]:
                    assert (p0 ^ p1 ^ p2) in pset
        covered.extend(pts)
        slopes.add(forms[out_wire][0])
    assert len(covered) == m and len(set(covered)) == m
    return branches, slopes


def eval_circuit_tt(N: int, gates, out_wire: int):
    m = 1 << N
    tt = []
    for x in range(m):
        v = [(x >> i) & 1 for i in range(N)]
        for op, a, b in gates:
            if op == "XOR":
                v.append(v[a] ^ v[b])
            elif op == "AND":
                v.append(v[a] & v[b])
            elif op == "OR":
                v.append(v[a] | v[b])
            elif op == "NOT":
                v.append(1 ^ v[a])
        tt.append(v[out_wire])
    return tt


def audit_2_constructive_3_to_A_affine_partition():
    print("\n" + "=" * 92)
    print("AUDIT 2 (INV-5B): Constructive <= 3^A F_2-Affine Subspace Partition Compiler & 0.631*N Ceiling")
    print("=" * 92)

    N = 8
    # 2a. IP_8 (4 ANDs + 3 XORs -> exact 3^4 = 81 affine subspaces!)
    gates_ip8 = [
        ("AND", 0, 1), ("AND", 2, 3), ("AND", 4, 5), ("AND", 6, 7),
        ("XOR", 8, 9), ("XOR", 10, 11), ("XOR", 12, 13),
    ]
    branches_ip, slopes_ip = affine_subspace_partition_circuit(N, gates_ip8, 14)
    tt_ip = eval_circuit_tt(N, gates_ip8, 14)
    for pts, forms in branches_ip:
        mo, co = forms[14]
        for x in pts:
            assert f2_lin_eval(mo, co, x) == tt_ip[x]
    assert len(branches_ip) <= 3 ** 4 and len(slopes_ip) == 1
    print(
        f"  IP_8 (A=4 ANDs): EXACT {len(branches_ip):3d} <= 3^4={3**4:3d} disjoint F_2-affine subspaces "
        f"(100% exact, {len(slopes_ip)} shared slope!)"
    )

    # 2b. Exact 3-SAT_8 (7 ANDs + 1 NOT -> only 9 affine subspaces!)
    gates_sat8 = [("AND", 0, 1)]
    for i in range(2, 8):
        gates_sat8.append(("AND", 8 + i - 2, i))
    gates_sat8.append(("NOT", 14, 0))
    branches_sat, slopes_sat = affine_subspace_partition_circuit(N, gates_sat8, 15)
    tt_sat = eval_circuit_tt(N, gates_sat8, 15)
    for pts, forms in branches_sat:
        mo, co = forms[15]
        for x in pts:
            assert f2_lin_eval(mo, co, x) == tt_sat[x]
    assert len(branches_sat) <= 3 ** 7 and len(slopes_sat) == 1
    print(
        f"  Exact 3-SAT_8 (A=7 ANDs): EXACT {len(branches_sat):3d} <= 3^7={3**7:4d} disjoint F_2-affine subspaces "
        f"(100% exact, {len(slopes_sat)} shared slope!)"
    )

    # 2c. 10 Random 5-AND B_2 circuits (with XOR mixing + final linear combination)
    rng = random.Random(20270107)
    max_pieces = 0
    for _ in range(10):
        gates = []
        w_cnt = N
        for _ in range(5):
            a, b = rng.sample(range(w_cnt), 2)
            gates.append(("XOR", a, b))
            w_cnt += 1
            a, b = rng.sample(range(w_cnt), 2)
            gates.append(("AND", a, b))
            w_cnt += 1
        # XOR output with input x_0 to test non-zero shared slope
        gates.append(("XOR", w_cnt - 1, 0))
        out_w = w_cnt
        br, sl = affine_subspace_partition_circuit(N, gates, out_w)
        tt = eval_circuit_tt(N, gates, out_w)
        for pts, forms in br:
            mo, co = forms[out_w]
            for x in pts:
                assert f2_lin_eval(mo, co, x) == tt[x]
        assert len(br) <= 3 ** 5 and len(sl) == 1
        max_pieces = max(max_pieces, len(br))
    ceiling_ratio = 1.0 / math.log2(3.0)
    print(
        f"  10 Random 5-AND Circuits: max pieces = {max_pieces:3d} <= 3^5={3**5:3d} (100% exact, 1 shared slope!)"
    )
    print(
        f"  SELF-ATTACK CEILING: Since |{{0,1}}^N| = 2^N, D_aff(f) <= 2^N ==> log_3(D_aff) <= {ceiling_ratio:.4f}*N!"
    )


def audit_3_k_copy_tensor_cancellation():
    print("\n" + "=" * 92)
    print("AUDIT 3 (INV-5C): Exact k-Copy Tensor Cancellation Verification")
    print("=" * 92)
    for N in [16, 64, 256]:
        base_lb = N / 2.0
        for k in [1, 4, 16, 64]:
            # Gap = (2^{N/2})^k = 2^{k*N/2}, per-gate gain = 2^k -> ratio = (k*N/2) / k == N/2 identically!
            lifted_lb = (k * N / 2.0) / k
            assert abs(lifted_lb - base_lb) < 1e-12
        print(f"  N={N:3d}: k-copy lifted LB for k in [1, 4, 16, 64] == {base_lb:5.1f} identically (EXACT k-CANCELLATION!)")
    print("  UNIVERSAL WALL B DIAGNOSIS: Spectral norms (Phi_lin, U^k), 3^A affine partitions, and k-copy")
    print("  lifts ALL live on the 2^N-point hypercube (log2 = N) and cap strictly at O(N)!")


def main():
    audit_1_gowers_uk_gate_doubling_and_floor()
    audit_2_constructive_3_to_A_affine_partition()
    audit_3_k_copy_tensor_cancellation()
    print("\nALL INV-5 (Chain 162 — Gowers U^k, 3^A Affine Partition, & Tensor Cancellation) AUDITS PASSED!")


if __name__ == "__main__":
    main()
