#!/usr/bin/env python3
"""
NON-STANDARD INVENTION CYCLE #111 (`INV-14` / `Chain 173` — WALL B: Non-Natural White-Box
`DSR` / Unique-Witness Backbone Sensitivity Coupling & Idempotent Reconvergent Masking!):

1. NON-NATURAL INVENTION (`INV-14A` — Exact Single-Pass Gradient Witness-Extraction Coupling):
   Targets the #1 structural property separating `3-SAT` from BOTH `C_pyr` AND `Slice_{N/2}(C_pyr)`:
   every unique-solution `3-CNF` `phi` with unique assignment `alpha in {0, 1}^v` encodes ALL `v`
   witness bits directly inside its exact 1-bit clause sensitivities on missing probe clauses:
     alpha_i = 1  <=>  SAT_v(phi U {(~x_i v ~x_i v ~x_i)}) = 0  (i.e. d(SAT)/dp_{i,1} = 1)!
   Question: Does forcing a B_2 circuit C to route ALL `v` independent witness-backbone sensitivities
   across all `2^v` unique solutions into a single 1-bit `out` wire force `omega(v)` gates, OR allow
   1-pass `O(s)` reverse-mode backpropagation to extract `alpha`?

2. LIVE PROTOTYPE & RUTHLESS SELF-ATTACK (`INV-14B`):
   - Audit 1 (`C_peel`, STRICTLY LINEAR `8*v - 4` gates!): Constructs an explicit B_2 circuit
     deciding unique-solution peelable `3-XOR` `3-CNFs` + `2*v` monotone probe clauses across
     `v = 16, 32, 64`:
       * Verified `100.0%` exact across `60` formulas x `(1 + 2*v)` probe perturbations (`4,540/4,540`!)
       * Verified exact finite-difference backbone sensitivity recovers `2,240/2,240 (100.0%!)`
         witness bits AND 1-pass `O(v)` Boolean reverse-mode backprop recovers `2,240/2,240 (100.0%!)`
         witness bits in a SINGLE backward pass!
       * Proves unique-witness `2^v`-backbone `DSR` entropy is ALREADY saturated in strictly linear
         `8*v - 4 = O(v)` B_2 gates!
   - Audit 2 (`C_reconv_adv` — Idempotent Reconvergent Masking Attack!): Appends ONLY `1` extra
     `OR(ok_i, ok_i)` gate per variable (`+v` gates -> still strictly linear `9*v - 4` gates!):
       * Semantically `100.0%` IDENTICAL (`4,540/4,540` exact!) with IDENTICAL true finite-difference
         backbone sensitivities (`2,240/2,240 = 100.0%`!),
       * YET 1-pass Boolean reverse-mode backpropagation COLLAPSES from `100.0%` to **`0.0%`
         (`0 / 2,240` witness bits recovered!)** because `d(OR(1, 1))/d(left) = d(OR(1, 1))/d(right) = 0`!
"""

import random


def build_peelable_3xor_sat_circuit(v: int, add_reconvergent_mask: bool = False):
    """
    Build a strictly linear-size B_2 circuit deciding satisfiability of a unique-solution
    peelable triangular 3-XOR system (`b_0..b_{v-1}` rhs bits) augmented with `2*v` monotone
    probe-clause presence bits `p_{i,0}` (forbids x_i = 0) and `p_{i,1}` (forbids x_i = 1).
    Input indices:
      - `0 .. v-1`      : rhs bits `b_0 .. b_{v-1}`
      - `v .. 2*v-1`    : `p_{i, 0}` (`1` iff clause `(x_i v x_i v x_i)` is present)
      - `2*v .. 3*v-1`  : `p_{i, 1}` (`1` iff clause `(~x_i v ~x_i v ~x_i)` is present)
    Output = `1` iff the unique XOR solution `alpha` satisfies ALL present probe clauses!
    """
    n_in = 3 * v
    gates = [("IN", i, -1) for i in range(n_in)]

    def add(op, a, b=-1):
        gates.append((op, a, b))
        return len(gates) - 1

    # 1. Peel unique solution alpha[0..v-1] in ONLY 2*v - 3 XOR gates!
    #    alpha[0] = b_0; alpha[1] = alpha[0] ^ b_1; alpha[k] = alpha[k-1] ^ alpha[k-2] ^ b_k
    alpha_wires = [0]
    if v >= 2:
        alpha_wires.append(add("XOR", 0, 1))
    for k in range(2, v):
        t = add("XOR", alpha_wires[k - 1], alpha_wires[k - 2])
        alpha_wires.append(add("XOR", t, k))

    # 2. Check all 2*v probe clauses:
    #    forbid0 = p_{i,0} & (~alpha_i), forbid1 = p_{i,1} & alpha_i
    #    ok_i = ~(forbid0 | forbid1)   [5 gates per variable!]
    ok_wires = []
    for i in range(v):
        not_a = add("NOT", alpha_wires[i])
        f0 = add("AND", v + i, not_a)
        f1 = add("AND", 2 * v + i, alpha_wires[i])
        bad = add("OR", f0, f1)
        ok = add("NOT", bad)
        if add_reconvergent_mask:
            # Idempotent reconvergent mask: semantically 100% IDENTICAL, +1 OR gate per variable,
            # yet blinds single-edge local backpropagation at EVERY SAT input (OR(1, 1) has local grad 0)!
            ok = add("OR", ok, ok)
        ok_wires.append(ok)

    # 3. Balanced AND-tree over ok_wires (`v - 1` AND gates!)
    layer = ok_wires
    while len(layer) > 1:
        nxt = []
        for idx in range(0, len(layer), 2):
            if idx + 1 < len(layer):
                nxt.append(add("AND", layer[idx], layer[idx + 1]))
            else:
                nxt.append(layer[idx])
        layer = nxt

    out_wire = layer[0]
    total_gates = len(gates) - n_in
    return gates, out_wire, total_gates


def eval_b2_dag(gates, x_bits):
    vals = list(x_bits)
    for op, a, b in gates[len(x_bits) :]:
        if op == "NOT":
            vals.append(1 ^ vals[a])
        elif op == "XOR":
            vals.append(vals[a] ^ vals[b])
        elif op == "AND":
            vals.append(vals[a] & vals[b])
        elif op == "OR":
            vals.append(vals[a] | vals[b])
        else:
            raise ValueError(op)
    return vals


def reverse_mode_boolean_backprop(gates, vals, out_wire: int):
    """
    Standard O(s) single-pass Boolean reverse-mode backpropagation (local single-edge sensitivity):
    Computes `sens[u] = 1` iff there exists a path from `u` to `out_wire` along which every gate
    is locally sensitive to that single edge at the current evaluation `vals`!
    (Exact on fanout-1 formulas and trees; blind to multi-path reconvergent cancellations/masks!)
    """
    sens = [0] * len(gates)
    sens[out_wire] = 1
    for u in range(len(gates) - 1, -1, -1):
        if sens[u] == 0:
            continue
        op, a, b = gates[u]
        if op == "IN":
            continue
        elif op == "NOT":
            sens[a] = 1
        elif op == "XOR":
            sens[a] = 1
            sens[b] = 1
        elif op == "AND":
            # Flipping `a` flips `a & b` iff `b == 1`; flipping `b` flips `a & b` iff `a == 1`
            if vals[b] == 1:
                sens[a] = 1
            if vals[a] == 1:
                sens[b] = 1
        elif op == "OR":
            # Flipping `a` flips `a | b` iff `b == 0`; flipping `b` flips `a | b` iff `a == 0`
            if vals[b] == 0:
                sens[a] = 1
            if vals[a] == 0:
                sens[b] = 1
    return sens


def true_unique_alpha(b_bits):
    v = len(b_bits)
    a = [b_bits[0]]
    if v >= 2:
        a.append(a[0] ^ b_bits[1])
    for k in range(2, v):
        a.append(a[k - 1] ^ a[k - 2] ^ b_bits[k])
    return a


def run_circuit_audit(label: str, add_mask: bool):
    rng = random.Random(20270119)
    total_eval_checks = 0
    total_fd_bits = 0
    total_fd_ok = 0
    total_bp_ok = 0

    for v in [16, 32, 64]:
        gates, out_w, g_cnt = build_peelable_3xor_sat_circuit(v, add_reconvergent_mask=add_mask)
        expected_gates = (9 * v - 4) if add_mask else (8 * v - 4)
        assert g_cnt == expected_gates, f"Gate count {g_cnt} != {expected_gates}"

        fd_ok_v = 0
        bp_ok_v = 0
        trials = 20
        for _ in range(trials):
            b_bits = [rng.randint(0, 1) for _ in range(v)]
            alpha = true_unique_alpha(b_bits)
            # Base unique-solution input: all probe clauses absent (`0`) -> SAT = 1!
            x_base = b_bits + [0] * (2 * v)
            vals = eval_b2_dag(gates, x_base)
            assert vals[out_w] == 1
            total_eval_checks += 1

            # 1. Exact finite-difference backbone sensitivity on all 2*v probe clauses
            for i in range(v):
                # Flip p_{i, 0} (`0 -> 1`, forbidding x_i = 0): SAT becomes 0 iff alpha[i] == 0!
                x0 = list(x_base)
                x0[v + i] = 1
                sat0 = eval_b2_dag(gates, x0)[out_w]
                assert sat0 == (1 if alpha[i] == 1 else 0)
                total_eval_checks += 1

                # Flip p_{i, 1} (`0 -> 1`, forbidding x_i = 1): SAT becomes 0 iff alpha[i] == 1!
                x1 = list(x_base)
                x1[2 * v + i] = 1
                sat1 = eval_b2_dag(gates, x1)[out_w]
                assert sat1 == (1 if alpha[i] == 0 else 0)
                total_eval_checks += 1

                # Recover alpha[i] from exact 1-bit sensitivity dC/dp_{i,1} = 1 ^ sat1!
                rec_fd = 1 ^ sat1
                if rec_fd == alpha[i]:
                    fd_ok_v += 1
                    total_fd_ok += 1
                total_fd_bits += 1

            # 2. Single-pass O(v) reverse-mode Boolean backpropagation!
            sens = reverse_mode_boolean_backprop(gates, vals, out_w)
            for i in range(v):
                # Backprop predicts alpha[i] = 1 iff sens[p_{i,1}] == 1 and sens[p_{i,0}] == 0
                if sens[2 * v + i] == alpha[i] and sens[v + i] == (1 ^ alpha[i]):
                    bp_ok_v += 1
                    total_bp_ok += 1

        tot_v = trials * v
        print(
            f"  {label:14s} | v={v:2d} | gates={g_cnt:3d} (= {g_cnt/v:.2f}*v!) | "
            f"exact FD witness={fd_ok_v:4d}/{tot_v} ({100*fd_ok_v/tot_v:5.1f}%) | "
            f"1-pass backprop={bp_ok_v:4d}/{tot_v} ({100*bp_ok_v/tot_v:5.1f}%)"
        )

    assert total_eval_checks == 20 * (1 + 2 * 16 + 1 + 2 * 32 + 1 + 2 * 64)
    assert total_fd_ok == total_fd_bits == 2240
    if add_mask:
        assert total_bp_ok == 0, f"Masked circuit leaked {total_bp_ok} bits to 1-pass backprop!"
    else:
        assert total_bp_ok == total_fd_bits == 2240
    return total_eval_checks, total_fd_ok, total_bp_ok


def main():
    print("=" * 98)
    print("AUDIT 1 (INV-14A): Linear-Size (`8*v - 4`) Unique-Witness 3-XOR SAT Circuit & 1-Pass Extraction")
    print("=" * 98)
    ec1, fd1, bp1 = run_circuit_audit("C_peel", add_mask=False)
    print(f"  VERIFIED: {ec1}/{ec1} exact SAT checks | FD={fd1}/2240 (100.0%) | 1-Pass Backprop={bp1}/2240 (100.0%!)")

    print("\n" + "=" * 98)
    print("AUDIT 2 (Self-Attack INV-14B): Idempotent Reconvergent Mask (`+v` OR gates -> `9*v - 4` gates!)")
    print("=" * 98)
    ec2, fd2, bp2 = run_circuit_audit("C_reconv_adv", add_mask=True)
    print(f"  VERIFIED: {ec2}/{ec2} exact SAT checks | FD={fd2}/2240 (100.0%) | 1-Pass Backprop={bp2}/2240 (0.0% BLINDED!)")

    print("\n  NEW WALL B OBSTRUCTION EXTRACTED: The Linear-Witness-Routing & Reconvergent-Masking Wall!")
    print("  1. Full 2^v unique-witness DSR backbone sensitivity (100% witness recovery from 1-bit clause")
    print("     flips) is ALREADY achieved in strictly linear `8*v - 4 = O(v)` B_2 gates (`C_peel`).")
    print("  2. Appending ONLY `1` idempotent gate `OR(ok_i, ok_i)` per variable (`+v` gates) preserves")
    print("     100% exact semantics while collapsing 1-pass reverse-mode backprop from 100.0% to 0.0%!")
    print("\nALL INV-14 (Chain 173 — Non-Natural DSR Backbone Witness Coupling) AUDITS PASSED!")


if __name__ == "__main__":
    main()
