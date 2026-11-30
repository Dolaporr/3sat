#!/usr/bin/env python3
"""
Audit for Batch 71 (Moonshot #2): Full-Basis B_2 Gate-Elimination Engine & Schnorr 2n-3 Lower Bound.

Verifies:
  1. Exact semantic soundness & gate-drop inequality `(elimVar C v b).size + outdeg(v) <= C.size`
     across 250 random full-basis B_2 circuits (all 16 binary Boolean ops) on all 2^n assignments.
  2. Exact `Q_{2,3}` three-subfunction property for `MOD_3(V, r)` across all pairs (u, v) and
     all residues r in {0, 1, 2} for n = 3..7 (and verifies why n = 2 has only 2 subfunctions).
  3. Concrete optimal/explicit full-basis B_2 circuits for `MOD_3` at n = 2 (1 gate = 2n-3),
     n = 3 (3 gates = 2n-3), and general ripple-mod-3 circuits for n = 4..8, verifying exact
     equivalence to `MOD_3` and watching `elimVar` kill >= 2 gates per variable!
"""

import random
import sys
from itertools import product

# Wire representations: ("const", bool), ("inp", int), ("gate", int)
# SimpWire representations: ("const", bool), ("wire", neg_bool, wire)

def eval_op(op_id: int, a: bool, b: bool) -> bool:
    idx = (2 if a else 0) + (1 if b else 0)
    return bool((op_id >> idx) & 1)

def op_from_fn(fn) -> int:
    op_id = 0
    for a in (False, True):
        for b in (False, True):
            idx = (2 if a else 0) + (1 if b else 0)
            if fn(a, b):
                op_id |= (1 << idx)
    return op_id

def eval_wire(x, gvals, w):
    kind, val = w
    if kind == "const":
        return val
    if kind == "inp":
        return x[val]
    return gvals[val]

def eval_circuit(C, x):
    gates, out, out_neg = C
    gvals = []
    for op_id, in1, in2 in gates:
        v1 = eval_wire(x, gvals, in1)
        v2 = eval_wire(x, gvals, in2)
        gvals.append(eval_op(op_id, v1, v2))
    return out_neg ^ eval_wire(x, gvals, out)

def var_outdeg(v, gates):
    return sum(1 for _, i1, i2 in gates if i1 == ("inp", v) or i2 == ("inp", v))

def collapse_unary(f0: bool, f1: bool, w):
    if f0 == f1:
        return ("const", f0)
    return ("wire", f0, w)

def collapse_gate(op_id: int, s1, s2):
    if s1[0] == "const" and s2[0] == "const":
        return ("inl", ("const", eval_op(op_id, s1[1], s2[1])))
    if s1[0] == "const" and s2[0] == "wire":
        b1 = s1[1]
        _, neg2, w2 = s2
        f0 = eval_op(op_id, b1, neg2 ^ False)
        f1 = eval_op(op_id, b1, neg2 ^ True)
        return ("inl", collapse_unary(f0, f1, w2))
    if s1[0] == "wire" and s2[0] == "const":
        _, neg1, w1 = s1
        b2 = s2[1]
        f0 = eval_op(op_id, neg1 ^ False, b2)
        f1 = eval_op(op_id, neg1 ^ True, b2)
        return ("inl", collapse_unary(f0, f1, w1))
    _, neg1, w1 = s1
    _, neg2, w2 = s2
    new_op = op_from_fn(lambda a, b: eval_op(op_id, neg1 ^ a, neg2 ^ b))
    return ("inr", (new_op, w1, w2))

def subst_wire(v: int, b: bool, env, w):
    kind, val = w
    if kind == "const":
        return ("const", val)
    if kind == "inp":
        return ("const", b) if val == v else ("wire", False, ("inp", val))
    return env[val]

def elim_var(C, v: int, b: bool):
    gates, out, out_neg = C
    env = []
    out_gs = []
    for op_id, in1, in2 in gates:
        s1 = subst_wire(v, b, env, in1)
        s2 = subst_wire(v, b, env, in2)
        tag, res = collapse_gate(op_id, s1, s2)
        if tag == "inl":
            env.append(res)
        else:
            new_idx = len(out_gs)
            out_gs.append(res)
            env.append(("wire", False, ("gate", new_idx)))
    sw_out = subst_wire(v, b, env, out)
    if sw_out[0] == "const":
        return (out_gs, ("const", out_neg ^ sw_out[1]), False)
    _, neg, w = sw_out
    return (out_gs, w, out_neg ^ neg)

def audit_random_circuits():
    rng = random.Random(20261130)
    n = 5
    checked = 0
    total_dropped = 0
    for _ in range(250):
        num_gates = rng.randint(1, 14)
        gates = []
        for idx in range(num_gates):
            op_id = rng.randint(0, 15)
            choices = [("const", False), ("const", True)] + [("inp", i) for i in range(n)] + [("gate", j) for j in range(idx)]
            in1 = rng.choice(choices)
            in2 = rng.choice(choices)
            gates.append((op_id, in1, in2))
        out_choices = [("const", False), ("const", True)] + [("inp", i) for i in range(n)] + [("gate", j) for j in range(num_gates)]
        C = (gates, rng.choice(out_choices), rng.choice([False, True]))
        v = rng.randrange(n)
        b = rng.choice([False, True])
        C2 = elim_var(C, v, b)
        deg = var_outdeg(v, gates)
        assert len(C2[0]) + deg <= len(gates), f"Drop violated: {len(C2[0])} + {deg} > {len(gates)}"
        total_dropped += len(gates) - len(C2[0])
        for bits in product([False, True], repeat=n):
            x = list(bits)
            x_fix = list(bits)
            x_fix[v] = b
            assert eval_circuit(C2, x) == eval_circuit(C, x_fix), "Semantic mismatch!"
        checked += 1
    print(f"[PASS] Random B_2 circuit restriction audit: {checked}/250 exact across all 2^{n}=32 inputs (total gates killed={total_dropped}).")

def audit_mod3_q23():
    # Verify n = 2 has only 2 distinct subfunctions (tightness of n >= 3 hypothesis!)
    for r in range(3):
        subfuncs = set()
        for a, b in product([False, True], repeat=2):
            subfuncs.add(((int(a) + int(b)) % 3) == r)
        assert len(subfuncs) == 2
    # Verify n = 3..7 satisfies Q_{2,3} for ALL pairs (u, v) and ALL residues r in {0,1,2}!
    for n in range(3, 8):
        for r in range(3):
            for u in range(n):
                for v in range(u + 1, n):
                    subfuncs = set()
                    others = [i for i in range(n) if i not in (u, v)]
                    for a, b in product([False, True], repeat=2):
                        tt = []
                        for rest_bits in product([False, True], repeat=len(others)):
                            s = int(a) + int(b) + sum(int(bit) for bit in rest_bits)
                            tt.append((s % 3) == r)
                        subfuncs.add(tuple(tt))
                    assert len(subfuncs) == 3, f"Expected 3 subfuncs for n={n}, r={r}, got {len(subfuncs)}"
    print("[PASS] Exhaustive Q_{2,3} audit: MOD_3 has 2 subfuncs at n=2, and EXACTLY 3 subfuncs on EVERY pair for n=3..7, r=0,1,2.")

def build_mod3_optimal_small(n: int):
    """Build exact B_2 circuits for MOD_3(x_0..x_{n-1}, r=0)."""
    op_nor = op_from_fn(lambda a, b: (not a) and (not b))
    op_xnor = op_from_fn(lambda a, b: a == b)
    op_and = op_from_fn(lambda a, b: a and b)
    op_xor = op_from_fn(lambda a, b: a != b)
    op_or = op_from_fn(lambda a, b: a or b)
    op_and_not_b = op_from_fn(lambda a, b: a and (not b))

    if n == 2:
        # MOD_3(x0, x1, 0) = NOR(x0, x1): 1 gate = 2*2 - 3 (EXACT TIGHT MATCH!)
        return ([(op_nor, ("inp", 0), ("inp", 1))], ("gate", 0), False)
    if n == 3:
        # MOD_3(x0, x1, x2, 0) = (x0 == x1) AND (x1 == x2): 3 gates = 2*3 - 3 (EXACT TIGHT MATCH!)
        return ([
            (op_xnor, ("inp", 0), ("inp", 1)),
            (op_xnor, ("inp", 1), ("inp", 2)),
            (op_and, ("gate", 0), ("gate", 1)),
        ], ("gate", 2), False)
    # General ripple mod-3 state machine: maintain 2 bits (s1, s0) encoding sum mod 3 in {00, 01, 10}
    # Start after x0, x1: s0 = x0 XOR x1, s1 = x0 AND x1 (2 gates!)
    gates = [
        (op_xor, ("inp", 0), ("inp", 1)),  # gate 0: s0
        (op_and, ("inp", 0), ("inp", 1)),  # gate 1: s1
    ]
    s0 = ("gate", 0)
    s1 = ("gate", 1)
    # Add bit x_i to (s1, s0) in {00, 01, 10}:
    #   if x_i = 0: (s1', s0') = (s1, s0)
    #   if x_i = 1: 00->01, 01->10, 10->00
    #   Equivalently:
    #     t  = s0 XOR x_i         (if x=0: s0; if x=1: 00->1, 01->0, 10->1)
    #     s0' = t AND (NOT s1)    (wait: if x=1 & 10 -> t=1, s1=1 -> 0! Check x=0 & 10 -> s0=0, t=0 -> 0!
    #                              Check x=0 & 01 -> t=1, s1=0 -> 1! Check x=1 & 00 -> t=1, s1=0 -> 1!
    #                              Check x=1 & 01 -> t=0, s1=0 -> 0! EXACT!)
    #     s1' = (s1 XOR x_i) AND (NOT s0')? Check:
    #       x=0: 00->0, 01->0, 10->1 (s1 XOR 0 = s1, NOT s0' = 1,0,1 -> 0,0,1!)
    #       x=1: 00->0 (s1 XOR 1=1, s0'=1 -> 0!), 01->1 (s1 XOR 1=1, s0'=0 -> 1!), 10->0 (s1 XOR 1=0, s0'=0 -> 0!)
    #     Wait: THAT'S ONLY 4 GATES PER BIT!
    for i in range(2, n - 1):
        xi = ("inp", i)
        idx_t = len(gates)
        gates.append((op_xor, s0, xi))
        idx_s0 = len(gates)
        gates.append((op_and_not_b, ("gate", idx_t), s1))
        idx_u = len(gates)
        gates.append((op_xor, s1, xi))
        idx_s1 = len(gates)
        gates.append((op_and_not_b, ("gate", idx_u), ("gate", idx_s0)))
        s0 = ("gate", idx_s0)
        s1 = ("gate", idx_s1)
    # Final bit x_{n-1}: we want (s1, s0) + x_{n-1} == 0 mod 3!
    #   x=0 -> (0,0), i.e., NOT(s0 OR s1)
    #   x=1 -> (1,0), i.e., s1 AND (NOT s0)
    #   Combined: (s1 == x) AND (NOT s0)!
    #   Check: s0=1 -> always False (01+0=1, 01+1=2). s0=0 -> s1=0 needs x=0; s1=1 needs x=1!
    #   ONLY 2 FINAL GATES!! Total for n >= 3: 2 + 4*(n-3) + 2 = 4n - 8 gates! (At n=3: 4 gates; at n=4: 8 gates.)
    xn = ("inp", n - 1)
    idx_eq = len(gates)
    gates.append((op_xnor, s1, xn))
    idx_out = len(gates)
    gates.append((op_and_not_b, ("gate", idx_eq), s0))
    return (gates, ("gate", idx_out), False)

def audit_explicit_mod3_circuits():
    for n in range(2, 9):
        C = build_mod3_optimal_small(n)
        sz = len(C[0])
        lb = 2 * n - 3
        assert sz >= lb, f"Lower bound violated at n={n}!"
        for bits in product([False, True], repeat=n):
            expected = (sum(int(b) for b in bits) % 3) == 0
            got = eval_circuit(C, bits)
            assert got == expected, f"MOD_3 circuit wrong at n={n}, bits={bits}: got {got}, expected {expected}"
        # Also verify Schnorr gate-elimination step finds a variable killing >= 2 gates for n >= 3!
        if n >= 3:
            max_kill = max(len(C[0]) - len(elim_var(C, v, False)[0]) for v in range(n))
            assert max_kill >= 2, f"Expected >=2 gates killed at n={n}, got {max_kill}"
            print(f"  n={n}: explicit B_2 size={sz:2d} >= Schnorr LB 2n-3={lb:2d} (max single-var kill={max_kill})")
        else:
            print(f"  n={n}: explicit B_2 size={sz:2d} == Schnorr LB 2n-3={lb:2d} (EXACT TIGHT MATCH)")
    print("[PASS] Explicit MOD_3 B_2 circuits verified exact for n=2..8 against Schnorr 2n-3 lower bound.")

if __name__ == "__main__":
    audit_random_circuits()
    audit_mod3_q23()
    audit_explicit_mod3_circuits()
    print("ALL BATCH 71 AUDITS PASSED.")
    sys.exit(0)
