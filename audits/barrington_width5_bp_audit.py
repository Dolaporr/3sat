#!/usr/bin/env python3
"""
Executable Audit for Batch 126: Barrington's Theorem (NC^1 ⊆ BP_5).

Independently verifies:
  1. The symmetric group S_5 has exactly 24 5-cycles, and the explicit commutator
     [cycA, cycB] = [(0 1 2 3 4), (0 1 4 2 3)] = (0 4 2 1 3) is a 5-cycle.
  2. Universal 5-cycle conjugacy + Barrington commutator factorization:
     for EVERY one of the 24 5-cycles σ ∈ S_5, factorA(σ) and factorB(σ) are 5-cycles
     with [factorA(σ), factorB(σ)] = σ.
  3. Exact semantic compilation & 4^d length bound on MAJ_3 (len=40), XOR_2 (len=16),
     PARITY_3, and 60 random Boolean formulas of depth ≤ 4 across ALL 2^n Boolean inputs.
"""

from __future__ import annotations

import itertools
import random
from dataclasses import dataclass
from typing import List, Tuple

Perm5 = Tuple[int, int, int, int, int]
ID5: Perm5 = (0, 1, 2, 3, 4)


def mul5(a: Perm5, b: Perm5) -> Perm5:
    return tuple(a[b[x]] for x in range(5))  # type: ignore[return-value]


def inv5(a: Perm5) -> Perm5:
    out = [0] * 5
    for x, y in enumerate(a):
        out[y] = x
    return tuple(out)  # type: ignore[return-value]


def comm5(a: Perm5, b: Perm5) -> Perm5:
    return mul5(mul5(a, b), mul5(inv5(a), inv5(b)))


def iter5(sigma: Perm5, k: int, x: int) -> int:
    for _ in range(k):
        x = sigma[x]
    return x


def is_five_cycle(sigma: Perm5) -> bool:
    orbit = [iter5(sigma, k, 0) for k in range(5)]
    return iter5(sigma, 5, 0) == 0 and len(set(orbit)) == 5


CYC_A: Perm5 = (1, 2, 3, 4, 0)  # (0 1 2 3 4)
CYC_B: Perm5 = (1, 4, 3, 0, 2)  # (0 1 4 2 3)
CYC_C: Perm5 = comm5(CYC_A, CYC_B)


def conj_perm(sigma: Perm5, tau: Perm5) -> Perm5:
    orbit_s = [iter5(sigma, k, 0) for k in range(5)]
    orbit_t = [iter5(tau, k, 0) for k in range(5)]
    idx_s = {v: k for k, v in enumerate(orbit_s)}
    return tuple(orbit_t[idx_s[x]] for x in range(5))  # type: ignore[return-value]


def factor_comm(sigma: Perm5) -> Tuple[Perm5, Perm5]:
    gamma = conj_perm(CYC_C, sigma)
    ginv = inv5(gamma)
    alpha = mul5(mul5(gamma, CYC_A), ginv)
    beta = mul5(mul5(gamma, CYC_B), ginv)
    return alpha, beta


@dataclass(frozen=True)
class Formula:
    kind: str  # "var", "not", "and", "or"
    var: int = 0
    left: "Formula | None" = None
    right: "Formula | None" = None

    def depth(self) -> int:
        if self.kind == "var":
            return 0
        if self.kind == "not":
            assert self.left is not None
            return self.left.depth()
        assert self.left is not None and self.right is not None
        return max(self.left.depth(), self.right.depth()) + 1

    def eval(self, bits: List[bool]) -> bool:
        if self.kind == "var":
            return bits[self.var]
        if self.kind == "not":
            assert self.left is not None
            return not self.left.eval(bits)
        assert self.left is not None and self.right is not None
        if self.kind == "and":
            return self.left.eval(bits) and self.right.eval(bits)
        return self.left.eval(bits) or self.right.eval(bits)


Instr5 = Tuple[int, Perm5, Perm5]
BP5 = List[Instr5]


def left_mul_bp5(tau: Perm5, prog: BP5) -> BP5:
    assert prog, "Barrington BP5 must be non-empty"
    v, p0, p1 = prog[0]
    return [(v, mul5(tau, p0), mul5(tau, p1))] + prog[1:]


def compile_bp5(phi: Formula, sigma: Perm5) -> BP5:
    assert is_five_cycle(sigma)
    if phi.kind == "var":
        return [(phi.var, ID5, sigma)]
    if phi.kind == "not":
        assert phi.left is not None
        return left_mul_bp5(sigma, compile_bp5(phi.left, inv5(sigma)))
    if phi.kind == "and":
        assert phi.left is not None and phi.right is not None
        alpha, beta = factor_comm(sigma)
        return (
            compile_bp5(phi.left, alpha)
            + compile_bp5(phi.right, beta)
            + compile_bp5(phi.left, inv5(alpha))
            + compile_bp5(phi.right, inv5(beta))
        )
    assert phi.kind == "or" and phi.left is not None and phi.right is not None
    sig_inv = inv5(sigma)
    alpha, beta = factor_comm(sig_inv)
    p1 = left_mul_bp5(alpha, compile_bp5(phi.left, inv5(alpha)))
    p2 = left_mul_bp5(beta, compile_bp5(phi.right, inv5(beta)))
    p3 = left_mul_bp5(inv5(alpha), compile_bp5(phi.left, alpha))
    p4 = left_mul_bp5(inv5(beta), compile_bp5(phi.right, beta))
    return left_mul_bp5(sigma, p1 + p2 + p3 + p4)


def eval_bp5(prog: BP5, bits: List[bool]) -> Perm5:
    acc = ID5
    for v, p0, p1 in prog:
        acc = mul5(acc, p1 if bits[v] else p0)
    return acc


def rand_formula(rng: random.Random, nvars: int, max_depth: int) -> Formula:
    if max_depth == 0 or rng.random() < 0.25:
        f = Formula("var", var=rng.randrange(nvars))
        return Formula("not", left=f) if rng.random() < 0.4 else f
    kind = rng.choice(["and", "or"])
    f = Formula(kind, left=rand_formula(rng, nvars, max_depth - 1), right=rand_formula(rng, nvars, max_depth - 1))
    return Formula("not", left=f) if rng.random() < 0.35 else f


def main() -> None:
    # 1. Verify all 24 5-cycles in S_5 and universal commutator factorization
    all_s5 = list(itertools.permutations(range(5)))
    five_cycles = [p for p in all_s5 if is_five_cycle(p)]
    assert len(five_cycles) == 24, f"Expected 24 5-cycles, got {len(five_cycles)}"
    assert is_five_cycle(CYC_A) and is_five_cycle(CYC_B) and is_five_cycle(CYC_C)
    assert CYC_C == (4, 3, 1, 0, 2), f"Unexpected CYC_C: {CYC_C}"

    for sigma in five_cycles:
        gamma = conj_perm(CYC_A, sigma)
        assert mul5(mul5(gamma, CYC_A), inv5(gamma)) == sigma
        alpha, beta = factor_comm(sigma)
        assert is_five_cycle(alpha) and is_five_cycle(beta)
        assert comm5(alpha, beta) == sigma

    print(f"[PASS] S_5 check: 24/24 five-cycles verified; CYC_C={CYC_C}; universal conjugacy & commutator factorization exact.")

    # 2. Live witnesses: XOR_2, MAJ_3, PARITY_3
    x0, x1, x2 = Formula("var", 0), Formula("var", 1), Formula("var", 2)
    xor2 = Formula("or", left=Formula("and", left=x0, right=Formula("not", left=x1)),
                   right=Formula("and", left=Formula("not", left=x0), right=x1))
    maj3 = Formula("or", left=Formula("and", left=x0, right=x1),
                   right=Formula("or", left=Formula("and", left=x0, right=x2),
                                 right=Formula("and", left=x1, right=x2)))
    xor12 = Formula("or", left=Formula("and", left=x1, right=Formula("not", left=x2)),
                    right=Formula("and", left=Formula("not", left=x1), right=x2))
    parity3 = Formula("or", left=Formula("and", left=x0, right=Formula("not", left=xor12)),
                      right=Formula("and", left=Formula("not", left=x0), right=xor12))

    for name, f, nvars, exp_len in [("XOR_2", xor2, 2, 16), ("MAJ_3", maj3, 3, 40), ("PARITY_3", parity3, 3, None)]:
        bp = compile_bp5(f, CYC_A)
        assert len(bp) <= 4 ** f.depth()
        if exp_len is not None:
            assert len(bp) == exp_len, f"{name}: expected len {exp_len}, got {len(bp)}"
        for mask in range(1 << nvars):
            bits = [bool((mask >> i) & 1) for i in range(nvars)]
            got = eval_bp5(bp, bits)
            want = CYC_A if f.eval(bits) else ID5
            assert got == want, f"{name} mismatch on {bits}"
        print(f"[PASS] {name}: depth={f.depth()}, BP5 length={len(bp)} <= 4^{f.depth()}={4**f.depth()}, {1<<nvars}/{1<<nvars} inputs exact.")

    # 3. 60 random depth <= 4 formulas across all 2^4 = 16 inputs each
    rng = random.Random(126_2026)
    max_len_seen = 0
    for idx in range(60):
        f = rand_formula(rng, 4, 4)
        sigma = rng.choice(five_cycles)
        bp = compile_bp5(f, sigma)
        assert len(bp) <= 4 ** f.depth()
        max_len_seen = max(max_len_seen, len(bp))
        for mask in range(16):
            bits = [bool((mask >> i) & 1) for i in range(4)]
            assert eval_bp5(bp, bits) == (sigma if f.eval(bits) else ID5), f"Mismatch on formula {idx}"

    print(f"[PASS] Randomized audit: 60/60 random depth<=4 formulas (960/960 truth-table checks, max BP5 len={max_len_seen}) exact.")


if __name__ == "__main__":
    main()
