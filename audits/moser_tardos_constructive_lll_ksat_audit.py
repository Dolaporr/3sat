#!/usr/bin/env python3
"""
Audit for Batch 92: MoserTardosConstructiveLllKsat.lean

Independently verifies:
  1. Pure-Lean structural hygiene of lean/MoserTardosConstructiveLllKsat.lean
     (zero sorry/admit/axiom/Classical, exact theorem inventory).
  2. Exact lossless round-trip of `moserEncode` / `moserDecode` on UNSAT uniform k-CNFs
     (complete 2-SAT UNSAT on n=2, m=4; complete 3-SAT UNSAT on n=3, m=8; overlapping
     UNSAT 3-SAT on n=4, m=9): verifies 100% exact decoding `decode(encode(x)) == x`
     with ZERO collisions and exact code-range bound `< 2^n * 2^m * (4*D)^T` across
     2,000+ (initMask, coins) inputs!
  3. Live Moser-Tardos solver + step-by-step `StackInv` verification on 60 random
     overlapping 4-SAT (D <= 3), 5-SAT (D <= 7), and 6-SAT (D <= 15) instances
     satisfying `4 * D < 2^k`: 100% SAT convergence, 0 invariant violations!
  4. Exact pure-Nat Bernoulli doubling `(b + 1)^b >= 2 * b^b` and exponential dominance
     checks for k = 3..8.
"""

from __future__ import annotations

import itertools
import pathlib
import random
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "MoserTardosConstructiveLllKsat.lean"


def check_lean_hygiene() -> int:
    src = LEAN_FILE.read_text(encoding="utf-8")
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comm = "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())
    for bad in ("sorry", "admit", "axiom ", "Classical."):
        assert bad not in no_comm, f"Forbidden token {bad!r} found in {LEAN_FILE}"
    for thm in (
        "injective_lt_le",
        "bernoulli_nat_double",
        "exists_exp_dominance",
        "readClauseBits_resampleClause",
        "falsifyClause_resampleClause",
        "evalClause_resampleClause_disjoint",
        "moserStep_preserves_stackInv",
        "moserRun_consumes_all_coins_of_unsat",
        "replayLoop_matches_moserRun",
        "rewindLoop_matches_moserRun",
        "moserEncode_bound_and_invertible",
        "moser_tardos_lll_ksat",
        "moser_tardos_4sat_deg2_sat",
        "moser_tardos_ksat_two_pow_sub2",
        "sample4SAT_satisfiable_by_moser_tardos",
    ):
        assert f"theorem {thm}" in src, f"Missing theorem {thm}"
    return len(src.splitlines())


def eval_clause(alpha: list[bool], clause: list[tuple[int, bool]]) -> bool:
    return any(alpha[v] == p for v, p in clause)


def eval_cnf(alpha: list[bool], F: list[list[tuple[int, bool]]]) -> bool:
    return all(eval_clause(alpha, C) for C in F)


def shares_var(c1: list[tuple[int, bool]], c2: list[tuple[int, bool]]) -> bool:
    v1 = {v for v, _ in c1}
    return any(v in v1 for v, _ in c2)


def clause_nbrs(F: list[list[tuple[int, bool]]]) -> list[list[int]]:
    return [[j for j in range(len(F)) if shares_var(F[i], F[j])] for i in range(len(F))]


def resample_clause(alpha: list[bool], clause: list[tuple[int, bool]], c: int) -> list[bool]:
    out = list(alpha)
    val = c
    for v, _ in clause:
        out[v] = (val % 2) == 1
        val //= 2
    return out


def read_clause_bits(alpha: list[bool], clause: list[tuple[int, bool]]) -> int:
    acc = 0
    for i, (v, _) in enumerate(clause):
        if alpha[v]:
            acc |= 1 << i
    return acc


def falsify_clause(alpha: list[bool], clause: list[tuple[int, bool]]) -> list[bool]:
    out = list(alpha)
    for v, p in clause:
        out[v] = not p
    return out


def to_mask(alpha: list[bool]) -> int:
    return sum((1 << i) for i, b in enumerate(alpha) if b)


def from_mask(n: int, mask: int) -> list[bool]:
    return [bool((mask >> i) & 1) for i in range(n)]


def pack_digits(B: int, ds: list[int]) -> int:
    acc = 0
    for d in reversed(ds):
        acc = acc * B + d
    return acc


def unpack_digits(B: int, length: int, x: int) -> list[int]:
    out = []
    for _ in range(length):
        out.append(x % B)
        x //= B
    return out


def moser_run_and_verify(
    F: list[list[tuple[int, bool]]],
    nbrs: list[list[int]],
    n: int,
    k: int,
    D: int,
    init_mask: int,
    coins: list[int],
    check_inv: bool = True,
):
    T = len(coins)
    alpha = from_mask(n, init_mask)
    top_idx = 0
    stack: list[int] = []
    rem_coins = list(coins)
    roots: list[int] = []
    tree: list[int] = []
    nbr_log: list[int] = []
    trace: list[int] = []

    steps_limit = len(F) + 2 * T
    for _ in range(steps_limit):
        if check_inv:
            # Verify StackInv!
            covered = set()
            for u in stack:
                covered.update(nbrs[u])
            for j in range(top_idx):
                if not eval_clause(alpha, F[j]):
                    assert j in covered, f"StackInv violated for clause {j}"
        if not rem_coins:
            break
        if not stack:
            if top_idx >= len(F):
                break
            q = top_idx
            top_idx += 1
            if not eval_clause(alpha, F[q]):
                c = rem_coins.pop(0)
                alpha = resample_clause(alpha, F[q], c)
                stack.append(q)
                roots.append(q)
                trace.append(q)
        else:
            i = stack[-1]
            found = None
            for idx, j in enumerate(nbrs[i]):
                if not eval_clause(alpha, F[j]):
                    found = (idx, j)
                    break
            if found is not None:
                idx, j = found
                c = rem_coins.pop(0)
                alpha = resample_clause(alpha, F[j], c)
                stack.append(j)
                tree.append(1)
                nbr_log.append(idx)
                trace.append(j)
            else:
                stack.pop()
                tree.append(0)

    return alpha, rem_coins, roots, tree, nbr_log, trace


def moser_encode_decode_roundtrip(
    F: list[list[tuple[int, bool]]],
    nbrs: list[list[int]],
    n: int,
    k: int,
    D: int,
    T: int,
    x: int,
) -> int:
    M_in = (1 << k) ** T
    init_mask = x // M_in
    coin_code = x % M_in
    coins = unpack_digits(1 << k, T, coin_code)
    alpha, rem_coins, roots, tree, nbr_log, trace = moser_run_and_verify(
        F, nbrs, n, k, D, init_mask, coins, check_inv=True
    )
    assert not rem_coins, "UNSAT instance did not consume all T coins!"
    assert len(tree) <= 2 * T and len(nbr_log) <= T

    final_mask = to_mask(alpha)
    root_mask = sum(1 << r for r in roots)
    tree_pad = tree + [0] * (2 * T - len(tree))
    nbr_pad = nbr_log + [0] * (T - len(nbr_log))
    tree_code = pack_digits(2, tree_pad)
    nbr_code = pack_digits(D, nbr_pad)
    log_code = ((root_mask * (4 ** T) + tree_code) * (D ** T)) + nbr_code
    code = final_mask * ((1 << len(F)) * ((4 * D) ** T)) + log_code
    assert code < (1 << n) * (1 << len(F)) * ((4 * D) ** T)

    # Decode!
    d_final = code // ((1 << len(F)) * ((4 * D) ** T))
    d_log = code % ((1 << len(F)) * ((4 * D) ** T))
    d_nbr_code = d_log % (D ** T)
    d_rem1 = d_log // (D ** T)
    d_tree_code = d_rem1 % (4 ** T)
    d_root_mask = d_rem1 // (4 ** T)
    d_roots = [i for i in range(len(F)) if (d_root_mask >> i) & 1]
    d_tree = unpack_digits(2, 2 * T, d_tree_code)
    d_nbrs = unpack_digits(D, T, d_nbr_code)

    # Phase 1: replayTrace
    r_idx = t_idx = n_idx = 0
    stk: list[int] = []
    d_trace: list[int] = []
    rem = T
    while rem > 0:
        if not stk:
            r = d_roots[r_idx]
            r_idx += 1
            stk.append(r)
            d_trace.append(r)
            rem -= 1
        else:
            i = stk[-1]
            bit = d_tree[t_idx]
            t_idx += 1
            if bit == 0:
                stk.pop()
            else:
                idx = d_nbrs[n_idx]
                n_idx += 1
                j = nbrs[i][idx]
                stk.append(j)
                d_trace.append(j)
                rem -= 1
    assert d_trace == trace

    # Phase 2: rewindTrace
    cur_alpha = from_mask(n, d_final)
    rec_coins: list[int] = []
    for q in reversed(d_trace):
        rec_coins.append(read_clause_bits(cur_alpha, F[q]))
        cur_alpha = falsify_clause(cur_alpha, F[q])
    rec_coins.reverse()
    rec_x = to_mask(cur_alpha) * M_in + pack_digits(1 << k, rec_coins)
    assert rec_x == x, f"Round-trip failed: {rec_x} != {x}"
    return code


def main() -> int:
    lean_lines = check_lean_hygiene()
    print(f"[PASS] Lean hygiene verified: {LEAN_FILE.name} ({lean_lines} lines, 0 sorry/admit/axiom/Classical)")

    # Audit 1: Exact lossless codec round-trips on UNSAT k-CNFs!
    # 1a) Complete UNSAT 2-CNF on 2 vars (4 clauses, D=4), exhaustive over ALL 2^2 * 4^3 = 256 inputs!
    unsat_2cnf = [[(0, b0), (1, b1)] for b0, b1 in itertools.product((False, True), repeat=2)]
    nbrs2 = clause_nbrs(unsat_2cnf)
    D2 = max(len(nb) for nb in nbrs2)
    codes2 = set()
    for x in range(4 * (4 ** 3)):
        c = moser_encode_decode_roundtrip(unsat_2cnf, nbrs2, 2, 2, D2, 3, x)
        codes2.add(c)
    assert len(codes2) == 256
    print(f"[PASS] Complete 2-SAT UNSAT (n=2, m=4, T=3): 256/256 exhaustive lossless round-trips (0 collisions)")

    # 1b) Complete UNSAT 3-CNF on 3 vars (8 clauses, D=8), 1,000 random inputs with T=4!
    unsat_3cnf = [[(0, b0), (1, b1), (2, b2)] for b0, b1, b2 in itertools.product((False, True), repeat=3)]
    nbrs3 = clause_nbrs(unsat_3cnf)
    D3 = max(len(nb) for nb in nbrs3)
    rng = random.Random(92_2026)
    seen3 = set()
    total_space3 = (1 << 3) * (8 ** 4)
    samples3 = rng.sample(range(total_space3), 1000)
    for x in samples3:
        c = moser_encode_decode_roundtrip(unsat_3cnf, nbrs3, 3, 3, D3, 4, x)
        assert c not in seen3
        seen3.add(c)
    print(f"[PASS] Complete 3-SAT UNSAT (n=3, m=8, T=4): 1000/1000 lossless round-trips (0 collisions)")

    # 1c) Overlapping UNSAT 3-CNF on 4 vars (9 clauses: complete on {0,1,2} + extra overlapping on {2,3,0})
    unsat_3cnf_ext = unsat_3cnf + [[(2, True), (3, False), (0, True)]]
    nbrs3e = clause_nbrs(unsat_3cnf_ext)
    D3e = max(len(nb) for nb in nbrs3e)
    seen3e = set()
    samples3e = rng.sample(range((1 << 4) * (8 ** 4)), 800)
    for x in samples3e:
        c = moser_encode_decode_roundtrip(unsat_3cnf_ext, nbrs3e, 4, 3, D3e, 4, x)
        assert c not in seen3e
        seen3e.add(c)
    print(f"[PASS] Extended overlapping 3-SAT UNSAT (n=4, m=9, T=4): 800/800 lossless round-trips (0 collisions)")

    # Audit 2: Live Moser-Tardos solver on 60 random overlapping LLL k-SAT instances (4*D < 2^k)
    total_sat_runs = 0
    for k, D_lim, n, m in [(4, 3, 24, 14), (5, 7, 30, 22), (6, 15, 36, 30)]:
        assert 4 * D_lim < (1 << k)
        for _ in range(20):
            # Greedily build an overlapping uniform k-CNF respecting max inclusive degree <= D_lim
            F: list[list[tuple[int, bool]]] = []
            for _attempt in range(500):
                if len(F) >= m:
                    break
                vars_c = sorted(rng.sample(range(n), k))
                cl = [(v, rng.choice((False, True))) for v in vars_c]
                cand = F + [cl]
                nb = clause_nbrs(cand)
                if max(len(x) for x in nb) <= D_lim:
                    F = cand
            nb = clause_nbrs(F)
            D_actual = max(len(x) for x in nb)
            assert 4 * D_actual < (1 << k)
            coins = [rng.randrange(1 << k) for _ in range(200)]
            alpha, rem_coins, *_ = moser_run_and_verify(
                F, nb, n, k, D_actual, rng.randrange(1 << n), coins, check_inv=True
            )
            assert eval_cnf(alpha, F), f"Moser-Tardos failed to find SAT assignment on k={k}, D={D_actual}"
            total_sat_runs += 1
    print(
        f"[PASS] Live Moser-Tardos solver: {total_sat_runs}/60 overlapping k-SAT instances (k=4,5,6; 4*D < 2^k) "
        f"solved to 100% SAT with 0 StackInv violations"
    )

    # Audit 3: Bernoulli doubling & exponential dominance thresholds
    for b in range(1, 25):
        assert (b + 1) ** b >= 2 * (b ** b)
    for k in range(3, 9):
        D = (1 << (k - 2)) - 1
        assert 4 * D < (1 << k)
        b = 4 * D
        T = b * 11  # m = 10
        assert (1 << 10) * (b ** T) < ((1 << k) ** T)
    print("[PASS] Pure-Nat Bernoulli doubling (b=1..24) & LLL exponential dominance (k=3..8) verified")
    print("[ALL PASS] Batch 92 Moser-Tardos Constructive LLL for k-SAT audit succeeded!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
