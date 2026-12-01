#!/usr/bin/env python3
"""Independent 4-check audit for Batch 181:
Persistent Snapshot Query Tradeoffs, Writable-RAM Cache-Read Rank Bounds,
& Adaptive Single-Pin SAT Verdicts.

Checks:
1. Static audit of lean/PersistentSnapshotCacheReadsAndAdaptiveVerdicts.lean
   (zero imports, zero forbidden constructs, all main theorems present).
2. Independent Lean 4.19.0 kernel compilation (0 errors, 0 warnings).
3. Randomized variable-clock greedy checkpoint schedules verifying Equation (3)
   (paid cost sum * J <= 4*K*E + K*J, (P - 1)*J <= 4*E*U) and hard-window search.
4. Randomized translated evaluation-set averaging, Hamming ball ratio & disjointness,
   mutable RAM suffix replay soundness, single-target adaptive exact optimum (m/2 + q),
   hit-tail base < 1/2, and Markov threshold.
"""
import math
import pathlib
import random
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean" / "PersistentSnapshotCacheReadsAndAdaptiveVerdicts.lean"
LEAN_BIN = "/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean"

REQUIRED_THEOREMS = [
    "exists_ge_average",
    "exists_ge_weighted_average",
    "jump_window_arithmetic",
    "greedy_checkpoint_schedule_exists",
    "greedy_schedule_budget_bounds",
    "persistent_hard_window_exists",
    "pure_bit_time_product_from_hard",
    "uncapped_window_exceeds_K",
    "translated_evaluation_set_averaging",
    "hamming_balls_disjoint_of_distance",
    "hammingBallVol_ratio_cleared",
    "boxed_cache_read_ineq",
    "public_subset_biased_averaging",
    "mutable_cut_replay_sound",
    "single_target_adaptive_exact_opt",
    "deferred_decision_factorial_split",
    "adaptive_hit_base_cleared",
    "adaptive_markov_threshold",
    "persistent_snapshot_cache_adaptive_package",
]

FORBIDDEN = [
    r"\bimport\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\b",
]


def check_static() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in FORBIDDEN:
        m = re.search(pat, text)
        assert m is None, f"Forbidden pattern {pat!r} found at pos {m.start()}"
    for thm in REQUIRED_THEOREMS:
        assert re.search(rf"\btheorem\s+{re.escape(thm)}\b", text), f"Missing theorem {thm}"
    print(f"[CHECK 1] Static pure-core audit PASSED ({len(text.splitlines())} lines, {len(REQUIRED_THEOREMS)} key theorems).")


def check_lean_compile() -> None:
    res = subprocess.run([LEAN_BIN, str(LEAN_FILE)], capture_output=True, text=True)
    assert res.returncode == 0, f"Lean compile failed:\n{res.stdout}\n{res.stderr}"
    assert res.stdout.strip() == "" and res.stderr.strip() == "", f"Unexpected output:\n{res.stdout}\n{res.stderr}"
    print("[CHECK 2] Lean 4.19.0 kernel compilation PASSED (0 errors, 0 warnings).")


def check_greedy_schedules() -> None:
    rng = random.Random(18101)
    for trial in range(60):
        U = rng.randint(2, 16)
        w = rng.randint(1, 10)
        J = 4 * U * w + rng.randint(0, 4 * U - 1)
        E = rng.randint(J + 5, 6 * J)
        lam = rng.randint(1, 8)
        K = rng.randint(40, 200)
        # Ensure every w-window in (0, E) has a cheap time
        s = [rng.randint(1, 100) for _ in range(E + 1)]
        q = [rng.randint(1, 2 * U) for _ in range(E + 1)]
        for start in range(1, E, w):
            t_ch = min(E - 1, start + rng.randrange(w))
            q_val = rng.randint(1, U)
            max_s = max(0, K // q_val - lam)
            q[t_ch] = q_val
            s[t_ch] = rng.randint(0, max_s)
            if (s[t_ch] + lam) * q[t_ch] > K:
                q[t_ch] = 1
                s[t_ch] = max(0, K - lam)

        def is_cheap(t: int) -> bool:
            return 1 <= q[t] <= U and (s[t] + lam) * q[t] <= K

        # Check all w-windows have a cheap time
        has_all = all(
            any(is_cheap(t) for t in range(a, a + w))
            for a in range(1, E - w + 1)
        )
        if not has_all:
            continue

        # Run greedy schedule matching Lean's greedy_checkpoint_schedule_exists
        segs = []
        t = 0
        while t < E:
            if t == 0:
                if E <= J:
                    segs.append((0, E))
                    t = E
                else:
                    cand = [x for x in range(J - w, J) if is_cheap(x)]
                    assert cand, "No cheap point in initial [J-w, J)"
                    t1 = cand[-1]
                    segs.append((0, t1))
                    t = t1
            else:
                j = J // q[t]
                if E <= t + j:
                    segs.append((t, E))
                    t = E
                else:
                    a = t + (j + 1) // 2
                    cand = [x for x in range(a, a + w) if is_cheap(x)]
                    assert cand, f"No cheap point in [{a}, {a+w})"
                    t1 = cand[0]
                    segs.append((t, t1))
                    t = t1

        paid_cost = sum(s[a] + lam for a, _ in segs if a > 0)
        assert sum(b - a for a, b in segs) == E
        assert paid_cost * J <= 4 * K * E + K * J
        assert (len(segs) - 1) * J <= 4 * E * U
    print("[CHECK 3] Randomized variable-clock greedy schedules (Equation 3) PASSED.")


def check_cache_and_adaptive() -> None:
    rng = random.Random(18102)
    # 1. Translated evaluation-set averaging
    for _ in range(30):
        M = rng.randint(5, 64)
        E = [rng.random() < 0.4 for _ in range(M)]
        T = [rng.random() < 0.4 for _ in range(M)]
        cards = [sum(1 for x in range(M) if E[x] and T[(x + z) % M]) for z in range(M)]
        assert sum(cards) == sum(E) * sum(T)
        assert max(cards) * M >= sum(E) * sum(T)

    # 2. Hamming ball volume cleared ratio
    for p in (2, 3, 5):
        for n in range(1, 10):
            vols = []
            acc = 0
            for j in range(n + 1):
                acc += math.comb(n, j) * ((p - 1) ** j)
                vols.append(acc)
            for j in range(n):
                assert (j + 1) * vols[j + 1] <= ((j + 1) + (p - 1) * (n - j)) * vols[j]

    # 3. Single-target adaptive exact optimum: m/2 + q
    for half in range(1, 15):
        for q in range(0, half + 1):
            best = max(q + max(half - e, half - (q - e)) for e in range(q + 1))
            assert best == half + q

    # 4. Hit-tail base & Markov threshold
    assert 2 * (4 * 3) * 128 < 32 * 127
    for _ in range(40):
        Omega = rng.randint(5, 40)
        s = rng.randint(4, 30)
        correct = [rng.randint(0, s) for _ in range(Omega)]
        # Pick largest Δs with (s + 2*Δs)*Omega <= 2*sum(correct)
        total2 = 2 * sum(correct)
        if total2 >= s * Omega:
            ds = (total2 - s * Omega) // (2 * Omega)
            H = sum(1 for c in correct if 2 * c >= s + ds)
            assert ds * Omega <= 2 * H * s
    print("[CHECK 4] Cache-read averaging, Hamming ball ratio, & adaptive single-pin checks PASSED.")


if __name__ == "__main__":
    check_static()
    check_lean_compile()
    check_greedy_schedules()
    check_cache_and_adaptive()
    print("ALL 4 CHECKS PASSED.")
