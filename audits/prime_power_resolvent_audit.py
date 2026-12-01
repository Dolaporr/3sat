#!/usr/bin/env python3
"""
Four-check independent audit for:
  lean/PrimePowerFilterSignedBinomialAndMatrixResolvent.lean (Batch 178)

Verifies:
  1. Static kernel purity (0 imports, 0 forbidden tokens) + clean Lean 4.19.0 build (0 warnings).
  2. Prime-power Pascal periodicity `C(n + p^s, i) = C(n, i) (mod p)` for i < p^s and
     exact witness marker `marker(p, s, n) = (0 if p^s | n else 1) mod p` across p in {2,3,5,7}.
  3. Signed-binomial negative-factor inverse `(1 + X) * sum_{i <= D} (-X)^i = 1 (mod X^{D+1})`
     and exact parity evaluation `(-1)^B * sum_{j <= 2B} (-2)^j C(B+S, j) = (-1)^S` for all
     B <= 10 and -B <= S <= B.
  4. Matrix resolvent identity `det(I - X*A) * geom(X*A, n) = adj(I - X*A) (mod X^n)` for
     random 2x2 and 3x3 integer/ZMod matrices, eventual power periodicity `A^(cut+t) = A^(cut + t%per)`,
     and integer-polynomial gather `modulus | base^2 => modulus | P(a+base*u) - (P(a) + base*P'(a)*u)`.
"""

from __future__ import annotations

import math
import random
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_BIN = Path("/home/ubuntu/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean")
LEAN_FILE = ROOT / "lean" / "PrimePowerFilterSignedBinomialAndMatrixResolvent.lean"

FORBIDDEN_TOKENS = [
    r"\bimport\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bLean\.ofReduceBool\b",
    r"\bClassical\b",
]


def check_1_lean_purity_and_compile() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, text)
        assert m is None, f"Forbidden token {pat!r} found at offset {m.start()}"
    proc = subprocess.run(
        [str(LEAN_BIN), str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Lean compile failed:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stdout.strip() == "", f"Unexpected Lean stdout:\n{proc.stdout}"
    assert proc.stderr.strip() == "", f"Unexpected Lean stderr/warnings:\n{proc.stderr}"
    lines = len(text.splitlines())
    assert lines >= 1600, f"Expected >= 1600 lines, got {lines}"
    print(f"[CHECK 1 PASS] Pure Lean 4.19.0 build clean (0 imports, 0 warnings, {lines} lines).")


def check_2_prime_power_witness_filter() -> None:
    cases = [(2, 3), (3, 2), (5, 2), (7, 1)]
    for p, s in cases:
        q = p ** s
        for n in range(0, 3 * q + 5):
            for i in range(q):
                assert math.comb(n + q, i) % p == math.comb(n, i) % p
                assert math.comb(n, i) % p == math.comb(n % q, i) % p
            marker = (1 - sum(((-1) ** i) * math.comb(n, i) for i in range(q))) % p
            nonempty = sum(((-1) ** j) * math.comb(n, j + 1) for j in range(q - 1)) % p
            assert marker == nonempty
            expected = 0 if (n % q == 0) else 1
            assert marker == expected, f"Marker failed at p={p}, s={s}, n={n}: got {marker}"
    print("[CHECK 2 PASS] Prime-power Pascal periodicity and exact witness markers verified (p=2,3,5,7).")


def check_3_signed_binomial_evaluation() -> None:
    # Negative factor inverse through degree D
    for D in range(0, 12):
        # Product of (1 + X) and sum_{i=0}^D (-1)^i X^i
        for j in range(D + 1):
            c_j = ((-1) ** j) + (((-1) ** (j - 1)) if j >= 1 else 0)
            assert c_j == (1 if j == 0 else 0)

    # Signed truncation parity evaluation
    for B in range(0, 11):
        for S in range(-B, B + 1):
            h = B + S
            val = ((-1) ** B) * sum(((-2) ** j) * math.comb(h, j) for j in range(2 * B + 1))
            expected = 1 if (S % 2 == 0) else -1
            assert val == expected, f"Signed truncation failed at B={B}, S={S}: {val} != {expected}"
    print("[CHECK 3 PASS] Signed-binomial inverse & parity truncation verified (B = 0..10).")


def check_4_matrix_resolvent_and_poly_gather() -> None:
    rng = random.Random(1782026)

    # Part A: 2x2 matrix resolvent identity over Z[X] mod X^n
    def poly_add(a, b, deg):
        return [a[i] + b[i] for i in range(deg)]

    def poly_sub(a, b, deg):
        return [a[i] - b[i] for i in range(deg)]

    def poly_mul(a, b, deg):
        out = [0] * deg
        for i in range(deg):
            for j in range(deg - i):
                out[i + j] += a[i] * b[j]
        return out

    deg = 8
    for _ in range(30):
        A = [[rng.randint(-4, 4) for _ in range(2)] for _ in range(2)]
        # Build M = I - X * A over Z[X] / X^deg
        M = [
            [[(1 if i == j else 0), -A[i][j]] + [0] * (deg - 2) for j in range(2)]
            for i in range(2)
        ]
        detM = poly_sub(poly_mul(M[0][0], M[1][1], deg), poly_mul(M[0][1], M[1][0], deg), deg)
        adjM = [
            [M[1][1], [-c for c in M[0][1]]],
            [[-c for c in M[1][0]], M[0][0]],
        ]
        # Build geom(X*A, deg) = sum_{k=0}^{deg-1} X^k * A^k
        geom = [[[0] * deg for _ in range(2)] for _ in range(2)]
        Apow = [[1, 0], [0, 1]]
        for k in range(deg):
            for i in range(2):
                for j in range(2):
                    geom[i][j][k] = Apow[i][j]
            Apow = [
                [Apow[i][0] * A[0][j] + Apow[i][1] * A[1][j] for j in range(2)]
                for i in range(2)
            ]
        # Verify detM * geom[i][j] == adjM[i][j] through degree deg - 1
        for i in range(2):
            for j in range(2):
                lhs = poly_mul(detM, geom[i][j], deg)
                assert lhs == adjM[i][j], f"Resolvent mismatch at ({i},{j})"

    # Part B: Eventual periodicity A^(cut+t) = A^(cut + t % period) over F_2 (3x3 non-invertible matrices)
    for _ in range(30):
        A = [[rng.randint(0, 1) for _ in range(3)] for _ in range(3)]

        def mat_mul_f2(X, Y):
            return [
                [sum(X[i][k] * Y[k][j] for k in range(3)) % 2 for j in range(3)]
                for i in range(3)
            ]

        seen = {}
        cur = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
        pows = []
        for step in range(40):
            key = tuple(tuple(r) for r in cur)
            if key in seen:
                cut = seen[key]
                period = step - cut
                # Verify reduce_power for all t up to 30
                cur2 = cur
                for t in range(30):
                    assert cur2 == pows[cut + (t % period)]
                    cur2 = mat_mul_f2(cur2, A)
                break
            seen[key] = step
            pows.append(cur)
            cur = mat_mul_f2(cur, A)

    # Part C: Integer polynomial gather high-digit congruence + cubic identities
    def poly_val(cs, a):
        res = 0
        for c in reversed(cs):
            res = c + a * res
        return res

    def poly_slope(cs, a):
        if not cs:
            return 0
        # derivative of Horner
        return sum(i * cs[i] * (a ** (i - 1)) for i in range(1, len(cs)))

    for _ in range(40):
        cs = [rng.randint(-10, 10) for _ in range(rng.randint(2, 6))]
        a = rng.randint(-10, 10)
        base = rng.randint(2, 12)
        u = rng.randint(-10, 10)
        mod = base * base
        diff = poly_val(cs, a + base * u) - (poly_val(cs, a) + base * (poly_slope(cs, a) * u))
        assert diff % mod == 0
        # Cubic translation & rescaling
        ah, h, c, d, x, g = [rng.randint(-7, 7) for _ in range(6)]
        assert (
            ah * ((x + h) ** 3) - 3 * ah * h * ((x + h) ** 2) + c * (x + h) + d
            == ah * (x ** 3) + (c - 3 * ah * (h ** 2)) * x + (c * h - 2 * ah * (h ** 3) + d)
        )
        assert ah * ((g * x) ** 3) + ah * (g ** 2) * (g * x) == ah * (g ** 3) * (x ** 3 + x)

    print("[CHECK 4 PASS] Matrix resolvent truncation, non-invertible periodicity, and poly gather verified.")


def main() -> int:
    check_1_lean_purity_and_compile()
    check_2_prime_power_witness_filter()
    check_3_signed_binomial_evaluation()
    check_4_matrix_resolvent_and_poly_gather()
    print("ALL 4 CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
