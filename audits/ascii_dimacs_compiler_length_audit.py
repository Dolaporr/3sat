"""Audit the exact ASCII decimal variable-spelling bit-length bound
M >= 8 * v * floor(log_10 v), the sharp constant
c* = 8 / (log_2(10) * log_2(4/3)) = 5.802464...,
and the single-cutoff descent parameters at clock t(g) = g * ceil(log_2(g+4))^A.
"""
import math
import random


def dec_digits(n):
    return len(str(n))


def token_bytes(j):
    return dec_digits(j) + 1  # decimal digits + mandatory trailing whitespace


def audit_decimal_spelling_bound():
    running = 0
    running_no_sep = 0
    min_slack_ratio = float("inf")
    for v in range(1, 50001):
        running += token_bytes(v)
        running_no_sep += dec_digits(v)
        k = int(math.floor(math.log10(v)))
        assert running >= v * k
        assert running_no_sep >= v * k - v
        if v >= 10:
            bits = 8 * running
            exact_leading = (8.0 / math.log2(10.0)) * v * math.log2(v)
            assert bits >= exact_leading
            min_slack_ratio = min(min_slack_ratio, bits / exact_leading)
    # Random strictly increasing positive variable sets: listBytes >= canonicalBytes(v)
    rng = random.Random(20261129)
    for trial in range(200):
        v = rng.randint(1, 500)
        xs = sorted(rng.sample(range(1, 50000), v))
        list_b = sum(token_bytes(x) for x in xs)
        canon_b = sum(token_bytes(j) for j in range(1, v + 1))
        assert list_b >= canon_b >= v * int(math.floor(math.log10(v)))
    return running, round(min_slack_ratio, 6)


def audit_sharp_constant_and_cutoff():
    c_star = 8.0 / (math.log2(10.0) * math.log2(4.0 / 3.0))
    # Exact integer inequalities formalized in Lean:
    assert 10 ** 59 < 2 ** 196
    assert 4 ** 106 < (3 ** 106) * (2 ** 44)
    assert 58 * 196 * 44 < 8 * 10 * 59 * 106
    assert 5.8 < c_star < 5.803

    # Verify that passing M <= 5.8 * (g+1) * log2(g+1) forces v / g below 1 / log2(4/3)
    # with uniform margin for large g, and clock ratio T/t -> 1.
    c0 = 5.8
    log2_4_3 = math.log2(4.0 / 3.0)
    max_guess_ratio = 0.0
    for exp in range(6, 16):
        g = 10 ** exp
        M_cap = c0 * (g + 1) * math.log2(g + 1)
        # Largest v satisfying 8 * v * floor(log10 v) <= M_cap
        lo, hi = 1, 10 * g
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if 8 * mid * int(math.floor(math.log10(mid))) <= M_cap:
                lo = mid
            else:
                hi = mid - 1
        v_max = lo
        # Even at g = 10^6, v_max * log2(4/3) / g must be < 1 (for large g, -> c0/c* = 0.999575)
        if exp >= 10:
            ratio = (v_max * log2_4_3) / g
            assert ratio < 0.9999
            max_guess_ratio = max(max_guess_ratio, ratio)
        # Check clock ratio T / t at A = 12
        A = 12
        t_g = g * (math.ceil(math.log2(g + 4)) ** A)
        T_g = (g + 1) * (math.ceil(math.log2(g + 5)) ** A)
        if exp >= 8:
            assert T_g / t_g < 1.0001
    return round(c_star, 6), round(max_guess_ratio, 6)


if __name__ == "__main__":
    tot_bytes, min_ratio = audit_decimal_spelling_bound()
    c_star, max_guess_ratio = audit_sharp_constant_and_cutoff()
    print(
        f"checked v=1..50000 and 200 random variable sets: canonicalBytes(50000)={tot_bytes}, "
        f"min bits/((8/log2 10) v log2 v)={min_ratio}"
    )
    print(
        f"sharp barrier constant c*={c_star}, max (v_max * log2(4/3))/g for g>=10^10={max_guess_ratio}"
    )
