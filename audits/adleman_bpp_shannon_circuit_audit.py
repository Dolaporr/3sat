"""Independent pure-Python audit for Batch 121:
Adleman's Theorem (BPP <= P/poly) & Shannon's Exponential Circuit Lower Bound.
"""
import random


def eval_gate16(op, a, b):
    idx = (2 if a else 0) + (1 if b else 0)
    return bool((op >> idx) & 1)


def eval_circuit(n, gates, x):
    wires = [bool((x >> i) & 1) for i in range(n)]
    for op, w1, w2 in gates:
        wires.append(eval_gate16(op, wires[w1], wires[w2]))
    return wires[-1] if wires else False


def total_circuits_up_to(n, S):
    total = 1
    prod = 1
    for s in range(1, S + 1):
        prod *= 16 * (n + s - 1) * (n + s - 1)
        total += prod
    return total


def check_1_shannon_counting():
    # Exact check matching Lean's `sample_shannon_witnesses_verified`
    assert total_circuits_up_to(5, 2) == 230801
    assert total_circuits_up_to(5, 2) < (1 << (1 << 5))
    assert (2 + 1) * (16 * 7 * 7) ** 2 < (1 << (1 << 5))

    # Exhaustive check of ALL 1-gate circuits on n=3 inputs (total = 1 + 16*3*3 = 145 < 256)
    n = 3
    covered = set()
    # 0-gate circuit
    tt0 = sum((1 << x) for x in range(1 << n) if eval_circuit(n, [], x))
    covered.add(tt0)
    # All 144 1-gate circuits
    for op in range(16):
        for w1 in range(n):
            for w2 in range(n):
                tt = sum((1 << x) for x in range(1 << n) if eval_circuit(n, [(op, w1, w2)], x))
                covered.add(tt)
    assert len(covered) <= 145 < 256
    hard_tts = [tt for tt in range(256) if tt not in covered]
    assert len(hard_tts) >= 256 - 145
    # Verify 3-variable parity (tt = 0b10010110 = 150) is NOT computable by any 1-gate circuit!
    assert 0b10010110 in hard_tts

    # Verify asymptotic exponential regime for n = 8..16 with S = 2^n // (3*n)
    for n_big in range(8, 17):
        S_big = (1 << n_big) // (3 * n_big)
        assert n_big + S_big <= (1 << (n_big - 2))
        assert 2 * n_big * S_big + n_big < (1 << n_big)
        assert (S_big + 1) * (16 * (n_big + S_big) ** 2) ** S_big < (1 << (1 << n_big))
    print(
        f"[OK] Check 1: Shannon counting verified — n=3 exhaustive 1-gate circuits cover "
        f"{len(covered)}/256 functions ({len(hard_tts)} hard, incl. 3-PARITY); "
        f"n=5,S=2 exact count=230,801 < 2^32; exponential regime verified for n=8..16."
    )


def check_2_exact_moment_and_chernoff():
    # Verify exact pure-Nat moment identity: sum_{vec < R^k} 2^(err(vec)) == (R + e)^k
    # and pure-Nat Chernoff bound: badMaj * 9^m <= 8^m * R^(2m) whenever 3*e <= R
    rng = random.Random(12101)
    checked = 0
    for R in (3, 4, 5, 6):
        max_e = R // 3
        for e in range(max_e + 1):
            errs = set(rng.sample(range(R), e))
            for m in (1, 2, 3):
                k = 2 * m
                if R ** k > 20000:
                    continue
                moment_sum = 0
                bad_maj = 0
                for vec in range(R ** k):
                    tmp = vec
                    ec = 0
                    for _ in range(k):
                        if (tmp % R) in errs:
                            ec += 1
                        tmp //= R
                    moment_sum += 1 << ec
                    if ec >= m:
                        bad_maj += 1
                assert moment_sum == (R + e) ** k
                assert bad_maj * (9 ** m) <= (8 ** m) * (R ** k)
                checked += 1
    for n in range(25):
        m = 6 * n + 1
        assert (1 << n) * (8 ** m) < (9 ** m)
    print(
        f"[OK] Check 2: Pure-Nat exponential moment identity & Chernoff (8/9)^m bound "
        f"verified across {checked} exhaustive coin spaces + 2^n * 8^(6n+1) < 9^(6n+1) for n=0..24."
    )


def check_3_adleman_live_derandomization():
    # Live check of Lean's concrete BPP witness (n=2, R=3, advice=684 -> (0,0,1,1,2,2))
    def target(x):
        return x in (1, 2)

    def bpp_run(x, r):
        return (not target(x)) if r == x % 3 else target(x)

    # Confirm no single coin succeeds on all 4 inputs
    for r in range(3):
        assert any(bpp_run(x, r) != target(x) for x in range(4))
    # Confirm advice = 684 = (0,0,1,1,2,2)_3 succeeds on all 4 inputs under majRun(m=3)
    advice = 684
    coins = []
    tmp = advice
    for _ in range(6):
        coins.append(tmp % 3)
        tmp //= 3
    assert coins == [0, 0, 1, 1, 2, 2]
    for x in range(4):
        trues = sum(1 for r in coins if bpp_run(x, r))
        assert (trues > 3) == target(x)

    # Also test 50 random BPP machines on n=3 (8 inputs), R=6 coins (err <= 2/6 = 1/3)
    rng = random.Random(12102)
    solved = 0
    for _ in range(50):
        f = [rng.choice([False, True]) for _ in range(8)]
        table = []
        for x in range(8):
            bad_coins = set(rng.sample(range(6), 2))
            table.append([(not f[x]) if r in bad_coins else f[x] for r in range(6)])
        # Sample advice vectors of length 2*m = 10 (m=5) and find zero-error advice
        found = False
        for _attempt in range(200):
            vec = [rng.randrange(6) for _ in range(10)]
            if all((sum(1 for r in vec if table[x][r]) > 5) == f[x] for x in range(8)):
                found = True
                break
        assert found
        solved += 1
    print(
        f"[OK] Check 3: Live Adleman witness (advice=684 on n=2,R=3) + {solved}/50 random "
        f"n=3,R=6 BPP machines derandomized to ZERO error with a single advice vector."
    )


if __name__ == "__main__":
    check_1_shannon_counting()
    check_2_exact_moment_and_chernoff()
    check_3_adleman_live_derandomization()
    print("\nALL 3 CHECKS PASSED.")
