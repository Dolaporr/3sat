"""Exercise the native pinned decoder on word-aligned proper ASCII 3-CNFs."""

import argparse
from functools import lru_cache, reduce
from itertools import permutations, product
from operator import xor
from random import Random
import subprocess


PINS = tuple(range(100, 164))
DATA = tuple(range(164, 230))
M = len(PINS) + 1
STRIDE = 16
FIRST = 10 * STRIDE
BLOCK = (len(PINS) + len(DATA) + 4 * M) * STRIDE


def encoded(code, width):
    return int.from_bytes(str(code).encode().ljust(width, b" "), "little")


def render(blocks, width):
    size = len(blocks)
    prefix = 10 ** len(str(size))
    state = 1000 * (prefix + size + 1)
    rows = []

    def row(text):
        span = STRIDE * width
        assert len(text) < span
        rows.append(text.ljust(span - 1, b" ") + b"\n")

    def fixed(lits):
        row((" ".join(map(str, lits)) + " 0").encode())

    row(f"p cnf {state + size * M} {9 + size * (BLOCK // STRIDE)}".encode())
    for a in list(product((False, True), repeat=3))[1:]:
        fixed(tuple(-j if value else j for j, value in enumerate(a, 1)))
    fixed((-state, 1, 2))
    fixed((state + size * M, 1, 2))

    for b, (sequence, bits) in enumerate(blocks):
        block_prefix = str(prefix + b)
        assert len(bits) == len(PINS) + len(DATA)
        assert len(sequence) == M and set(sequence) >= set(PINS)
        for code, truth in zip(PINS + DATA, bits):
            sign = b"\r" if truth else b"-"
            row(sign + f"{block_prefix}{code} 1 2 0".encode())
        for i, code in enumerate(sequence):
            previous = state + b * M + i
            following = previous + 1
            for p, value, q in product((False, True), repeat=3):
                if p ^ value == q:
                    continue
                stem = (("-" if value else "") + block_prefix).encode()
                assert len(stem) <= 4 * width
                right = f"{-previous if p else previous} {-following if q else following} 0"
                row(stem.rjust(4 * width, b" ") + str(code).encode().ljust(width) +
                    right.encode())
    return b"".join(rows)


def sample_blocks(size, rng):
    blocks = []
    for _ in range(size):
        seq = list(PINS) + [rng.choice(DATA)]
        rng.shuffle(seq)
        bits = [False] * len(PINS) + [bool(rng.randrange(2)) for _ in DATA]
        blocks.append((seq, bits))
    return blocks


def decode(blob, size, width):
    def load(index):
        offset = width * index
        return int.from_bytes(blob[offset:offset + width], "little")

    catalog = sorted((encoded(c, width) & 0xffffff, c) for c in DATA)
    known = reduce(xor, (encoded(c, width) for c in PINS))
    assert known < (1 << 24)
    parity = False
    clock = 0
    for b in range(size):
        base = FIRST + b * BLOCK
        gathered = [load(base + (len(PINS) + len(DATA) + 4 * i) * STRIDE + 4)
                    for i in range(M)]
        key = (reduce(xor, gathered) ^ known) & 0xffffff
        lo, hi, comparisons = 0, len(DATA), 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if key < catalog[mid][0]:
                hi = mid
            else:
                lo = mid
            comparisons += 1
        assert catalog[lo][0] == key
        address = base + (catalog[lo][1] - PINS[0]) * STRIDE
        parity ^= (load(address) & 255) == 13
        # 65 address adds + 65 loads + 64 XORs, two operations on key,
        # decoder compares, address/load/mask/branch, increment/loop test.
        clock += 3 * M - 1 + 2 + comparisons + 4 + 2
    return parity, clock


def clauses(blob):
    rows = []
    for line in blob.decode("ascii").splitlines():
        if line.strip() and not line.startswith("p"):
            *lits, end = map(int, line.split())
            assert end == 0 and len(lits) == len(set(map(abs, lits))) == 3
            rows.append(tuple(lits))
    assert len(rows) == int(blob.split(b"\n", 1)[0].split()[3])
    return rows


def check_external(blob, answer, minisat):
    if minisat:
        result = subprocess.run([minisat, "-verb=0"], input=blob, capture_output=True)
        assert result.returncode == (10 if answer else 20), result.stderr


def small_query_game(k, lifted):
    """Exact unrestricted word-query depth, allowing distinct choices in every branch."""
    pins, pool = tuple(range(k)), tuple(range(k, 2*k + 2))
    rows, labels = [], []
    for d in pool:
        for seq in permutations((*pins, d)):
            for data in product((0, 1), repeat=len(pool)):
                for aux in product((0, 1), repeat=k) if lifted else [(0,) * k]:
                    rows.append(seq + data + aux)
                    labels.append(reduce(xor, aux, data[d-k]))
    partitions = []
    for column in zip(*rows):
        groups = {}
        for idx, reply in enumerate(column):
            groups[reply] = groups.get(reply, 0) | (1 << idx)
        if len(groups) > 1:
            partitions.append(tuple(groups.values()))
    ones = sum(bit << i for i, bit in enumerate(labels))

    @lru_cache(None)
    def wins(live, depth):
        if live & ones in (0, live):
            return True
        if depth == 0:
            return False
        return any(all(child != live and wins(child, depth - 1)
                       for group in query if (child := group & live))
                   for query in partitions)

    all_rows = (1 << len(rows)) - 1
    wanted = k + 2 + (k if lifted else 0)
    assert not wins(all_rows, wanted - 1) and wins(all_rows, wanted)
    return wanted


def main(minisat=None):
    rng = Random(20261129)
    files = edges = 0
    for size in (1, 2):
        width = 4
        blocks = sample_blocks(size, rng)
        blob = render(blocks, width)
        assert len(blob) == (FIRST + size * BLOCK) * width
        assert 2 ** 16 < len(blob) * 8 + 2 <= 2 ** 32
        rows = clauses(blob)
        assert len(set(frozenset(row) for row in rows)) == len(rows)
        target = reduce(xor, (bits[next(c for c in seq if c in DATA) - PINS[0]]
                              for seq, bits in blocks))
        assert decode(blob, size, width)[0] == target
        assert decode(blob, size, width)[1] <= 209 * size
        check_external(blob, target, minisat)
        files += 1
        for b, (_, bits) in enumerate(blocks):
            for j in range(len(PINS)):
                bits[j] = True
                changed = render(blocks, width)
                bits[j] = False
                pos = width * (FIRST + b * BLOCK + j * STRIDE)
                assert changed == blob[:pos] + bytes((blob[pos] ^ 32,)) + blob[pos + 1:]
                assert len(clauses(changed)) == len(rows)
                check_external(changed, not target, minisat)
                files += 1
                edges += 1
        for _ in range(4):
            parity = target
            for _, bits in blocks:
                bits[:len(PINS)] = [bool(rng.randrange(2)) for _ in PINS]
                parity ^= reduce(xor, bits[:len(PINS)])
            mixed = render(blocks, width)
            assert len(clauses(mixed)) == len(rows)
            check_external(mixed, parity, minisat)
            files += 1
        print(f"{size} blocks, {len(blob)} bytes, {len(rows)} proper clauses, "
              f"{decode(blob, size, width)[1]} uniform decoder instructions plus setup")
    print(f"{files} files, {edges} independent single-bit physical neighbors, MiniSat {bool(minisat)}")
    print("exact pinned/lifted free-query depths for one and two pins:",
          [(small_query_game(k, False), small_query_game(k, True)) for k in (1, 2)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--minisat")
    main(parser.parse_args().minisat)
