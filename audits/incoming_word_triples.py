"""Word-field triples, untrusted incoming replies and the reflected-copy control."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, perm
from random import Random


def field_mul(x, y, modulus):
    q = 1 << (modulus.bit_length() - 1)
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        if x & q:
            x ^= modulus
        y >>= 1
    return out


def inspect_triples():
    rng = Random(431)
    tests = 0
    for q, modulus in ((4, 7), (8, 11)):
        mul = [[field_mul(x, y, modulus) for y in range(q)] for x in range(q)]
        slopes = [(u, v) for u, v in product(range(q), repeat=2)]
        xs = tuple(range(q))
        labels = (product(range(q), repeat=4) if q == 4 else
                  (tuple(rng.randrange(q) for _ in xs) for _ in range(600)))
        for ys in labels:
            distance = min(sum(ys[x] != (u ^ mul[v][x]) for x in xs) for u, v in slopes)
            remaining = set(xs)
            picked = 0
            for a, b, c in combinations(xs, 3):
                bad = mul[ys[b] ^ ys[a]][c ^ a] != mul[ys[c] ^ ys[a]][b ^ a]
                has_line = any(all(ys[x] == (u ^ mul[v][x]) for x in (a, b, c))
                               for u, v in slopes)
                assert bad == (not has_line)
                if bad and {a, b, c} <= remaining:
                    picked += 1
                    remaining.difference_update((a, b, c))
            assert any(all(ys[x] == (u ^ mul[v][x]) for x in remaining)
                       for u, v in slopes)
            assert picked <= distance <= 3 * picked
            tests += 1
    return tests


def replay_block(start, incoming):
    first, local = {}, {}

    def read(addr):
        if addr in local:
            return local[addr]
        return first.setdefault(addr, incoming[addr])

    v = read(start)
    if v == 0:
        local[start ^ 1] = 1
    else:
        local[start] = 0
    other = read(start ^ 1)
    return other ^ v, first, local


def inspect_charts():
    checks = 0
    words = tuple(product(range(2), repeat=2))
    for n in (2, 3, 4):
        for guesses in product(words, repeat=n):
            state = true_state = 0
            literal_mem = [0, 0]
            blocks, originals = [], []
            for row in guesses:
                state, reads, writes = replay_block(state, row)
                blocks.append((state, reads, writes))
                true_state, tr, tw = replay_block(true_state, literal_mem)
                originals.append((true_state, tr, tw))
                for addr, val in tw.items():
                    literal_mem[addr] = val
            bad = False
            for i, (_, reads, _) in enumerate(blocks):
                for addr, answer in reads.items():
                    for j in range(-1, i):
                        if any(addr in blocks[k][2] for k in range(j + 1, i)):
                            continue
                        if j == -1:
                            bad |= answer != 0
                        elif addr in blocks[j][2]:
                            bad |= blocks[j][2][addr] != answer
            assert (not bad) == (blocks == originals)
            checks += 1
    return checks


def inspect_reflected_queries():
    width, size = 5, 8
    q = 1 << width
    targets = tuple(size - 1 - a for a in range(size))
    choices = []
    for j in range(width + 1):
        for delta in range(q):
            fetched = tuple((((a >> j) << j) + delta) % q for a in range(size))
            assert sum(x == y for x, y in zip(fetched, targets)) <= 2
            choices.append(fetched)
    # Work with distinct probe maps. Include constant and wrapping maps.
    choices = sorted(set(choices))
    rng = Random(193)
    tested = 0
    for _ in range(700):
        probes = [rng.choice(choices), rng.choice(choices)]
        keep = set(range(size))
        for row, wanted in enumerate(targets):
            if any(p[row] == wanted for p in probes):
                keep.discard(row)
        graph = {i: set() for i in keep}
        for i in keep:
            for j in keep:
                if i != j and any(p[i] == targets[j] for p in probes):
                    graph[i].add(j)
                    graph[j].add(i)
        independent = []
        remaining = set(keep)
        while remaining:
            v = min(remaining, key=lambda i: len(graph[i] & remaining))
            independent.append(v)
            assert len(graph[v] & remaining) <= 4
            remaining.difference_update(graph[v] | {v})
        assert len(independent) * 5 >= size - 4
        hidden = {targets[i] for i in independent}
        assert all(p[i] not in hidden for p in probes for i in independent)
        # Fix all outside bits; every residual mismatch pattern on the
        # independent rows must occur exactly once as the hidden bits vary.
        observed = set()
        for bits in product(range(2), repeat=len(hidden)):
            filling = dict(zip(sorted(hidden), bits))
            mismatch = tuple(filling[targets[i]] ^ (i & 1) ^
                             (filling.get(probes[0][i], 0) | filling.get(probes[1][i], 0))
                             for i in independent)
            observed.add(mismatch)
        assert len(observed) == 2 ** len(independent)
        tested += 1
    return tested


def inspect_adaptive_parities():
    counted = 0
    for rows, probes in ((3, 0), (4, 1), (3, 2), (4, 2)):
        bits = rows * (probes + 1)
        for seed in range(6):
            histograms = {}
            for assignment in range(1 << bits):
                transcript = []
                for row in range(rows):
                    state = (row * (3 + seed) + seed) % bits
                    for step in range(probes):
                        address = (state + row + step * (seed + 1)) % bits
                        answer = (assignment >> address) & 1
                        transcript.append((address, answer))
                        state = (2 * state + 5 * answer + 1) % bits
                sampled = {addr for addr, _ in transcript}
                pattern = []
                for row in range(rows):
                    group = range(row * (probes + 1), (row + 1) * (probes + 1))
                    if not all(addr in sampled for addr in group):
                        parity = sum((assignment >> addr) & 1 for addr in group) % 2
                        pattern.append(parity)
                assert len(pattern) * (probes + 1) >= rows
                counts = histograms.setdefault(tuple(transcript), {})
                key = tuple(pattern)
                counts[key] = counts.get(key, 0) + 1
            for table in histograms.values():
                assert len(table) == 2 ** len(next(iter(table)))
                assert len(set(table.values())) == 1
                counted += 1
    return counted


def inspect_adaptive_permutations():
    tested = 0
    for size in range(4, 8):
        targets = tuple(range(3))
        probes = len(targets)
        for seed in range(3):
            hit_counts = Counter()
            transcript_counts = {}
            for pi in permutations(range(size)):
                logged, used = [], set()
                value = seed
                for step in range(probes):
                    address = (value + 2 * step + seed) % size
                    while address in used:
                        address = (address + 1) % size
                    value = pi[address]
                    logged.append((address, value))
                    used.add(address)
                images = {v for _, v in logged}
                missing = [y for y in targets if y not in images]
                hit_counts[len(targets) - len(missing)] += 1
                inverse = tuple(pi.index(y) for y in missing)
                counts = transcript_counts.setdefault(tuple(logged), Counter())
                counts[inverse] += 1
            for hits in range(probes + 1):
                probability_numerator = comb(len(targets), hits) * comb(size - len(targets), probes - hits)
                assert hit_counts[hits] * comb(size, probes) == factorial(size) * probability_numerator
            for histogram in transcript_counts.values():
                missing_count = len(next(iter(histogram)))
                assert len(histogram) == perm(size - probes, missing_count)
                assert len(set(histogram.values())) == 1
                tested += 1
    return tested


if __name__ == "__main__":
    print(f"{inspect_triples():,} exact field fits and disjoint triple packings")
    print(f"{inspect_charts():,} truthful or falsified cross-block charts")
    print(f"{inspect_reflected_queries():,} reflected-copy probe pairs checked")
    print(f"{inspect_adaptive_parities():,} adaptive transcripts with uniform missing parities")
    print(f"{inspect_adaptive_permutations():,} adaptive permutation transcripts with uniform missing inverses")
