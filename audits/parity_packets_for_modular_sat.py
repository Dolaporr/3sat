"""Independent finite tests for low modular sums with parity side information."""

from itertools import combinations, product
from random import Random


def signed_weights(q):
    return [(x, y) for x in range(q) for y in range(q) if (x, y) != (0, 0)]


def good(records, indexes, q):
    parity = a = b = 0
    for i in indexes:
        tag, x, y = records[i]
        parity ^= tag
        a += x
        b += y
    return parity == 0 and (a % q != 0 or b % q != 0)


def find_packet(records, indexes, bound, q):
    for size in range(1, bound + 1):
        for packet in combinations(indexes, size):
            if good(records, packet, q):
                return packet
    return None


def check_terminal_triples(q):
    """Every antipodal terminal pattern of size five or six has a good triple."""
    weights = signed_weights(q)
    cases = 0
    for counts in product((1, 2), repeat=3):
        if sum(counts) < 5:
            continue
        for data in product(weights, repeat=3):
            direction = [((x,y),(-x,-y))[:n] for (x,y),n in zip(data, counts)]
            assert any(sum(v[0] for v in grouplow) % q or sum(v[1] for v in grouplow) % q
                       for grouplow in product(*direction))
            cases += 1
    return cases


def check_signed_axes(q, rank):
    """Enumerate all attainable integer sums and parity columns on the sharp lists."""
    rows = []
    axis_tags = (1 if rank >= 1 else 0, 2 if rank >= 2 else 0)
    for j, tag in enumerate(axis_tags):
        length = (2*q-1 if tag else q-1)
        for sign in (-1, 1):
            rows.extend([(tag, sign if j == 0 else 0, sign if j == 1 else 0)]*length)
    for j in range(2, rank):
        rows.extend([(1 << j, 1, 0), (1 << j, -1, 0)])
    predicted_size = (4*q-4, 6*q-4, 8*q-4)[min(2,rank)] + 2*max(rank-2,0)
    assert len(rows) == predicted_size
    states = {(0, 0, 0)}
    for t, a, b in rows:
        states |= {(c ^ t, x+a, y+b) for c, x, y in states}
    assert {(x, y) for t, x, y in states if t == 0 and x % q == y % q == 0} == {(0, 0)}
    extended = states | {(c ^ axis_tags[0], x+1, y) for c,x,y in states}
    assert any(c == 0 and x % q == y % q == 0 and (x % (q*q) or y % (q*q))
               for c, x, y in extended)


def check_packing(q, rng):
    weights = signed_weights(q)
    k = 4*q-3
    for _ in range(150):
        records = [(rng.randrange(4), *rng.choice(weights)) for _ in range(2*k+3)]
        pool = set(range(len(records)))
        bags = []
        for j in range(k):
            # k-1 packets from seven, then one from the last five or more.
            take, bound = (7, 2) if j < k-1 else (5, 3)
            packet = find_packet(records, sorted(pool)[:take], bound, q)
            assert packet is not None
            pool.difference_update(packet)
            bags.append(packet)
        assert len(set(i for b in bags for i in b)) == sum(map(len, bags))
        assert all(good(records, b, q) for b in bags)


def check_general_rank(rng):
    # Exhaust the supports of size at most r+1 on randomly sampled 2r+1 columns.
    q = 5
    weights = signed_weights(q)
    for r in range(6):
        for _ in range(200):
            records = [(rng.randrange(1 << r), *rng.choice(weights)) for _ in range(2*r+1)]
            assert find_packet(records, range(len(records)), r+1, q) is not None


if __name__ == '__main__':
    rng = Random(81375)
    cases = check_terminal_triples(5)
    for q in (5, 7):
        for rank in range(5):
            check_signed_axes(q, rank)
        check_packing(q, rng)
    check_general_rank(rng)
    print(f'{cases} terminal two-row configurations; signed-axis examples at ranks 0–4;'
          ' 300 sharp packings and 1200 general-rank samples passed.')
