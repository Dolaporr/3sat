"""Check dense SAT projections, affine certificates and the quotient-row tree."""
from itertools import product

from compiled_horn_receipt_audit import Circuit, exact_sat


def parity(x):
    return x.bit_count() & 1


def basis(values):
    pivots = {}
    for value in values:
        while value and value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return tuple(pivots.values())


def rows(a, d):
    return [(a >> (i*d)) & ((1 << d)-1) for i in range(d)]


def kernel(a, d):
    return [z for z in range(1, 1 << d) if all(not parity(row & z) for row in rows(a, d))]


def quotient_algorithm(a, d):
    """Evaluate each queried linear form directly on the unknown next row."""
    span = {0}
    questions = 0
    for row in rows(a, d):
        dual = basis(z for z in range(1 << d) if all(not parity(z & v) for v in span))
        observations = tuple(parity(row & z) for z in dual)
        questions += len(dual)
        if not any(observations):
            return True, questions
        representative = next(v for v in range(1 << d)
                              if tuple(parity(v & z) for z in dual) == observations)
        span |= {old ^ representative for old in span}
    return False, questions


def largest_flat_dim(allowed, width):
    """Enumerate only subspaces through zero wholly contained in `allowed`."""
    def grow(points, pivots, next_pivot):
        largest = len(points).bit_length() - 1
        for p in range(next_pivot, width):
            for v in range(1 << p, 2 << p):
                if v & pivots or v not in allowed:
                    continue
                extra = tuple(v ^ x for x in points)
                if all(x in allowed for x in extra):
                    largest = max(largest, grow(points + extra, pivots | (1 << p), p+1))
        return largest
    return grow((0,), 0, 0)


def outer(a, z, d):
    return sum(z << (d*i) for i in range(d) if a >> i & 1)


def rank_one_cost(witnesses, d):
    choices = [[outer(a, z, d) for a in range(1 << d) if parity(a & z)] for z in witnesses]
    return min(len(basis(values)) for values in product(*choices))


def proper(d, a, gated):
    net = Circuit(True)
    z = [net.fresh() for _ in range(d)]
    # The small fixtures use two-bit blocks so at least one full block has a composite mask.
    width = 2
    blocks = [z[start:start+width] for start in range(0, d, width)]
    flag_names = []
    def emit_xor(left, right, out):
        for p, q in product(range(2), repeat=2):
            net.add(-left if p else left, -right if q else right, out if p ^ q else -out)
    for j, block in enumerate(blocks):
        flags = [int(f'7{j}{mask:0{len(block)}b}') for mask in range(1 << len(block))]
        flag_names.append(flags)
        net.add(-flags[0])
        for mask in range(1, len(flags)):
            bit = (mask & -mask).bit_length() - 1
            emit_xor(flags[mask ^ (1 << bit)], block[bit], flags[mask])
    for row in rows(a, d):
        acc = -net.one
        for j, (block, flags) in enumerate(zip(blocks, flag_names)):
            new = net.fresh()
            emit_xor(acc, flags[row >> (j*width) & (len(flags)-1)], new)
            acc = new
        net.add(-acc)
    nonzero = z[0]
    for other in z[1:]:
        nonzero = net.either(nonzero, other)
    net.add(nonzero)
    if gated:
        # The coupled predicate is z_1=0 or z_2=1. At d=1 the second term is false.
        net.add(-z[0], z[1] if d > 1 else -net.one)
    net.count = max(net.count, max(map(max, flag_names)))
    return net.bytes()


def sampler_audit(d):
    from collections import Counter
    sizes = Counter()
    seen = set()
    for b in range(1 << (d*(d-1))):
        components = [(b >> (i*(d-1))) & ((1 << (d-1))-1) for i in range(d)]
        full = len(basis(components)) == d-1
        for u in range(1 << (d-1)):
            a = sum(((row << 1) | parity(u & row)) << (d*i) for i,row in enumerate(components))
            valid = kernel(a,d)
            if full:
                assert valid == [2*u+1] and a not in seen
                seen.add(a)
            else:
                assert any(not (v & 1) for v in valid)
            sizes[full] += 1
    expected = {a for a in range(1 << (d*d)) if len(vs := kernel(a,d)) == 1 and vs[0] & 1}
    assert seen == expected and sizes[True] > sizes[False]


def check_dimension(d):
    verdicts = []
    timings = {True: [], False: []}
    translated = {}
    for gated in (False, True):
        base = proper(d, 0, gated)
        changes = [bytes(a ^ b for a, b in zip(base, proper(d, 1 << i, gated)))
                   for i in range(d*d)]
        sites = [{j for j, byte in enumerate(diff) if byte} for diff in changes]
        assert all(len(s)==4 for s in sites) and len(set.union(*sites)) == 4*d*d
        assert all(set(diff) <= {0, 1} for diff in changes)
        for a in range(1 << (d*d)):
            raw = proper(d, a, gated)
            predicted = bytearray(base)
            for i, locations in enumerate(sites):
                if a >> i & 1:
                    for j in locations:
                        predicted[j] ^= 1
            assert raw == predicted
            ker = kernel(a, d)
            expected = any(not gated or not (z & 1) or z & 2 for z in ker)
            assert exact_sat(raw) == expected
            if not gated:
                verdicts.append(expected)
                label, used = quotient_algorithm(a, d)
                assert label == expected
                timings[label].append(used)
                rank = len(basis(rows(a, d)))
                translated.setdefault(rank, a)
    assert all(max(counts)==d*(d+1)//2 for counts in timings.values())
    for rank, center in translated.items():
        allowed = {x ^ center for x, flag in enumerate(verdicts) if flag == verdicts[center]}
        measured = d*d - largest_flat_dim(allowed, d*d)
        assert measured == (d*(d+1)//2 if rank == d else d)
    identity = sum(1 << ((d+1)*i) for i in range(d))
    for mask in range(1 << ((1 << d)-1)):
        witness = [z for z in range(1, 1 << d) if mask >> (z-1) & 1]
        cost = rank_one_cost(witness, d)
        hyperplane = any(all(parity(a & z) for z in witness) for a in range(1 << d))
        assert cost >= len(basis(witness))
        assert (cost == len(basis(witness))) == hyperplane
        if d <= 2:
            allowed = {x ^ identity for x in range(1 << (d*d)) if set(kernel(x,d)).isdisjoint(witness)}
            assert cost == d*d - largest_flat_dim(allowed,d*d)
    print(f'd={d}: {2*len(verdicts)} parsed files, affine digit cubes and {len(translated)} rank orbits; '
          f'{1 << ((1 << d)-1)} witness sets checked.')


if __name__ == '__main__':
    for dimension in range(1, 4):
        sampler_audit(dimension)
        check_dimension(dimension)
