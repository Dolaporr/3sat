"""Check affine selectors and the second-bit reduction for a live accumulator."""

from itertools import product


def xor_all(items):
    total = 0
    for item in items:
        total ^= item
    return total


def dot(a, b):
    return (a & b).bit_count() % 2


def selector_check(s):
    # Eliminated coordinates are the zero and unit vector selectors.
    basis_indices = {0, *(1 << i for i in range(s))}
    free = [i for i in range(1 << s) if i not in basis_indices]
    checked = 0
    for y in range(1 << s):
        for bits in range(1 << len(free)):
            active = [v for j, v in enumerate(free) if bits >> j & 1]
            missing = y ^ xor_all(active)
            active.extend(1 << i for i in range(s) if missing >> i & 1)
            if len(active) % 2 == 0:
                active.append(0)
            assert xor_all(active) == y and len(active) % 2 == 1
            for x, z in product(range(1 << s), range(2)):
                accepted = all(z == dot(x, v) for v in active)
                if accepted:
                    assert z == dot(x, y)
                if len(active) == 1:
                    assert (z == dot(x, y)) == accepted
                checked += 1
    return checked


def second_bit(x):
    return (x.bit_count() >> 1) & 1


def polar(a, b):
    return second_bit(a ^ b) ^ second_bit(a) ^ second_bit(b)


def symplectic(n):
    unused = [1 << i for i in range(n)]
    pairs = []
    while unused:
        first = unused.pop()
        partner = next((x for x in unused if polar(first, x)), None)
        if partner is None:
            assert not unused, "Expected at most one radical coordinate"
            return pairs, [first]
        unused.remove(partner)
        for i, x in enumerate(unused):
            unused[i] = x ^ (first if polar(partner, x) else 0) ^ (
                partner if polar(first, x) else 0)
        pairs.append((first, partner))
    return pairs, []


def accumulator_check(n):
    pairs, radical = symplectic(n)
    assert len(pairs) == n // 2 and len(radical) == n % 2
    basis = [x for pair in pairs for x in pair] + radical
    visited = set()
    for z in range(1 << n):
        active = [v for j, v in enumerate(basis) if z >> j & 1]
        raw = xor_all(active)
        visited.add(raw)
        correction = xor_all(second_bit(v) for v in active)
        canonical = sum((z >> (2*j) & 3) == 3 for j in range(len(pairs))) & 1
        assert second_bit(raw) == correction ^ canonical
        if n <= 6:
            for high in range(1 << n):
                acc = 0
                for j in range(n):
                    acc = (acc + (raw >> j & 1) + 2 * (high >> j & 1)) % 4
                assert acc >> 1 == canonical ^ correction ^ (high.bit_count() & 1)
                assert acc & 1 == (raw.bit_count() & 1)
    assert len(visited) == 1 << n


def subspaces(n):
    found = {frozenset((0,))}
    for bitset in range(1, 1 << n):
        for space in list(found):
            found.add(frozenset(space | {x ^ bitset for x in space}))
    return found


def geometry(s):
    spaces = subspaces(2 * s)
    ip = lambda x: dot(x & ((1 << s) - 1), x >> s)
    tested = 0
    for V in spaces:
        isotropic = all(ip(e) ^ ip(f) ^ ip(e ^ f) == 0 for e in V for f in V)
        planes = [H for H in spaces if H <= V and 2 * len(H) >= len(V)]
        possible = all(any(all((ip(x) ^ dot(a, x)) == 0 for x in H) for H in planes)
                       for a in range(1 << (2*s)))
        assert possible == isotropic
        tested += 1
    return tested


if __name__ == "__main__":
    rows = sum(selector_check(s) for s in range(1, 5))
    flats = sum(geometry(s) for s in (1, 2))
    for n in range(2, 12):
        accumulator_check(n)
    print(f"{rows} selector/port evaluations and {flats} subspace tests passed")
    print("Symplectic equivalence checked at widths 2 through 11, full native sums through 6 terms")
