"""Exact finite checks for a truncated-polynomial matrix verification test."""

from itertools import product


def mul(a, b, height):
    mask = (1 << height) - 1
    out = 0
    for i in range(height):
        if (b >> i) & 1:
            out ^= a << i
    return out & mask


def matmul(a, b, height):
    return tuple(mul(a[2*i], b[j], height) ^ mul(a[2*i+1], b[2+j], height)
                 for i in range(2) for j in range(2))


def mat_bits(mask):
    return tuple((mask >> i) & 1 for i in range(4))


def multiply_input(t, mat):
    return tuple(t * b for b in mat)


def jet_checker(a, b, c):
    actual = matmul(a, b, 3)
    err = [left ^ right for left, right in zip(c, actual)]
    # Invertible shear with a scalar depending on the inputs and the ambient t.
    err[2] ^= mul(3 ^ a[0] ^ b[1], err[3], 3)
    err[0] ^= mul(6 ^ a[1] ^ err[2], err[2], 3)
    err[1] ^= mul(1 ^ b[2] ^ err[0], err[0], 3)
    return tuple(err)


def graph_checks():
    zero = (0,) * 4
    triples = 0
    for a, b in product(map(mat_bits, range(16)), repeat=2):
        x, y = multiply_input(2, a), multiply_input(2, b)
        result = matmul(a, b, 1)
        assert jet_checker(x, zero, zero) == zero
        assert jet_checker(zero, y, zero) == zero
        mixed = jet_checker(x, y, zero)
        normal = jet_checker(zero, zero, multiply_input(4, result))
        assert mixed == normal
        for w in map(mat_bits, range(16)):
            accepts = jet_checker(x, y, multiply_input(4, w)) == zero
            assert accepts == (w == result)
            triples += 1
    return triples


def dual_numbers():
    for a, b in product(range(4), repeat=2):
        x, y = mul(a, a, 2), mul(b, b, 2)
        shadow = mul(x, b, 2) ^ mul(a, y, 2) ^ mul(x, y, 2)
        assert shadow == mul(a, b, 2)
    # The same polynomial already fails on t,t in the next jet ring.
    a = b = 2
    x, y = mul(a, a, 3), mul(b, b, 3)
    shadow = mul(x, b, 3) ^ mul(a, y, 3) ^ mul(x, y, 3)
    assert shadow == 0 and mul(a, b, 3) == 4


def affine_zero_sets():
    all_rows = set()
    for c in range(8):
        for linear in range(8):
            mask = 0
            for args in range(8):
                value = c ^ (4 * ((args & linear).bit_count() % 2))
                if value == 0:
                    mask |= 1 << args
            all_rows.add(mask)
    common = {255}
    for mask in all_rows:
        common.update([old & mask for old in common])
    graph = sum(1 << (x + 2*y + 4*(x*y)) for x, y in product(range(2), repeat=2))
    assert len(common) == 52 and graph not in common
    return len(common)


def idempotents_and_determinants():
    idem = [v for v in range(8) if mul(v, v, 3) == v]
    assert idem == [0, 1]
    for x in range(8):
        assert sum(b0 ^ (2*b1) ^ (4*b2) == x for b0, b1, b2 in product(idem, repeat=3)) == 1
    for e in map(mat_bits, range(16)):
        a, b, c, d = multiply_input(4, e)
        assert mul(a, d, 3) ^ mul(b, c, 3) == 0
        det = mul(1 ^ a, 1 ^ d, 3) ^ mul(b, c, 3)
        assert det == (1 ^ (4 * (e[0] ^ e[3])))


def zero_product_kernel(d):
    """Span simple tensors from sparse zero products, in the full tensor space."""
    basis = {}
    dimension = d * d

    def add_tensor(a, b):
        # a and b are lists of distinct occupied matrix entries.
        tensor = sum(1 << (i * dimension + j) for i in a for j in b)
        actual = 0
        for i in a:
            for j in b:
                if i % d == j // d:
                    actual ^= 1 << ((i // d) * d + j % d)
        assert actual == 0
        while tensor:
            pivot = tensor.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = tensor
                break
            tensor ^= basis[pivot]

    for left, right in product(range(dimension), repeat=2):
        if left % d != right // d:
            add_tensor([left], [right])
    for i, j in product(range(d), repeat=2):
        for k in range(1, d):
            add_tensor([i*d, i*d+k], [j, k*d+j])

    assert len(basis) == d**4 - d**2
    return len(basis)


def rank_one_syndromes(d):
    tested = 0
    for left, right in product(range(1, 1 << d), repeat=2):
        syndrome = 0
        for i, j in product(range(d), repeat=2):
            if (left >> i) & (right >> j) & 1:
                syndrome ^= 1 << (i+j)
        assert syndrome
        tested += 1
    return tested


if __name__ == '__main__':
    dual_numbers()
    idempotents_and_determinants()
    print('Matrix jet triples checked:', graph_checks())
    print('Affine zero sets on three socle bits:', affine_zero_sets())
    print('Zero-product kernel dimensions, d=2..4:', [zero_product_kernel(d) for d in (2, 3, 4)])
    print('Nonzero rank-one syndromes checked, d=5:', rank_one_syndromes(5))
