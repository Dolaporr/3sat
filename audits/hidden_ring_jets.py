"""Find generator-based ring isomorphisms and check finite differences on a dense matrix family."""

from itertools import combinations, product
from random import Random


def ring_isomorphisms(mixed):
    def add(x, y):
        return (x+y) % 8 if mixed else x ^ y

    def mul(x, y):
        if mixed:
            return (x*y) % 8
        return (sum_over_xor(x << i for i in range(3) if (y >> i) & 1)) & 7

    labels = list(range(8))
    Random(1287 if mixed else 5172).shuffle(labels)
    inv = [labels.index(x) for x in range(8)]
    def hidden_add(x, y):
        return labels[add(inv[x], inv[y])]

    def hidden_mul(x, y):
        return labels[mul(inv[x], inv[y])]

    found = []
    for generators in product(range(8), repeat=1 if mixed else 3):
        forward = [labels[0]]
        if mixed:
            for _ in range(7):
                forward.append(hidden_add(forward[-1], generators[0]))
        else:
            for g in generators:
                forward += [hidden_add(x, g) for x in forward]
        if len(set(forward)) != 8 or forward[1] != labels[1]:
            continue
        if all(forward[add(x,y)] == hidden_add(forward[x],forward[y]) and
               forward[mul(x,y)] == hidden_mul(forward[x],forward[y])
               for x, y in product(range(8), repeat=2)):
            found.append(forward)
    assert labels in found
    assert len(found) == (1 if mixed else 2)
    return len(found)


def sum_over_xor(items):
    value = 0
    for item in items:
        value ^= item
    return value


def zero_product(bits):
    for i, j in product(range(2), repeat=2):
        if sum_over_xor(((bits >> (2*i+k)) & (bits >> (4+2*k+j)) & 1) for k in range(2)):
            return False
    return True


def robust_dense_verdict(s):
    repeat = 2*s+1
    block_mask = (1 << repeat)-1
    count = 0
    for bits in range(256):
        source = sum(block_mask << (i*repeat) for i in range(8) if (bits >> i) & 1)
        expected = zero_product(bits)
        for size in range(s+1):
            for changed in combinations(range(8*repeat), size):
                damaged = source ^ sum(1 << i for i in changed)
                decoded = sum(1 << i for i in range(8)
                              if ((damaged >> (repeat*i)) & block_mask).bit_count() > s)
                assert zero_product(decoded) == expected
                count += 1
    return count


if __name__ == '__main__':
    print('isomorphisms after nonlinear relabeling, Z/8 and F₂[t]/t³:',
          ring_isomorphisms(True), ring_isomorphisms(False))
    print('complete 2-by-2 binary zero-product verdict checks after at most 1 or 2 edits:',
          robust_dense_verdict(1), robust_dense_verdict(2))
