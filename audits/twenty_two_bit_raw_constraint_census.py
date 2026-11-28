"""Check a single-file eight-step obstruction and fixed-address first gates at 22 bits."""
from itertools import combinations
from math import comb
import numpy as np

from adjacent_width_native_clock_audit import operation


SHAPE = (32, 32, 32, 32, 4)
TARGET = (6, 25, 19, 13, 0)


def bits(values):
    return int.from_bytes(np.packbits(values.ravel(), bitorder='little').tobytes(), 'little')


def truth():
    a, b, c, d, e = np.ogrid[:32, :32, :32, :32, :4]
    file = a | (b << 5) | (c << 10) | (d << 15) | (e << 20)
    positive = file & 2047
    negative = file >> 11
    accepted = ((positive & negative) == 0) & (negative != 2047)
    pairs = (((a & (c >> 1)) == 0) & ((a >> 4 & d & 1) == 0)
             & ((b & (d >> 1)) == 0) & ((b >> 4 & e & 1) == 0)
             & ((c & (e >> 1) & 1) == 0))
    assert np.array_equal(accepted, pairs & ~((c >> 1 == 15) & (d == 31) & (e == 3)))
    return accepted


def single_file(accepted):
    for pivotal in (TARGET, (1, 1, 1, 1, 1)):
        assert accepted[pivotal]
        for address in range(5):
            fiber = pivotal[:address] + (slice(None),) + pivotal[address+1:]
            assert not np.all(accepted[fiber])

    wrong = ~accepted[..., 0]
    coord = np.ogrid[:32, :32, :32, :32]
    masks = {bits(wrong & (coord[i] == TARGET[i])) for i in range(4)}
    for i, j in combinations(range(4), 2):
        for left, right in ((i, j), (j, i)):
            for opcode in range(20):
                result = operation(opcode, coord[left], coord[right])
                fixed = int(operation(opcode, TARGET[left], TARGET[right]))
                masks.add(bits(wrong & (result == fixed)))
    # A criterion that permits a superset of another one's negative inputs
    # can be replaced by the stronger criterion. All criteria hold at TARGET.
    minimal = []
    for mask in sorted(masks, key=int.bit_count):
        if all((prior & mask) != prior for prior in minimal):
            minimal.append(mask)
    assert len(minimal) >= 3
    assert all(a & b & c for a, b, c in combinations(minimal, 3))
    print(f'{len(masks)} distinct constraint masks, {len(minimal)} minimal, '
          f'all {comb(len(minimal), 3)} minimal triples retain a negative')


def first_merges(accepted):
    profiles = {}
    for i, j in combinations(range(5), 2):
        other = [k for k in range(5) if k not in (i, j)]
        table = accepted.transpose(i, j, *other).reshape(SHAPE[i]*SHAPE[j], -1)
        distinct, labels = np.unique(np.packbits(table, axis=1), axis=0,
                                     return_inverse=True)
        profiles[i, j] = len(distinct)
        left, right = np.ogrid[:SHAPE[i], :SHAPE[j]]
        for a, b in ((left, right), (right, left)):
            for opcode in range(20):
                value = operation(opcode, a, b).ravel()
                # A function of the gate and remaining coordinates cannot
                # distinguish two pair assignments having equal gate output.
                assert any(np.unique(labels[value == v]).size > 1 for v in range(32))
    print('Distinct full cofactors in lexicographic pair order:', list(profiles.values()))


if __name__ == '__main__':
    catalog = truth()
    single_file(catalog)
    first_merges(catalog)
