"""Enumerate every possible tight two-auxiliary encoding of six-bit parity."""
from itertools import combinations, permutations, product


def matchings(points):
    if not points:
        yield ()
        return
    first, *rest = points
    for index, second in enumerate(rest):
        for tail in matchings(rest[:index] + rest[index + 1:]):
            yield ((first, second), *tail)


def matching_slices(width):
    slices = set()
    for pairs in matchings(list(range(width))):
        for signs in product((0, 1), repeat=len(pairs)):
            if sum(signs) % 2:
                continue
            members = sum(1 << value for value in range(1 << width)
                          if all(((value >> j) ^ (value >> k)) & 1 == sign
                                 for (j, k), sign in zip(pairs, signs)))
            slices.add(members)
    return sorted(slices)


def partitions(remaining, slices):
    if not remaining:
        yield ()
        return
    anchor = remaining & -remaining
    for part in slices:
        if part & anchor and part & remaining == part:
            for tail in partitions(remaining ^ part, slices):
                yield (part, *tail)


def forbidden_cubes(bits):
    """Each cube is the falsifying set of one nontrivial CNF clause."""
    masks = [sum(1 << x for x in range(1 << bits) if x >> i & 1)
             for i in range(bits)]
    full = (1 << (1 << bits)) - 1
    cubes = []
    for width in (1, 2, 3):
        for positions in combinations(range(bits), width):
            for values in product((0, 1), repeat=width):
                face = full
                for i, value in zip(positions, values):
                    face &= masks[i] if value else full ^ masks[i]
                cubes.append(face)
    return cubes


def check_chain(width):
    h = width - 3
    for raw in range(1 << width):
        honest = []
        for witness in range(1 << h):
            signals = [(raw >> i) & 1 for i in range(width)]
            valid = True
            for index in range(h):
                first, second, *rest = signals
                output = witness >> index & 1
                valid &= (first ^ second) == output
                signals = [output, *rest]
            assert len(signals) == 3
            if valid and sum(signals) % 2 == 0:
                honest.append(witness)
        assert len(honest) == (raw.bit_count() % 2 == 0)


def main():
    for width in range(3, 7):
        check_chain(width)
    even = sum(1 << x for x in range(64) if x.bit_count() % 2 == 0)
    slices = matching_slices(6)
    assert len(slices) == 60 and all(s.bit_count() == 8 for s in slices)
    cubes = forbidden_cubes(8)
    full = (1 << 256) - 1
    odd = full ^ sum(even << (64 * z) for z in range(4))
    covers = assignments = 0
    for pieces in partitions(even, slices):
        covers += 1
        assert len(pieces) == 4
        for ordered in permutations(pieces):
            assignments += 1
            relation = sum(piece << (64 * z) for z, piece in enumerate(ordered))
            closure = full
            for cube in cubes:
                if not (relation & cube):
                    closure &= ~cube
            assert closure & odd
    assert covers == 105 and assignments == 2520
    print(f"{len(slices)} slices, {covers} partitions, {assignments} witness assignments;"
          " all ternary closures contain an odd visible word")


if __name__ == "__main__":
    main()
