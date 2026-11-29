"""Finite checks for the one-defect scalar lookup theorem; run with python3."""

from itertools import combinations


def bit(value, position):
    return (value >> position) & 1


def parity(value):
    return value.bit_count() & 1


def planes(a):
    size = 1 << a
    return {
        tuple(sorted((0, u, v, u ^ v)))
        for u, v in combinations(range(1, size), 2)
    }


def translate_masks(plane, size):
    return {
        sum(1 << (x ^ direction) for direction in plane)
        for x in range(size)
    }


def check_plane_lower_bound(a):
    size = 1 << a
    all_planes = planes(a)
    assert len(all_planes) == (size - 1) * (size - 2) // 6
    families = [translate_masks(plane, size) for plane in all_planes]
    assert all(len(family) == size // 4 for family in families)
    good_count = 0
    for table in range(1 << size):
        if any(not any(parity(table & mask) for mask in family)
               for family in families):
            continue
        good_count += 1
        for u in range(1, size):
            values = {bit(table, x) ^ bit(table, x ^ u) for x in range(size)}
            assert values == {0, 1}
        if a <= 3:
            graph = {x | (bit(table, x) << a) for x in range(size)}
            for plane in all_planes:
                _, u, v, _ = plane
                for b, c in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    first = u | (b << a)
                    second = v | (c << a)
                    directions = (0, first, second, first ^ second)
                    assert any(sum((p ^ d) in graph for d in directions) == 1
                               for p in graph)
    assert all(any(parity(1 & mask) for mask in family) for family in families)
    return good_count


def selectors(a, high):
    """All solutions after eliminating the selector parity/address equations."""
    length = 1 << (a - 1)
    free = [i for i in range(1, length) if (i & (i - 1)) != 0]
    for assignment in range(1 << len(free)):
        mask = 0
        remaining = high
        for j, i in enumerate(free):
            if bit(assignment, j):
                mask |= 1 << i
                remaining ^= i
        for j in range(a - 1):
            if bit(remaining, j):
                mask |= 1 << (1 << j)
        mask |= 1 ^ parity(mask)
        yield mask


def check_fixed_table(a, table):
    length = 1 << (a - 1)
    groups = [0] * 4
    rows = []
    for i in range(length):
        signature = (table >> (2 * i)) & 3
        rows.append((signature, groups[signature]))
        groups[signature] |= 1 << i
    checks = 0
    for high in range(length):
        for mask in selectors(a, high):
            for low in (0, 1):
                for y in (0, 1):
                    all_true = True
                    defects = 0
                    for i, (signature, previous) in enumerate(rows):
                        ell = 1 ^ y ^ bit(signature, low) ^ parity(mask & previous)
                        last = 1 ^ bit(mask, i) ^ ell
                        all_true &= bool(ell or last)
                        defects += (ell ^ last) == 0
                    expected = mask == 1 << high and y == bit(table, 2 * high + low)
                    assert all_true == expected
                    if all_true:
                        assert defects == 1
                    checks += 1
    return checks


def check_variable_table(a):
    size = 1 << a
    checks = 0
    for intermediate in range(1 << (size - 1)):
        path = (intermediate << 1) | (1 << size)
        address = 0
        switches = []
        link_true = True
        link_defects = 0
        for j in range(size):
            left, right = bit(path, j), bit(path, j + 1)
            e = left ^ right
            switches.append(e)
            if e:
                address ^= j
            link_true &= bool((1 ^ left) or right)
            link_defects += ((1 ^ left) ^ right) == 0
        for table in range(1 << size):
            for y in (0, 1):
                guard_true = True
                guard_defects = 0
                for j, e in enumerate(switches):
                    value = 1 ^ y ^ bit(table, j)
                    guard_true &= bool((1 ^ e) or value)
                    guard_defects += ((1 ^ e) ^ value ^ value) == 0
                expected = link_true and y == bit(table, address)
                assert (guard_true and guard_defects <= 1) == expected
                assert (link_true and guard_true) == expected
                if expected:
                    assert link_defects + guard_defects == 2
                checks += 1
    return checks


def dependent_even_subset(addresses):
    for count in range(4, len(addresses) + 1, 2):
        for choice in combinations(addresses, count):
            total = 0
            for i in choice:
                total ^= i
            if total == 0:
                return choice
    return ()


def subspace_bases(width, pivots):
    """Reduced row echelon form, with column zero first."""
    pivot_set = set(pivots)
    optional = [(j, i) for j, p in enumerate(pivots)
                for i in range(p + 1, width) if i not in pivot_set]
    basis = [1 << p for p in pivots]
    yield basis
    for mask in range(1, 1 << len(optional)):
        # Consecutive binary reflected Gray codes differ at the least significant set bit of mask.
        flip = (mask & -mask).bit_length() - 1
        j, i = optional[flip]
        basis[j] ^= 1 << i
        yield basis


def check_table_kernels(a):
    size = 1 << a
    count = 0
    contradictions = 0
    for dim in range(size + 1):
        for pivots in combinations(range(size), dim):
            dependent = dependent_even_subset(pivots)
            assert dependent or dim <= a + 1
            selected = sum(1 << p for p in dependent)
            for basis in subspace_bases(size, pivots):
                count += 1
                if not dependent:
                    continue
                contradictions += 1
                # Independence gives every joint table-bit prescription needed
                # to satisfy the active rows and flip the held-out entry.
                images = {0}
                for row in basis:
                    images.update([t ^ (row & selected) for t in images])
                assert len(images) == 1 << len(dependent)
    return count, contradictions


def check_even_row_images():
    dim = 3
    count = 0
    for first in range(1 << (dim + 1)):
        for second in range(1 << (dim + 1)):
            truth = []
            for direction in range(1 << dim):
                p = parity(first & direction) ^ bit(first, dim)
                q = parity(second & direction) ^ bit(second, dim)
                truth.append(p | (q << 1) | ((p ^ q) << 2))
            if not truth[0]:
                continue
            for coordinate in range(1, 1 << dim):
                bad = [parity(coordinate & k) for k in range(1 << dim)]
                if any(b and row for b, row in zip(bad, truth)):
                    continue
                assert truth == [0 if b else truth[0] for b in bad]
                count += 1
    return count


def main():
    good = [check_plane_lower_bound(a) for a in (2, 3, 4)]
    assert good[0] == 8
    fixed_checks = 0
    for a in (1, 2, 3):
        for table in range(1 << (1 << a)):
            fixed_checks += check_fixed_table(a, table)
    for table in (0, 1, 0xFFFF, 0xABCD, 0xE40B, 0x9743):
        fixed_checks += check_fixed_table(4, table)
    variable_checks = sum(check_variable_table(a) for a in (1, 2, 3))
    kernel_counts = [check_table_kernels(a) for a in (2, 3)]
    assert [n for n, _ in kernel_counts] == [67, 417199]
    assert len(dependent_even_subset((0, 1, 2, 4, 8, 15))) == 6
    print("Table-direction subspaces and conflicting pivot bases:", kernel_counts)
    print("Locally sound nonconstant even-row maps at joint dimension 3:", check_even_row_images())
    print("Tables satisfying the plane hypothesis at widths 2, 3, 4:", good)
    print("Fixed-table visible/auxiliary assignments checked:", fixed_checks)
    print("Variable-table chain/table/output assignments checked:", variable_checks)


if __name__ == "__main__":
    main()
