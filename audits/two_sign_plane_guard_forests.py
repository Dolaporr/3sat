"""Check the local native guard obstructions for two packed sign planes."""
from itertools import product
from functools import lru_cache

from ramsey_dimacs_word_audit import calculate

OPS = 20
RAW = (354, 145)
ALTERNATIVES = (3, 7, 147, 355)


def comparison_vector(x, y, width):
    sign = 1 << (width - 1)
    return (x == y, x < y, (x ^ sign) < (y ^ sign))


def safe_width_pair(width):
    """Return the positive and negative centers and their one-sided edits."""
    start = (width + 1) // 2
    odd = width // (width & -width)
    spacing = max(1, odd.bit_length())
    assert start + 2 * spacing <= width - 6
    low_a, low_b = odd << start, odd << (start + spacing)
    a = (22 << (width - 6)) | low_a
    b = (9 << (width - 6)) | low_b
    return a, b, a | low_b, b | low_a


def three_source_audit(width):
    a, b, next_a, next_b = safe_width_pair(width)
    assert a & b == 0 and a < 1 << (width - 1) and b < a
    assert (next_a - a) % width == 0 and (next_b - b) % width == 0
    alternatives = {a: next_a, b: next_b}
    for x, y in product((a, b), repeat=2):
        assert comparison_vector(x, y, width) == comparison_vector(
            alternatives[x], alternatives[y], width)
    for x, y, z in product((a, b), repeat=3):
        initial = calculate(x, y, width)
        changed = tuple(zip(*(calculate(new_x, new_y, width)
                              for new_x, new_y in ((alternatives[x], y),
                                                   (x, alternatives[y]),
                                                   (alternatives[x], alternatives[y])))))
        for gate, values in enumerate(changed):
            before = comparison_vector(initial[gate], z, width)
            witnesses = [comparison_vector(value, alt_z, width)
                         for value in values for alt_z in (z, alternatives[z])]
            witnesses.append(comparison_vector(initial[gate], alternatives[z], width))
            assert all(any(v[j] == before[j] for v in witnesses) for j in range(3))
            # Equality and less-than verdicts must also extend if reversed.
            before_reverse = comparison_vector(z, initial[gate], width)
            witnesses = [comparison_vector(alt_z, value, width)
                         for value in values for alt_z in (z, alternatives[z])]
            witnesses.append(comparison_vector(alternatives[z], initial[gate], width))
            assert all(any(v[j] == before_reverse[j] for v in witnesses) for j in range(3))
    for p, m, pp, mm in product((a, next_a), (b, next_b), (a, next_a), (b, next_b)):
        test = (p + m) % (1 << width) <= (pp ^ mm)
        assert test == (p == pp == a and m == mm == b)
        assert test == ((p & m) == (pp & mm) == 0)


def isolated_outputs(left, right, width):
    """Retain operations for which only the pair of centers gives the base word."""
    x, left_changes = left
    y, right_changes = right
    base = calculate(x, y, width)
    changed = [set() for _ in base]
    live = set(range(len(base)))
    for u, v in product((x, *left_changes), (y, *right_changes)):
        if (u, v) == (x, y):
            continue
        results = calculate(u, v, width)
        for j in live.copy():
            if results[j] == base[j]:
                live.remove(j)
            else:
                changed[j].add(results[j])
        if not live:
            break
    return ((j, (base[j], frozenset(changed[j]))) for j in live)


def rigid_tables(width):
    unit = 1 << (width - 10)
    a, b = (q * unit for q in RAW)
    alternatives = frozenset(q * unit for q in ALTERNATIVES)
    assert a & b == 0 and all(v & a and v & b for v in alternatives)
    assert all(x & y for x, y in product(alternatives, repeat=2))
    for x, y, z in product(RAW, repeat=3):
        old = calculate(x * unit, y * unit, width)
        new = calculate((x | 3) * unit, (y | 3) * unit, width)
        for i, j in zip((x * unit, *old), ((x | 3) * unit, *new)):
            for c, e in ((i, j), (z * unit, (z | 3) * unit)):
                assert comparison_vector(i, c, width) == comparison_vector(j, e, width)
                assert comparison_vector(c, i, width) == comparison_vector(e, j, width)
    tables = [set(), {(a, alternatives), (b, alternatives)}]
    for size in range(2, 6):
        level = set()
        for left_size in range(1, size):
            for l, r in product(tables[left_size], tables[size - left_size]):
                for j, descriptor in isolated_outputs(l, r, width):
                    assert j < 14, (width, size, j, l, r)
                    level.add(descriptor)
        tables.append(level)
    return tables


def check_two_guards(tables, width):
    """Test the three arithmetic components left by deleting two guard edges."""
    unit = 1 << (width - 10)
    sign = 1 << (width - 1)

    @lru_cache(maxsize=None)
    def column_outputs(first, second):
        return tuple(zip(*(calculate(x, y, width) for x, y in zip(first, second))))

    @lru_cache(maxsize=None)
    def allowed_rows(leaf_size, column):
        # At fixed middle center the guard must punish every nonempty leaf edit.
        # Project the resulting acceptable pairs onto the middle assignments.
        masks = set()
        for center, edits in tables[leaf_size]:
            for flip in (0, sign):
                words = tuple(value ^ flip for value in column)
                mid = words[0]
                target = center ^ flip
                other = {v ^ flip for v in edits}
                low, high = min(other), max(other)
                all_leaf = other | {target}
                predicates = []
                if target == mid:
                    predicates.append(all_leaf.__contains__)
                if target != mid and other == {mid}:
                    predicates.append(lambda z: True)
                if target < mid <= low:
                    predicates.append(lambda z: min(all_leaf) < z)
                if target <= mid < low:
                    predicates.append(lambda z: min(all_leaf) <= z)
                if target > mid >= high:
                    predicates.append(lambda z: max(all_leaf) > z)
                if target >= mid > high:
                    predicates.append(lambda z: max(all_leaf) >= z)
                for accept in predicates:
                    mask = sum(1 << i for i, z in enumerate(words) if accept(z))
                    assert mask & 1
                    masks.add(mask)
        return masks

    def test_layout(fields, sizes):
        for left_size, right_size in sizes:
            left = set().union(*(allowed_rows(left_size, f) for f in fields))
            right = set().union(*(allowed_rows(right_size, f) for f in fields))
            assert all(a & b != 1 for a, b in product(left, right))

    counts = []
    for middle_size, sizes in ((1, ((1, 3), (2, 2))),
                               (2, ((1, 2),)), (3, ((1, 1),))):
        count = 0
        for types in product(RAW, repeat=middle_size):
            assignments = product(*[(q, *ALTERNATIVES) for q in types])
            raw = tuple(zip(*(tuple(q * unit for q in row) for row in assignments)))
            if middle_size == 1:
                test_layout(raw, sizes)
                count += 1
                continue
            for first in column_outputs(raw[0], raw[1]):
                if middle_size == 2:
                    test_layout((*raw, first), sizes)
                    count += 1
                    continue
                for shared in (raw[0], raw[1], first):
                    for x, y in ((shared, raw[2]), (raw[2], shared)):
                        for second in column_outputs(x, y):
                            test_layout((*raw, first, second), sizes)
                            count += 1
        counts.append(count)
    return tuple(counts)


def check_seven_source_guard():
    # Raw labels are ten bits. All five arithmetic gates preserve the scaling by K.
    choices = [(q, *ALTERNATIVES) for q in (354, 145, 145, 145, 354, 145, 145)]
    original = tuple(c[0] for c in choices)
    for row in product(*choices):
        p, m1, m2, m3, q, m4, m5 = row
        term = (m1 + (m2 | ((m3 + (q ^ ((m4 + m5) % 1024))) % 1024))) % 1024
        assert (p == term) == (row == original)


if __name__ == '__main__':
    check_seven_source_guard()
    print('Seven-word equality isolates the center on 78,125 edit rows.')
    for width in range(128, 1025):
        three_source_audit(width)
    print('Checked 897 widths, all twenty word operators, and all sixteen four-word promise rows.')
    for width in (32, 64, 128, 256):
        tables = rigid_tables(width)
        counts = tuple(len(level) for level in tables[1:])
        assert counts == (2, 9, 28, 125, 474), (width, counts)
        print(f'width {width}: rigid word descriptors at sizes one through five = {counts}')
        layouts = check_two_guards(tables, width)
        assert layouts == (2, 80, 19200)
        print(f'width {width}: two-guard middle layouts by source count = {layouts}')
