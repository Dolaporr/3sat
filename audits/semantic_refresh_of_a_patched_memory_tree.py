"""Check semantic refreshes, sparse exceptions, and alias-induced repair costs."""
from itertools import product


def wrong_addresses(actual, claimed):
    return tuple(i for i, (x, y) in enumerate(zip(actual, claimed, strict=True)) if x != y)


def refresh(arrays, actual, budget):
    """Use a feasibility bit for prefixes, then enumerate actual damaged cells."""
    width = (len(arrays) - 1).bit_length()

    def feasible(prefix, remaining):
        return any(len(wrong_addresses(actual, arrays[root])) <= budget
                   for root in range(prefix << remaining, (prefix + 1) << remaining))

    if not feasible(0, width):
        return None
    prefix = 0
    for remaining in reversed(range(width)):
        prefix *= 2
        if not feasible(prefix, remaining):
            prefix += 1
    fixes = {i: actual[i] for i in wrong_addresses(actual, arrays[prefix])}
    return prefix, fixes


def check_refresh():
    # All 4^4 binary expansion tables on four seeds using two possible bit leaves
    # per output position. Each of the four possible table entries is a leaf pair.
    pairs = tuple(product(range(2), repeat=2))
    checked = 0
    for rows in product(pairs, repeat=4):
        arrays = [rows[left] + rows[right] for left, right in rows]
        for actual in product(range(2), repeat=4):
            for budget in range(5):
                got = refresh(arrays, actual, budget)
                choices = [j for j, arr in enumerate(arrays)
                           if len(wrong_addresses(actual, arr)) <= budget]
                if not choices:
                    assert got is None
                else:
                    root, repairs = got
                    assert root == min(choices)
                    assert len(repairs) <= budget
                    assert tuple(repairs.get(i, v) for i, v in enumerate(arrays[root])) == actual
                checked += 1
    return checked


def check_aliases(depth):
    """One-hot snapshots all have a public root, while greedy pairing spends new roots."""
    size = 1 << depth
    regular = {(h, i): 4 + (1 << h) + i for h in range(1, depth + 1)
               for i in range(1 << h)}
    expansion = {0: (0, 0), 1: (0, 0), 2: (1, 0), 3: (0, 1)}
    for (h, i), root in regular.items():
        half = 1 << (h - 1)
        child = 1 if h == 1 else regular[h - 1, i % half]
        expansion[root] = (child, 0) if i < half else (0, child)
    # Unspecified public seeds map to (0,0). Their presence does not alter
    # the minimum root for any pair. Extension keys are fresh higher labels.
    inverse = {}
    for root, pair in sorted(expansion.items()):
        inverse.setdefault(pair, root)
    next_key = 1 << (depth + 3)
    first_extra = next_key

    def choose(pair):
        nonlocal next_key
        if pair not in inverse:
            inverse[pair] = next_key
            expansion[next_key] = pair
            next_key += 1
        return inverse[pair]

    def read(root, h, index):
        for shift in reversed(range(h)):
            root = expansion[root][(index >> shift) & 1]
        return int(root == 1)

    def write(root, h, index, value):
        if h == 0:
            return value
        half = 1 << (h - 1)
        side, offset = divmod(index, half)
        children = list(expansion[root])
        children[side] = write(children[side], h - 1, offset, value)
        return choose(tuple(children))

    root = 0
    extra_roots = set()
    for i in range(size):
        root = write(root, depth, i, 1)
        assert root >= first_extra
        extra_roots.add(root)
        for j in range(size):
            assert read(root, depth, j) == read(regular[depth, i], depth, j) == int(j == i)
        root = write(root, depth, i, 0)
        assert root == 0
    assert len(extra_roots) == size
    # Each height from two up has a distinct set of one-hot subarrays.
    assert next_key - first_extra == sum(1 << h for h in range(2, depth + 1))
    return size, next_key - first_extra


if __name__ == '__main__':
    print('exact semantic refresh and correction cases', check_refresh())
    print('unit positions and distinct missing pair rules by depth',
          [check_aliases(h) for h in range(2, 9)])
