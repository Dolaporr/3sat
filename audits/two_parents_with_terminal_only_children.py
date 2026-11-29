"""All one/two-parent proper projections, including terminal-only new rows."""
from collections import Counter
from itertools import combinations, product

from smallest_projected_matching_loss import falsity_tables, union


def parent_sets():
    first = (1, 2, 3)
    yield [first]
    # First row positive; permute its shared names, complement each unshared name.
    for overlap in range(4):
        for negatives in range(overlap + 1):
            shared = tuple(-i if i <= negatives else i for i in range(1, overlap + 1))
            second = shared + tuple(range(4, 7 - overlap))
            if second != first:
                yield [first, second]


def rank(scopes, available):
    def extend(i, used):
        if i == len(scopes):
            return len(used)
        candidates = [extend(i + 1, used | {x}) for x in scopes[i] & available - used]
        return max([extend(i + 1, used)] + candidates)

    return extend(0, set())


def main():
    descriptions = Counter()
    omitted_old_name = 0
    for parents in parent_sets():
        v = max(abs(x) for row in parents for x in row)
        full, lit, triples = falsity_tables(v)
        target = union(full ^ union(lit[x] for x in row) for row in parents)
        fixed_options = [(r, m) for r, m in triples if not m & ~target]
        pairs = []
        for a, b in combinations(range(1, v + 1), 2):
            for sa, sb in product((1, -1), repeat=2):
                edge = (sa*a, sb*b)
                pairs.append((edge, full ^ (lit[edge[0]] | lit[edge[1]])))

        parent_scopes = [set(map(abs, r)) for r in parents]
        independent = [set(vs) for k in range(len(parents) + 1)
                       for vs in combinations(range(1, v + 1), k)
                       if rank(parent_scopes, set(vs)) == k]

        for n_fixed in range(len(parents)):
            n_pivot = len(parents) + 1 - n_fixed
            for fixed in combinations(fixed_options, n_fixed):
                terminal_rejects = union(mask for _, mask in fixed)
                # With 2 or 3 pivot rows, one pivot color has precisely one row.
                for a, a_mask in pairs:
                    for other_side in combinations(pairs, n_pivot - 1):
                        b_mask = union(mask for _, mask in other_side)
                        pivot_rejects = a_mask & b_mask
                        if terminal_rejects | pivot_rejects != target:
                            continue
                        if not pivot_rejects & ~terminal_rejects:
                            continue
                        if any(not (a_mask & mask & ~terminal_rejects &
                                    ~union(m for j, (_, m) in enumerate(other_side) if j != i))
                               for i, (_, mask) in enumerate(other_side)):
                            continue
                        if any(not (mask & ~pivot_rejects &
                                    ~union(m for j, (_, m) in enumerate(fixed) if j != i))
                               for i, (_, mask) in enumerate(fixed)):
                            continue
                        children = [r for r, _ in fixed] + [(*a, v+1)] + [
                            (*row, -v-1) for row, _ in other_side]
                        scopes = [set(map(abs, r)) for r in children]
                        if set.union(*scopes) != set(range(1, v + 2)):
                            omitted_old_name += 1
                        descriptions[len(parents), n_fixed] += 1
                        for available in independent:
                            assert rank(scopes, available | {v+1}) == len(available) + 1
    assert omitted_old_name == 0
    assert descriptions == {(1, 0): 6, (2, 0): 12, (2, 1): 120}
    print("rank gain for every old independent terminal set:", dict(descriptions))


if __name__ == "__main__":
    main()
