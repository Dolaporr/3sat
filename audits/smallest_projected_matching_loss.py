"""Classify proper all-pivot r -> r+1 losses for r <= 3, up to signed isomorphism."""
from functools import cache
from itertools import combinations, permutations, product


def edge_sequences(remaining, edges=(), variables=0):
    """Normalize names by first appearance, with a new edge's endpoints unordered."""
    if not remaining:
        yield edges, variables
        return
    for a in range(variables + 1):
        for b in range(a + 1, variables + 1 + (a == variables)):
            yield from edge_sequences(
                remaining - 1, edges + ((a, b),), max(variables, b + 1)
            )


def eligible_trees(edges, variables):
    seen = set()
    trees = []
    for seed in range(variables):
        if seed in seen:
            continue
        component = {seed}
        for _ in edges:
            for a, b in edges:
                if a in component or b in component:
                    component.update((a, b))
        seen.update(component)
        edge_count = sum(a in component for a, b in edges)
        if len(component) == edge_count + 1 and len(component) < len(edges):
            trees.append(component)
    return trees


def union(items):
    answer = 0
    for item in items:
        answer |= item
    return answer


@cache
def falsity_tables(variables):
    all_inputs = (1 << (1 << variables)) - 1
    literal = {
        x + 1: sum(1 << i for i in range(1 << variables) if (i >> x) & 1)
        for x in range(variables)
    }
    literal.update({-x: all_inputs ^ bits for x, bits in literal.copy().items()})
    triples = []
    for names in combinations(range(1, variables + 1), 3):
        for signs in product((1, -1), repeat=3):
            row = tuple(x * sign for x, sign in zip(names, signs))
            triples.append((row, all_inputs ^ union(literal[x] for x in row)))
    return all_inputs, literal, triples


def match_into_rows(component, rows):
    names = tuple(component)

    def extend(i, used):
        if i == len(names):
            return True
        return any(j not in used and any(abs(x) == names[i] + 1 for x in row)
                   and extend(i + 1, used | {j}) for j, row in enumerate(rows))

    return extend(0, set())


def canonical(parents, children, variables):
    best = None
    for permutation in permutations(range(1, variables + 1)):
        for signs in product((1, -1), repeat=variables):
            def transform(row):
                return tuple(sorted((1 if x > 0 else -1) * signs[abs(x) - 1]
                                    * permutation[abs(x) - 1] for x in row))

            left = tuple(sorted(transform(row) for row in parents))
            right = min(tuple(sorted((polarity ^ bit, transform(row))
                                     for polarity, row in children)) for bit in (0, 1))
            current = right, left
            if best is None or current < best:
                best = current
    return best


def census(child_count):
    active, losses = 0, 0
    classes = set()
    for edges, variables in edge_sequences(child_count):
        trees = eligible_trees(edges, variables)
        if not trees or variables < 3:
            continue
        all_inputs, lit, triples = falsity_tables(variables)
        seen, free_positions = set(), []
        for i, edge in enumerate(edges):
            for j, x in enumerate(edge):
                if x in seen:
                    free_positions.append((i, j))
                seen.add(x)

        for signs in product((1, -1), repeat=len(free_positions)):
            sign = dict(zip(free_positions, signs))
            signed = [tuple((x + 1) * sign.get((i, j), 1) for j, x in enumerate(edge))
                      for i, edge in enumerate(edges)]
            fails = [all_inputs ^ (lit[a] | lit[b]) for a, b in signed]
            # One pivot sign on the final edge is fixed. Both signs must occur.
            for mode in range(1, 1 << (child_count - 1)):
                group = [(mode >> i) & 1 for i in range(child_count)]
                rejects = [union(f for f, h in zip(fails, group) if h == g) for g in (0, 1)]
                target = rejects[0] & rejects[1]
                # A child is essential if deleting it uncovers a forbidden old input.
                if any(not (fails[i] & rejects[1 - group[i]] &
                            ~union(f for j, f in enumerate(fails)
                                   if j != i and group[j] == group[i]))
                       for i in range(child_count)):
                    continue
                possible = [(row, mask) for row, mask in triples if not mask & ~target]
                if union(mask for _, mask in possible) != target:
                    continue
                for chosen in combinations(possible, child_count - 1):
                    if union(mask for _, mask in chosen) != target:
                        continue
                    if any(not (mask & ~union(other for j, (_, other) in enumerate(chosen)
                                              if j != i))
                           for i, (_, mask) in enumerate(chosen)):
                        continue
                    parents = [row for row, _ in chosen]
                    if len({abs(x) for row in parents for x in row}) != variables:
                        continue
                    active += 1
                    if not any(match_into_rows(tree, parents) for tree in trees):
                        continue
                    losses += 1
                    classes.add(canonical(parents, list(zip(group, signed)), variables))
    return active, losses, classes


def main():
    for child_count, expected in ((2, (0, 0, 0)), (3, (0, 0, 0)), (4, (240, 144, 2))):
        active, losses, classes = census(child_count)
        actual = active, losses, len(classes)
        assert actual == expected
        if child_count == 4:
            children = [(0, (1, 2)), (0, (1, -2)), (1, (1, 2)), (1, (3, 4))]
            lists = [[(1, 2, 3), (1, 2, -3), (1, 3, 4)],
                     [(1, 2, -3), (1, 2, -4), (1, 3, 4)]]
            assert classes == {canonical(rows, children, 4) for rows in lists}
        print(child_count - 1, "parents:", active, "descriptions on candidate graphs,",
              losses, "loss descriptions,", len(classes), "signed isomorphism classes")


if __name__ == "__main__":
    main()
