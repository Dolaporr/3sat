"""Check the matching profile and an essential SAT expansion with all old names.

Matchings are computed directly from row occurrences using a subset dynamic
program. A second computation uses only connected components of the residual
graph. No SAT solver or external package is required.
"""
from itertools import combinations, product
import random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def matching_sets(rows):
    """Bit s of the returned integer records whether mask s can be matched."""
    possible = 1
    for row in rows:
        extended = possible
        for variable in bits(row):
            for code in bits(possible):
                chosen = code.bit_length() - 1
                if not chosen & variable:
                    extended |= 1 << (chosen | variable)
        possible = extended
    return possible


def rank(possible, available):
    best = 0
    sub = available
    while sub:
        if (possible >> sub) & 1:
            best = max(best, sub.bit_count())
        sub = (sub - 1) & available
    return best


def tree_components(edges, universe):
    trees = []
    remaining = universe
    while remaining:
        part = remaining & -remaining
        while True:
            larger = part
            for edge in edges:
                if edge & part:
                    larger |= edge
            if larger == part:
                break
            part = larger
        count = sum(bool(edge & part) for edge in edges)
        if count + 1 == part.bit_count():
            trees.append(part)
        remaining ^= part
    return trees


def signed_mask(row):
    mask = 0
    for literal in row:
        mask |= 1 << (abs(literal) - 1)
    return mask


OLD = [(1, 2, 5), (1, 2, 6), (3, 4, 5), (3, 4, 6)]
NEW = [(7, 1, 2), (7, 3, 4), (-7, 5, 6), (-7, 5, -6), (-7, -5, 6)]


def accepts(rows, assignment):
    return all(any(bool(assignment & (1 << (abs(lit) - 1))) == (lit > 0)
                   for lit in row) for row in rows)


def project(rows, old_assignment):
    return any(accepts(rows, old_assignment | (z << 6)) for z in range(2))


def check_gadget():
    truths = [accepts(OLD, a) for a in range(64)]
    assert truths == [project(NEW, a) for a in range(64)]
    for i in range(6):
        assert any(truths[a] != truths[a ^ (1 << i)] for a in range(64))
    modes = {tuple(z for z in range(2) if accepts(NEW, a | (z << 6)))
             for a in range(64)}
    assert modes == {(), (0,), (1,), (0, 1)}
    for rows, test in [(OLD, accepts), (NEW, project)]:
        for i in range(len(rows)):
            assert any(test(rows[:i] + rows[i + 1:], a) and not truths[a]
                       for a in range(64))

    old = matching_sets([signed_mask(row) for row in OLD])
    new = matching_sets([signed_mask(row) for row in NEW])
    gap = max(rank(old, a) + 1 - rank(new, a | 64) for a in range(64))
    assert gap == 2 and rank(old, 15) == 4 and rank(new, 15 | 64) == 3

    # Proper, satisfiable three-row blockers for old names 5 and 6.
    blockers = []
    for name, first, second in [(5, 8, 9), (6, 10, 11)]:
        blockers.extend([(name, first, second), (-name, first, second),
                         (name, -first, second)])
    for rows, expected in [(OLD, 0), (NEW, 2)]:
        full = rows + blockers
        matches = matching_sets([signed_mask(row) for row in full])
        assert len(full) - rank(matches, (1 << 11) - 1) == expected


def direct_rank(rows, available):
    matched = {}
    def augment(i, seen):
        for bit in bits(rows[i] & available):
            if bit in seen:
                continue
            seen.add(bit)
            if bit not in matched or augment(matched[bit], seen):
                matched[bit] = i
                return True
        return False
    return sum(augment(i, set()) for i in range(len(rows)))


def pump(t):
    h = 2*t - 2
    pairs = [(2*i+1, 2*i+2) for i in range(h)]
    u, v = 2*h+1, 2*h+2
    chain = list(range(v+1, v+t+1))
    z, g, d, j = range(chain[-1]+1, chain[-1]+5)
    old = [(a, b, flag) for a, b in pairs for flag in (u, v)]
    new = [(z, a, b) for a, b in pairs] + [(-z, u, v), (-z, u, -v), (-z, -u, v)]
    for i, curr in enumerate(chain):
        succ = chain[(i+1) % t]
        old.extend([(-curr, succ, 1), (-curr, succ, -1)])
    for a, b in zip(chain, chain[1:]):
        new.extend([(pivot, signed_a, signed_b)
                    for pivot in (z, -z) for signed_a, signed_b in ((-a, b), (a, -b))])
    outside = [(x, g, d) for x in [u, v, *chain]] + [(g, d, j), (g, d, -j), (g, -d, j)]
    return h, old, new, outside, z, g


def check_pump():
    for t in range(2, 35):
        h, old, new, outside, z, g = pump(t)
        assert len(new) == len(old)+1
        assert len(set(map(frozenset, new))) == len(new)
        assert all(len({abs(lit) for lit in row}) == 3 for row in old+new+outside)
        for rows, wanted in [(old, 2*t), (new, 2*t+h)]:
            full = [signed_mask(row) for row in rows+outside]
            assert len(full)-direct_rank(full, (1 << (g+3))-1) == wanted
        assert all(z in map(abs, row) or g in map(abs, row) for row in new+outside)
        if t == 2:
            results = [accepts(old, a) for a in range(1 << (z-1))]
            def extended(rows, a):
                return any(accepts(rows, a | (bit << (z-1))) for bit in (0, 1))
            assert all(extended(new, a) == expected for a, expected in enumerate(results))
            for rows, test in [(old, accepts), (new, extended)]:
                for i in range(len(rows)):
                    assert any(test(rows[:i]+rows[i+1:], a) and not expected
                               for a, expected in enumerate(results))


def graph_cases():
    for n in range(2, 6):
        pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        multiplicities = range(3 if n < 5 else 2)
        for counts in product(multiplicities, repeat=len(pairs)):
            edges = [edge for edge, count in zip(pairs, counts) for _ in range(count)]
            universe = (1 << n) - 1
            if edges and all(any(bit & edge for edge in edges) for bit in bits(universe)):
                yield n, edges


def run():
    check_gadget()
    check_pump()
    rng = random.Random(20261129)
    profiles = hosts = graphs = 0
    for n, edges in graph_cases():
        graphs += 1
        z = 1 << n
        universe = z - 1
        trees = tree_components(edges, universe)
        new = matching_sets([edge | z for edge in edges])
        new_ranks = []
        for a in range(z):
            tree_loss = sum((part & a) == part for part in trees)
            prediction = 1 + min(len(edges) - 1, a.bit_count() - tree_loss)
            actual = rank(new, a | z)
            assert actual == prediction, (edges, a, actual, prediction)
            new_ranks.append(actual)
            profiles += 1

        # Independent host comparison; allow ternary old rows of repeated scope.
        if n < 3:
            continue
        triples = [sum(t) for t in combinations(list(bits(universe)), 3)]
        old_rows = [rng.choice(triples) for _ in range(len(edges) - 1)]
        old = matching_sets(old_rows)
        achieved = max(rank(old, a) + 1 - new_ranks[a] for a in range(z))
        capacity = max(sum((a & part) == part for part in trees)
                       for a in range(z) if (old >> a) & 1)
        assert achieved == capacity
        # Arbitrary proper contexts overlapping the interface in any variables.
        context = [sum(rng.sample(list(bits((z << 3) - 1)), 3))
                   for _ in range(rng.randrange(1, 10))]
        # Bit z is reserved for the pivot; use three fresh outside names instead.
        context = [(row & universe) | ((row & ~universe) << 1) for row in context]
        all_names = (z << 4) - 1
        before = rank(matching_sets(context + old_rows), all_names)
        after = rank(matching_sets(context + [edge | z for edge in edges]), all_names)
        assert 1 + before - after <= capacity
        hosts += 1
    return graphs, profiles, hosts


if __name__ == "__main__":
    graphs, profiles, hosts = run()
    print(f"{graphs} residual multigraphs, {profiles} ranks, {hosts} outside contexts; "
          "sharp four-to-five example and all 33 growing-deficiency controls passed.")
