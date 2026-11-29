"""Check the signed rectangle expansion and the sharp fixed-seed step bound."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def row(*literals):
    return tuple(sorted(literals))


def rectangles(formula):
    thirds = defaultdict(set)
    for clause in formula:
        for i, literal in enumerate(clause):
            thirds[clause[:i] + clause[i + 1:]].add(literal)
    anchors = defaultdict(list)
    for pair, options in thirds.items():
        for u, v in combinations(sorted(options), 2):
            if abs(u) != abs(v):
                anchors[u, v].append(pair)
    for (u, v), options in anchors.items():
        for left, right in combinations(options, 2):
            if len(set(map(abs, left + right))) == 4:
                yield left, right, u, v


def step(formula, live, move, z, nseed):
    left, right, u, v = move
    removed = Counter(row(*pair, t) for pair in (left, right) for t in (u, v))
    ports = Counter([row(*left, z), row(*right, z)])
    core = Counter([row(-z, u, v), row(-z, u, -v), row(-z, -u, v)])
    assert len(set(map(abs, left + right + (u, v)))) == 6
    assert max(map(abs, left + right)) <= nseed
    assert all(live[c] >= count for c, count in removed.items())
    rest = formula - removed + ports + core
    remaining = live - removed + ports
    assert remaining.total() == live.total() - 2
    return rest, remaining


def truth_check():
    for values in product((False, True), repeat=6):
        a, b, c, d, u, v = values
        parents = all((x or y) or w for x, y in ((a, b), (c, d)) for w in (u, v))
        extensions = [all((z or a or b, z or c or d, not z or u or v,
                           not z or u or not v, not z or not u or v))
                      for z in (False, True)]
        assert parents == any(extensions)


def exhaustion(columns):
    seed = Counter(row(*p, x) for p in ((1, 2), (3, 4))
                   for x in range(5, 5 + columns))
    nseed = 4 + columns
    by_depth = Counter()

    def visit(formula, live, depth):
        by_depth[depth] += 1
        choices = list(rectangles(formula))
        if not choices:
            assert depth == columns - 1
            return
        for move in choices:
            rest, remaining = step(formula, live, move, nseed + depth + 1, nseed)
            visit(rest, remaining, depth + 1)

    visit(seed, seed, 0)
    return [by_depth[i] for i in range(columns)]


def sample(seed, trials):
    rng = Random(seed)
    nseed = 6
    universe = [row(*(t * s for t, s in zip(names, signs)))
                for names in combinations(range(1, nseed + 1), 3)
                for signs in product((-1, 1), repeat=3)]
    steps = 0
    longest = 0
    for _ in range(trials):
        formula = Counter({c: rng.choice((1, 1, 1, 2, 3)) for c in universe
                           if rng.random() < 0.6})
        live = formula.copy()
        initial = formula.total()
        depth = 0
        while choices := list(rectangles(formula)):
            depth += 1
            formula, live = step(formula, live, rng.choice(choices),
                                 nseed + depth, nseed)
            assert 2 * depth + 2 <= initial
        steps += depth
        longest = max(longest, depth)
    return steps, longest


def port_units(formula, u, v):
    pairs = defaultdict(lambda: [0, 0])
    for c, count in formula.items():
        for i, t in enumerate((u, v)):
            if t not in c:
                continue
            p = tuple(x for x in c if x != t)
            if all(abs(x) not in (abs(u), abs(v)) for x in p):
                pairs[p][i] += count
    return [p for p, counts in pairs.items() for _ in range(min(counts))]


def transfer(formula, pair, retained, u, v, z):
    deleted = Counter(row(*pair, t) for t in (u, v))
    new_pair = (retained, -z)
    born = Counter([row(*pair, z), row(*new_pair, u), row(*new_pair, v)])
    return formula - deleted + born, new_pair


def exact_budget(seed, trials):
    rng = Random(seed)
    nseed, u, v = 6, 1, -2
    others = tuple(range(3, nseed + 1))
    total = 0
    overlapping = 0
    for _ in range(trials):
        formula = Counter()
        for left, right in combinations(others, 2):
            for ls, rs in product((-1, 1), repeat=2):
                p = (ls * left, rs * right)
                for t in (u, v):
                    formula[row(*p, t)] = rng.randrange(4)
        formula = +formula
        units = port_units(formula, u, v)
        target = len(units) // 2
        z, count = nseed, 0
        while len(units) >= 2:
            a, b = rng.sample(units, 2)
            if {abs(t) for t in a}.intersection(abs(t) for t in b):
                overlapping += 1
                old_size = len(units)
                keep = next(t for t in b if abs(t) != abs(a[0]))
                formula, a = transfer(formula, a, a[0], u, v, z + 1)
                formula, b = transfer(formula, b, keep, u, v, z + 2)
                z += 2
                assert len(port_units(formula, u, v)) == old_size
            assert len(set(map(abs, a + b + (u, v)))) == 6
            z += 1
            removed = Counter(row(*p, t) for p in (a, b) for t in (u, v))
            born = Counter((row(*a, z), row(*b, z), row(-z, u, v),
                            row(-z, u, -v), row(-z, -u, v)))
            assert all(removed[c] <= formula[c] for c in removed)
            formula = formula - removed + born
            old_size = len(units)
            units = port_units(formula, u, v)
            assert len(units) + 2 == old_size
            count += 1
        assert count == target
        total += count
    return total, overlapping


if __name__ == '__main__':
    truth_check()
    print('Terminal assignments checked:', 2**6)
    print('Sharp five-column seed, histories by depth:', exhaustion(5))
    print('Steps checked and longest of 200 signed multiset histories:', sample(1927, 200))
    print('Fixed-control optimum attained, rectangles and overlapping anchor pairs:', exact_budget(279, 150))
