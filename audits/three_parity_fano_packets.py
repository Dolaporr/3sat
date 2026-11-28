"""Classify terminal Fano-plane profiles and validate the sign-choice certificates."""

from collections import Counter
from functools import reduce
from itertools import permutations, product
from operator import xor
from random import Random


WITNESSES = {
    "0012222": ("347", "4567"),
    "0021222": ("347", "356"),
    "0111222": ("246", "356"),
    "0121212": ("257", "347"),
    "0121221": ("246", "356"),
    "1111122": ("167", "246"),
    "0122222": ("246", "347", "356"),
    "1112222": ("145", "2367", "4567"),
    "1121222": ("123", "356", "4567"),
    "1222222": ("246", "257", "347", "356"),
}


def relabelings():
    maps = []
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b ^ c == 0:
            continue
        maps.append(tuple(((a if i & 1 else 0) ^ (b if i & 2 else 0) ^
                           (c if i & 4 else 0)) - 1 for i in range(1, 8)))
    assert len(set(maps)) == 168
    return maps


def has_even_cycle(neighbors, vertices):
    def visit(path):
        for nxt in neighbors[path[-1]]:
            if nxt == path[0] and len(path) >= 4 and len(path) % 2 == 0:
                return True
            if nxt not in path and visit(path + [nxt]):
                return True
        return False

    return any(visit([vertex]) for vertex in vertices)


def check_profile_graph(profile, groups):
    assert len(groups) == (sum(profile)-5)//2
    assert all(len(set(group)) == len(group) and reduce(xor, group) == 0 for group in groups)
    marks = set()
    neighbors = [set() for _ in groups]
    parallel = set()
    for tag, count in enumerate(profile, 1):
        uses = [i for i, group in enumerate(groups) if tag in group]
        assert len(uses) <= count
        if count == 2 and len(uses) == 1:
            marks.add(uses[0])
        if len(uses) == 2:
            a, b = uses
            if b in neighbors[a]:
                parallel.add(a)
                parallel.add(b)
            neighbors[a].add(b)
            neighbors[b].add(a)
    waiting = set(range(len(groups)))
    while waiting:
        stack = [min(waiting)]
        component = set(stack)
        while stack:
            v = stack.pop()
            for u in neighbors[v] - component:
                component.add(u)
                stack.append(u)
        assert component & (marks | parallel) or has_even_cycle(neighbors, component)
        waiting -= component


def test_weights(profile, groups, weights, q):
    used_twice = [i for i, n in enumerate(profile) if n == 2]
    signs = [1]*7
    for orientation in product((-1, 1), repeat=len(used_twice)):
        for i, s in zip(used_twice, orientation):
            signs[i] = s
        available_sign = list(signs)
        for group in groups:
            x = y = 0
            for tag in group:
                i = tag-1
                a, b = weights[i]
                x += available_sign[i]*a
                y += available_sign[i]*b
                available_sign[i] *= -1
            if x % q == y % q == 0:
                break
        else:
            return
    raise AssertionError((profile, groups, weights, q))


def main():
    maps = relabelings()
    counts = Counter()
    canonical = set()
    for p in product(range(3), repeat=7):
        if sum(p) not in (9, 11, 13):
            continue
        normalized = min(tuple(p[j] for j in perm) for perm in maps)
        canonical.add("".join(map(str, normalized)))
        counts[sum(p)] += 1
    assert canonical == WITNESSES.keys()
    rng = Random(8341651)
    trials = 0
    for raw, spec in WITNESSES.items():
        p = tuple(map(int, raw))
        groups = [tuple(map(int, word)) for word in spec]
        check_profile_graph(p, groups)
        for q in (5, 7, 25):
            for _ in range(120):
                weights = []
                for _ in range(7):
                    scale = rng.choice((1, 5)) if q == 25 else 1
                    u = v = 0
                    while u == v == 0:
                        u = rng.randrange(q//scale)*scale
                        v = rng.randrange(q//scale)*scale
                    weights.append((u, v))
                test_weights(p, groups, weights, q)
                trials += 1
    print(f"{dict(sorted(counts.items()))} terminal label profiles, {len(canonical)} orbits")
    print(f"{trials} independent sign replays; every universal graph test passed")


if __name__ == "__main__":
    main()
