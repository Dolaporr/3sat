"""Check exact one-trace bounds for the residue abstraction in the companion note."""
import json
from collections import deque
from itertools import permutations, product
from operator import add, sub


def reverse_sub(p, x):
    return x - p


def orbit_bound(exceptional, modulus, op):
    if op != reverse_sub:
        return min(modulus, len(exceptional) + 1)
    covered = exceptional | {-p % modulus for p in exceptional}
    outside = set(range(modulus)) - covered
    return len(covered) + max((len({p, -p % modulus}) for p in outside), default=0)


def max_trace(modulus, op, starts, replies_at):
    """Keep the visited mask in the state so incompatible runs never merge."""
    queue = deque((p, 1 << p) for p in starts)
    seen = set(queue)
    best = 0
    while queue:
        p, mask = queue.popleft()
        best = max(best, mask.bit_count())
        for x in replies_at[p]:
            q = op(p, x) % modulus
            state = q, mask | (1 << q)
            if state not in seen:
                seen.add(state)
                queue.append(state)
    return best


def concrete(order, op, markers, width, scratch=None):
    """Execute through the first repeated full state, with a periodic base of 0 mod 8."""
    size = 1 << width
    memory = bytearray(8 * (i % (size // 8)) for i in range(size))
    p = x = pc = 0
    loaded = set()
    states = set()
    while (pc, p, x, bytes(memory)) not in states:
        states.add((pc, p, x, bytes(memory)))
        site = order[pc]
        if site == "L":
            loaded.add(p % 8)
            x = memory[p]
        elif site == "A":
            p = op(p, x) % size
        else:
            target = scratch if site == "1" and scratch is not None else x
            memory[target] = markers[int(site)]
        pc = (pc + 1) % len(order)
    return loaded


def main():
    ops = (add, sub, reverse_sub)
    for mask, op in product(range(256), ops):
        exceptional = {p for p in range(8) if mask & (1 << p)}
        replies = [range(8) if p in exceptional else (0,) for p in range(8)]
        assert max_trace(8, op, range(8), replies) == orbit_bound(exceptional, 8, op)
    mixed_bounds = {}
    for u, v, c, op in product(range(8), range(8), range(8), ops):
        # The indirect STORE writes u through x. Only the fixed STORE writes v.
        replies = [{0} for _ in range(8)]
        for residue in {0, u, v}:
            replies[residue].add(u)
        replies[c].add(v)
        mixed_bounds[u, v, c, op] = max_trace(8, op, [0], replies)
    maxima = {op.__name__: max(value for (*_, f), value in mixed_bounds.items() if f == op)
              for op in ops}
    assert max(maxima.values()) < 8
    runs = 0
    for width, order, op, markers in product((3, 4), permutations("AL01"), ops,
                                             product(range(8), repeat=2)):
        loaded = concrete(order, op, markers, width)
        assert len(loaded) <= orbit_bound({0, *markers}, 8, op) < 8
        runs += 1
    mixed_runs = 0
    for order, op, (u, v), c in product(permutations("AL01"), ops,
                                       product(range(8), repeat=2), range(8)):
        loaded = concrete(order, op, (u, v), 4, c)
        assert len(loaded) <= mixed_bounds[u, v, c, op]
        mixed_runs += 1
    path = [0, 1, 7, 1, 2, 6, 2, 3, 5, 3, 4]
    for p, q in zip(path, path[1:]):
        assert p in {0, 1, 2, 3} or q == -p % 8
    assert set(path) == set(range(8))
    print(json.dumps(dict(abstract_checks=768, concrete_runs=runs,
                          mixed_checks=len(mixed_bounds), mixed_runs=mixed_runs,
                          mixed_maxima=maxima, four_exception_counterexample=path), sort_keys=True))


if __name__ == "__main__":
    main()
