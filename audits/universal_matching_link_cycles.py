"""Check existential projection and common auxiliary extensions on a small wiring."""

from itertools import combinations, product
from random import Random


TERMINAL_GROUPS = ((1, 2, 3), (4, 5, 6))
TERMINALS = tuple(range(1, 7))
LEAVES = tuple(range(7, 11))


def route(a, b):
    u, v = (7, 8) if a < b else (9, 10)
    return [(-a, b, u), (-a, -u, v), (-a, -v, b)]


def scope(row):
    return tuple(sorted(abs(lit) for lit in row))


def compile_rows(names, signs):
    wiring = set(TERMINAL_GROUPS)
    wiring.update(combinations(LEAVES, 3))
    for a, b in product(TERMINALS, repeat=2):
        if a != b:
            wiring.update(scope(row) for row in route(a, b))
    signed = {}
    for group in TERMINAL_GROUPS:
        signed[group] = tuple(terminal * signs[terminal - 1] for terminal in group)
    for name in set(names):
        copies = [a for a in TERMINALS if names[a - 1] == name]
        if len(copies) < 2:
            continue
        for a, b in zip(copies, copies[1:] + copies[:1]):
            for row in route(a, b):
                assert scope(row) not in signed
                signed[scope(row)] = row
    for unused in wiring - signed.keys():
        assert set(unused) & set(LEAVES)
        signed[unused] = unused
    return list(signed.values())


def satisfying_assignments(rows, variables):
    # A bitset permits independent exhaustive tests of every truth assignment.
    count = 1 << variables
    all_models = (1 << count) - 1
    columns = [
        sum(1 << bits for bits in range(count) if bits & (1 << i))
        for i in range(variables)
    ]
    accepted = all_models
    for row in rows:
        allowed = 0
        for lit in row:
            col = columns[abs(lit) - 1]
            allowed |= col if lit > 0 else all_models ^ col
        accepted &= allowed
    return accepted


def check_case(names, signs):
    rows = compile_rows(names, signs)
    models = satisfying_assignments(rows, len(TERMINALS) + len(LEAVES))
    masks = (1 << len(TERMINALS)) - 1
    for bits in range(masks + 1):
        valid = all(
            ((bits >> i) ^ (bits >> j)) & 1 == 0
            for i in range(len(names)) for j in range(i) if names[i] == names[j]
        ) and all(
            any(bool(bits & (1 << (a - 1))) == (signs[a - 1] > 0) for a in group)
            for group in TERMINAL_GROUPS
        )
        has_extension = any(
            models & (1 << (bits + (aux << len(TERMINALS))))
            for aux in range(1 << len(LEAVES))
        )
        all_leaves_true = bool(models & (1 << (bits + (15 << len(TERMINALS)))))
        assert valid == has_extension == all_leaves_true
        if valid:
            witness = bits + (15 << len(TERMINALS))
            for row in rows:
                true_count = sum(bool(witness & (1 << (abs(lit) - 1))) == (lit > 0)
                                 for lit in row)
                if true_count % 2 == 0:
                    assert any(abs(lit) in TERMINALS for lit in row)


if __name__ == "__main__":
    rng = Random(20261129)
    patterns = [(1, 1, 1, 1, 1, 1), (1, 2, 3, 1, 2, 3), (1, 2, 3, 4, 5, 6)]
    for names in patterns:
        for signs in product((-1, 1), repeat=6):
            check_case(names, signs)
    for _ in range(200):
        names = [rng.randrange(4) for _ in TERMINALS]
        signs = [rng.choice((-1, 1)) for _ in TERMINALS]
        check_case(names, signs)
    print("Exhausted 1,024 assignments per instance on 392 template/sign combinations.")
