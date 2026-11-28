"""Count every extension of the planted zero model on small proper DIMACS files."""

from functools import lru_cache
from itertools import combinations, product


def proper_file(core, switches=1, spacing=0):
    names = sorted({abs(literal) for clause in core for literal in clause})
    rank = {name: i for i, name in enumerate(names, 1)}
    clauses = []
    for forbidden in range(1, 8):
        clauses.append(tuple(-var if forbidden & (1 << i) else var
                             for i, var in enumerate((1, 2, 7))))
    clauses.extend([(-6, 1, 2), (-3, 4, 1), (-4, 3, 1), (-5, 4, 1)])
    for i in rank.values():
        p, n = 2 * i + 6, 2 * i + 7
        clauses.extend([(-p, 4, 1), (-n, 4, 1), (-4, p, n), (-p, -n, 1)])
    for clause in core:
        clauses.append(tuple(-(2 * rank[abs(lit)] + 6 + (lit < 0)) for lit in clause))
    header = f"p cnf {7 + 2 * len(names)} {len(clauses) + switches}\n"
    text = bytearray(header.encode())
    for clause in clauses:
        text.extend((" ".join(map(str, clause)) + " 0\n").encode())
    controls = []
    for _ in range(switches):
        text.extend(b" " * spacing)
        controls.append(len(text) + 4)
        text.extend(b"-4 -7 1 0\n")
    return text, controls


def parse(data):
    header, *lines = data.decode().splitlines()
    _, kind, variables, count = header.split()
    assert kind == "cnf" and len(lines) == int(count)
    clauses = []
    for line in lines:
        a, b, c, zero = map(int, line.split())
        clause = (a, b, c)
        assert zero == 0 and len({abs(i) for i in clause}) == 3
        assert min(clause) < 0
        clauses.append(clause)
    used = {abs(i) for clause in clauses for i in clause}
    assert used == set(range(1, int(variables) + 1))
    return int(variables), clauses


@lru_cache(maxsize=None)
def column(variables, name):
    # Bit j records whether assignment j sets this variable true.
    half = 1 << (name - 1)
    row = ((1 << half) - 1) << half
    length = 2 * half
    while length < 1 << variables:
        row |= row << length
        length *= 2
    return row


def satisfying_table(data):
    variables, clauses = parse(data)
    universe = (1 << (1 << variables)) - 1
    table = universe
    for clause in clauses:
        covered = 0
        for literal in clause:
            ones = column(variables, abs(literal))
            covered |= ones if literal > 0 else universe ^ ones
        table &= covered
    return table


def predicted_table(core):
    names = sorted({abs(lit) for clause in core for lit in clause})
    result = 1  # The planted all-zero assignment.
    for values in product((0, 1), repeat=len(names)):
        assignment = dict(zip(names, values))
        if all(any(assignment[abs(lit)] == (lit > 0) for lit in clause)
               for clause in core):
            target = (1 << 2) | (1 << 3)  # d and b are true.
            for i, value in enumerate(values, 1):
                target |= 1 << (2 * i + 5 + value)
            result |= (1 << target) | (1 << (target | (1 << 4)))
    return result


def check(core, switches=1, spacing=0):
    original, controls = proper_file(core, switches, spacing)
    actual = satisfying_table(original)
    assert actual == predicted_table(core)
    assert actual.bit_count() == 1 or actual.bit_count() >= 3
    for pos in controls:
        assert original[pos] == ord("7")
        edited = bytearray(original)
        edited[pos] ^= 4
        assert edited[pos] == ord("3") and satisfying_table(edited) == 1
    return controls, len(original) * 8


def main():
    clauses = [tuple(sign * n for sign, n in zip(signs, (3, 91, 1047)))
               for signs in product((-1, 1), repeat=3)]
    cores = [core for k in range(9) for core in combinations(clauses, k)]
    cores.extend([tuple(clauses[:1] * 12), ((9, -2, 15), (10000, 9, -15))])
    for core in cores:
        check(core)
    controls, bits = check([clauses[0]], 19, 83)
    width = 16 * (((bits + 1).bit_length() + 15) // 16)
    assert len({8 * pos // width for pos in controls}) == len(controls)
    print(f"{len(cores)} original DIMACS model tables and one-bit closing edits checked")
    print(f"{len(controls)} distinct native words individually close the same open file")


if __name__ == "__main__":
    main()
