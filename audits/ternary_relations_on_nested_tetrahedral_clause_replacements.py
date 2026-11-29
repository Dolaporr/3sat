"""Exhaust a fixed ternary replacement tree and reconstruct signed DIMACS witnesses."""

import argparse
import sys


SCOPES = ((0, 1, 3), (0, 2, 3), (1, 2, 3))
PARITIES = {105, 150}


def lift(relation, scope):
    result = 0
    for row in range(16):
        local = sum(((row >> variable) & 1) << i for i, variable in enumerate(scope))
        result |= ((relation >> local) & 1) << row
    return result


def next_witnesses(relations):
    tables = [[(lift(r, scope), r) for r in sorted(relations)] for scope in SCOPES]
    pairs = {}
    for left, left_mask in tables[0]:
        for middle, middle_mask in tables[1]:
            pairs.setdefault(left & middle, (left_mask, middle_mask))

    witnesses = {}
    for pair, children in pairs.items():
        for right, right_mask in tables[2]:
            joint = pair & right
            parent = (joint | (joint >> 8)) & 255
            if parent not in witnesses:
                witnesses[parent] = (*children, right_mask)
    return witnesses


def build_formula(levels, depth, target):
    next_variable = 4
    clauses = []

    def visit(level, mask, terminals):
        nonlocal next_variable
        if level == 0:
            forbidden = 255 ^ mask
            assert forbidden.bit_count() == 1
            row = forbidden.bit_length() - 1
            clauses.append(tuple(-v if row & (1 << i) else v
                                 for i, v in enumerate(terminals)))
            return
        hidden = next_variable
        next_variable += 1
        variables = (*terminals, hidden)
        for child, scope in zip(levels[level][mask], SCOPES):
            visit(level - 1, child, tuple(variables[i] for i in scope))

    visit(depth, target, (1, 2, 3))
    return next_variable - 1, clauses


def truth_columns(variables):
    row_count = 1 << variables
    universe = (1 << row_count) - 1
    positive = {}
    for v in range(1, variables + 1):
        run = 1 << (v - 1)
        positive[v] = (universe // ((1 << run) + 1)) << run
    return universe, positive


def projected_relation(clauses, universe, positive, terminal_classes):
    accepted = universe
    for clause in clauses:
        satisfied = 0
        for literal in clause:
            column = positive[abs(literal)]
            satisfied |= column if literal > 0 else (universe ^ column)
        accepted &= satisfied
    return sum(bool(accepted & group) << i for i, group in enumerate(terminal_classes))


def four_faces(target, levels):
    # On (a,b,u) and (a,b,v) the intersection should induce the target after u=v=c.
    extra = (255 ^ target) & -(255 ^ target)
    if target in PARITIES:
        left, right = target | extra, 255 ^ extra
    else:
        left, right = target, 255
    equality = 195  # The second and third coordinates agree.
    scopes = ((1, 2, 4), (1, 2, 5), (1, 3, 4), (2, 3, 5))
    factors = tuple(zip((3, 1, 2, 2), (left, right, equality, equality), scopes))
    clauses = []
    next_variable = 6
    projected = 0
    for row in range(32):
        if all(mask & (1 << sum(((row >> (v - 1)) & 1) << j
                                for j, v in enumerate(scope)))
               for _, mask, scope in factors):
            projected |= 1 << (row & 7)
    assert projected == target
    for depth, mask, scope in factors:
        variables, child = build_formula(levels, depth, mask)
        renaming = (0, *scope, *range(next_variable, next_variable + variables - 3))
        next_variable += variables - 3
        for clause in child:
            clauses.append(tuple(renaming[v] if v > 0 else -renaming[-v] for v in clause))
    assert next_variable - 1 == 27 and len(clauses) == 48
    return next_variable - 1, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mask", type=int, choices=range(256), metavar="0..255",
                        help="emit a witness as ordinary DIMACS on stdout")
    parser.add_argument("--four-faces", action="store_true",
                        help="emit the 48-clause four-scope witness, including for parity")
    args = parser.parse_args()
    leaves = {255 ^ (1 << row): None for row in range(8)}
    levels = [leaves]
    for _ in range(4):
        levels.append(next_witnesses(levels[-1]))
    assert [len(level) for level in levels] == [8, 21, 141, 254, 254]
    assert set(levels[3]) == set(levels[4]) == set(range(256)) - PARITIES

    for depth in range(4):
        expected_variables = 3 + (3**depth - 1) // 2
        universe, positive = truth_columns(expected_variables)
        terminal_classes = []
        for row in range(8):
            group = universe
            for i in range(3):
                column = positive[i + 1]
                group &= column if row & (1 << i) else universe ^ column
            terminal_classes.append(group)
        for target in levels[depth]:
            variables, clauses = build_formula(levels, depth, target)
            assert variables == expected_variables and len(clauses) == 3**depth
            assert projected_relation(clauses, universe, positive, terminal_classes) == target
    for target in range(256):
        four_faces(target, levels)

    if args.mask is None:
        print("Depths 0 through 4: 8, 21, 141, 254, 254. Missing masks: 105, 150.")
        print("All 254 depth-three witnesses verified on all 65,536 full assignments.")
        print("Four-scope construction: all 256 tables verified by composing checked subtrees.")
    elif args.mask in PARITIES and not args.four_faces:
        print("This parity relation has no witness in the replacement family.", file=sys.stderr)
        return 1
    else:
        if args.four_faces:
            variables, clauses = four_faces(args.mask, levels)
        else:
            variables, clauses = build_formula(levels, 3, args.mask)
        print("c terminal order 1 2 3; bit index a + 2*b + 4*c")
        print(f"p cnf {variables} {len(clauses)}")
        for clause in clauses:
            print(*clause, 0)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
