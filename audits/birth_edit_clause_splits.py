"""Compile each target signed triple using only one new-child sign edit per step."""
from itertools import product


def split_to(old, target):
    desired = {abs(i): i for i in target}
    leaves = [old]
    history = []
    while True:
        bad = [(i, x) for i, row in enumerate(leaves) for x in row
               if abs(x) in desired and x != desired[abs(x)]]
        if not bad:
            return leaves, history
        i, a = bad[0]
        remaining = [x for x in leaves[i] if x != a]
        pending = [x for x in remaining if abs(x) not in desired]
        b = pending[0] if pending else remaining[0]
        c = next(x for x in remaining if x != b)
        t = 4 + len(history)
        new = [(-a, b, t), (-t, b, c)]
        assert sum(x != y for row, honest in zip(new, [(a, b, t), (-t, b, c)])
                   for x, y in zip(row, honest)) == 1
        history.append((leaves[i], new, t))
        leaves[i:i+1] = new


def truth(rows, bits):
    return all(any(bits[abs(x) - 1] == (x > 0) for x in row) for row in rows)


def main():
    checked = max_steps = 0
    for signs in product((1, -1), repeat=3):
        old = tuple((i + 1)*sign for i, sign in enumerate(signs))
        for wanted in product((1, -1), repeat=3):
            target = tuple((i + 1)*sign for i, sign in enumerate(wanted))
            leaves, history = split_to(old, target)
            max_steps = max(max_steps, len(history))
            assert len(history) <= 4 and len(leaves) == len(history) + 1
            for bits in product((False, True), repeat=3):
                accepted = any(truth(leaves, bits + other)
                               for other in product((False, True), repeat=len(history)))
                assert accepted == truth([target], bits)
                checked += 1
    print(f"{checked} original and target signs and input assignments, maximum {max_steps} edits")


if __name__ == "__main__":
    main()
