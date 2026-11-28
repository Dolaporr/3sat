"""Audit the F23 neighbor-insertion rule and its filtered edge language."""

from itertools import pairwise, product

P = 23
START, A, B, AX, BX = 1, 16, 8, 6, 12
LEFT = (5, 19)
RIGHT = (10, 11)
ALLOWED = {START, A, B, *LEFT, *RIGHT}


def insert(a, b):
    return (7 * b - 6 * a + 9) % P


def split(g):
    first = (7 * g + 9) % P
    return first, (g - first) % P


def differences(vertices):
    return tuple((b - a) % P for a, b in pairwise(vertices))


def productive_closure():
    productive = ALLOWED.copy()
    layers = []
    while True:
        added = {g for g in range(P) if set(split(g)) <= productive} - productive
        if not added:
            return productive, layers
        layers.append(added)
        productive |= added


def filtered_projection(vertices):
    edges = differences(vertices)
    if not set(edges) <= ALLOWED:
        return None
    chosen = tuple(x for x in edges if x in LEFT or x in RIGHT)
    first_right = next((i for i, x in enumerate(chosen) if x in RIGHT), len(chosen))
    if any(x in LEFT for x in chosen[first_right:]):
        return None
    return chosen


def main():
    for a, b in product(range(P), repeat=2):
        assert differences((a, insert(a, b), b)) == split((b - a) % P)
    productive, layers = productive_closure()
    assert layers == [{AX, BX, 13}]
    expected_splits = {
        START: (A, B), A: (AX, RIGHT[0]), AX: (LEFT[0], START),
        B: (LEFT[1], BX), BX: (START, RIGHT[1]), 13: (B, LEFT[0]),
    }
    assert {g: split(g) for g in productive if set(split(g)) <= productive} == expected_splits

    # Expand actual vertices. Interleavings and alternative insertion histories
    # deduplicate only when they produce an identical complete word.
    frontier = {(0, 1)}
    observed = set()
    histories = 0
    for edge_count in range(1, 11):
        histories += len(frontier)
        for vertices in frontier:
            projection = filtered_projection(vertices)
            if projection is not None:
                observed.add(projection)
        if edge_count < 10:
            frontier = {
                word[:i + 1] + (insert(word[i], word[i + 1]),) + word[i + 1:]
                for word in frontier for i in range(edge_count)
            }

    expected = {
        tuple(LEFT[i] for i in bits) + tuple(RIGHT[i] for i in reversed(bits))
        for length in range(4) for bits in product(range(2), repeat=length)
    }
    assert observed == expected
    print(f'529 vertex pairs and all 23 productive tests passed. '
          f'{histories} vertex words through ten edges gave all {len(expected)} typed mirrors.')


if __name__ == '__main__':
    main()
