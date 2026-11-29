"""Check opposite Boolean verdicts and equal corank on cubic incidence covers."""

from collections import Counter, deque
from itertools import combinations


ROWS = (
    (0, 6, 8), (1, 3, 5), (0, 2, 10), (3, 7, 9),
    (1, 4, 6), (4, 5, 7), (6, 10, 11), (2, 7, 8),
    (5, 8, 11), (1, 2, 9), (4, 9, 10), (0, 3, 11),
)
RIGHT = (-5, -11, 10, 7, 4, 4, 7, -8, -2, 1, -5, -2)
LEFT = (1, 1, -2, -2, -2, 1, 1, 1, -2, 1, 1, 1)
VOLTAGES = (
    (12, 1, 2), (2, 2, 0), (0, 3, 10), (8, 12, 6),
    (9, 11, 11), (9, 6, 7), (8, 4, 9), (1, 7, 9),
    (6, 4, 8), (4, 4, 7), (3, 0, 9), (7, 1, 0),
)


def transpose(rows):
    columns = [[] for _ in rows]
    for i, row in enumerate(rows):
        for j in row:
            columns[j].append(i)
    return columns


def product(rows, vector):
    return [sum(vector[j] for j in row) for row in rows]


def binary_solutions(rows):
    masks = [sum(1 << j for j in row) for row in rows]
    return [assignment for assignment in range(1 << len(rows))
            if all((row & assignment).bit_count() == 1 for row in masks)]


def mod_rank(rows, prime):
    dimension = len(rows)
    matrix = [[int(j in row) for j in range(dimension)] for row in rows]
    rank = 0
    for column in range(dimension):
        pivot = next((i for i in range(rank, dimension) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        inverse = pow(matrix[rank][column], -1, prime)
        for i in range(rank + 1, dimension):
            factor = matrix[i][column] * inverse % prime
            if factor:
                for j in range(column, dimension):
                    matrix[i][j] = (matrix[i][j] - factor * matrix[rank][j]) % prime
        rank += 1
    return rank


def incidence_graph(rows):
    dimension = len(rows)
    graph = [[] for _ in range(2 * dimension)]
    for i, row in enumerate(rows):
        for j in row:
            graph[i].append(dimension + j)
            graph[dimension + j].append(i)
    return graph


def connected_girth(rows):
    graph = incidence_graph(rows)
    best = len(graph) + 1
    for root in range(len(graph)):
        parent = {root: None}
        depth = {root: 0}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u in graph[v]:
                if u not in depth:
                    parent[u], depth[u] = v, depth[v] + 1
                    queue.append(u)
                elif parent[v] != u:
                    best = min(best, depth[v] + depth[u] + 1)
        assert len(depth) == len(graph)
    return best


def lift(rows, voltages, sheets):
    return [
        tuple(sheets * j + (sheet + shift) % sheets for j, shift in zip(row, shifts))
        for row, shifts in zip(rows, voltages) for sheet in range(sheets)
    ]


def check(rows, right, left, girth):
    dimension = len(rows)
    assert all(len(row) == len(set(row)) == 3 for row in rows)
    assert Counter(j for row in rows for j in row) == {j: 3 for j in range(dimension)}
    assert connected_girth(rows) == girth
    assert product(rows, right) == [0] * dimension
    assert product(transpose(rows), left) == [0] * dimension
    for table, kernel in ((rows, right), (transpose(rows), left)):
        assert all(v % 3 == 1 for v in kernel)
        assert product(table, [(1 - v) // 3 for v in kernel]) == [1] * dimension
    assert set(left) == {1, -2} and len(set(right)) > 2
    assert mod_rank(rows, 53) == dimension - 1
    print(f'{dimension} × {dimension}, girth {girth}, rank modulo 53 = {dimension - 1}')


def two_dimensional_example():
    # Index groups as J, A[0..3], B[0..3], U[0..5] and V[0..5].
    edges = ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5))
    colors = (1, 0, 3, 2, 1, 3, 0, 3, 2)
    rows = [(0, 1 + i, 5 + i) for i in range(3)]
    rows += [(5 + c, 9 + u, 9 + v) for c, (u, v) in zip(colors, edges)]
    rows += [(1 + c, 15 + u, 15 + v) for c, (u, v) in zip(colors, edges)]
    assert all(len(set(r)) == 3 for r in rows + transpose(rows))
    assert connected_girth(rows) == 6 and mod_rank(rows, 53) == 19

    # Work with twice the kernel coordinates, avoiding fractional intermediate values.
    coords = [(2, 2)] + [(2, -4)] * 4 + [(-4, 2)] * 4 + [(2, -1)] * 6 + [(-1, 2)] * 6
    for column in zip(*coords):
        assert product(rows, column) == [0] * len(rows)
    mean = [-x-y for x, y in coords]
    assert product(rows, mean) == [0] * len(rows)
    assert product(rows, [-1] + [1]*8 + [0]*12) == [1] * len(rows)
    second_times_four = [[-x*v-y*u for u, v in coords] for x, y in coords]
    for i, col in enumerate(zip(*second_times_four)):
        assert product(rows, col) == [0] * len(rows)
        assert col[i] == 4 * (mean[i] + 2)
    assert mean[0] == -4

    expected = {(1, 9, 10, 11, 18, 19, 20)}
    for table, answers in ((rows, set()), (transpose(rows), expected)):
        # Summing the 21 row equations forces every Boolean solution to have weight seven.
        masks = [sum(1 << j for j in row) for row in table]
        solutions = set()
        for support in combinations(range(21), 7):
            assignment = sum(1 << i for i in support)
            if all((mask & assignment).bit_count() == 1 for mask in masks):
                solutions.add(support)
        assert solutions == answers
    print('21 × 21, rank 19, 0 vs 1 Boolean solutions, degree-two equalities feasible')


if __name__ == '__main__':
    check(ROWS, RIGHT, LEFT, 6)
    assert binary_solutions(ROWS) == []
    assert binary_solutions(transpose(ROWS)) == [sum(1 << i for i in (2, 3, 4, 8))]
    print('Boolean solutions by exhaustive enumeration: 0 on the rows, 1 on their transpose')
    sheets = 13
    check(lift(ROWS, VOLTAGES, sheets),
          [v for v in RIGHT for _ in range(sheets)],
          [v for v in LEFT for _ in range(sheets)], 8)

    two_dimensional_example()
