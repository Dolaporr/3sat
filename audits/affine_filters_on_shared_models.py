"""Exhaust honest shared model sets, affine filters, ranks, and a free-bit extension."""

from functools import cache
from itertools import product

from opposite_dense_clock_audit import Circuit, block_product, dot, exact_sat


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def translate(flat, value):
    return sum(1 << (point ^ value) for point in members(flat))


@cache
def affine_flats(h):
    """Generate linear spans, then all their translates, including the empty filter."""
    count = 1 << h
    spaces = {1}
    pending = [1]
    while pending:
        flat = pending.pop()
        for point in range(count):
            if not flat >> point & 1:
                larger = flat | translate(flat, point)
                if larger not in spaces:
                    spaces.add(larger)
                    pending.append(larger)
    return (0, *sorted({translate(flat, offset) for flat in spaces for offset in range(count)}))


@cache
def dimension(points):
    pivot, *rest = members(points)
    span = {0}
    for point in rest:
        delta = point ^ pivot
        if delta not in span:
            span.update([d ^ delta for d in span])
    return len(span).bit_length() - 1


def traces_and_counts(points, h):
    traces = sorted({points & flat for flat in affine_flats(h)}, key=int.bit_count)
    counts = [0] * (h + 1)
    for trace in traces[1:]:
        counts[dimension(trace)] += 1
    return traces, counts


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            col = row.bit_length() - 1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    return len(pivots)


def check_model_set(points, h):
    traces, counts = traces_and_counts(points, h)
    size = len(traces)
    rows = [sum(1 << j for j, right in enumerate(traces) if left & right) for left in traces]
    assert binary_rank(rows) == size - 1
    assert binary_rank(row ^ ((1 << size) - 1) for row in rows) == size

    mu = {0: 1}
    for trace in traces[1:]:
        mu[trace] = -sum(weight for smaller, weight in mu.items() if smaller & trace == smaller)
        assert mu[trace] % 2 == 1

    expanded = points | points << (1 << h)
    _, enlarged = traces_and_counts(expanded, h + 1)
    for j, actual in enumerate(enlarged):
        graphs = (1 << (j + 1)) * counts[j] if j <= h else 0
        cylinders = counts[j - 1] if j else 0
        assert actual == graphs + cylinders

    model_count = points.bit_count()
    if model_count:
        k = model_count.bit_length() - 1
        _, minimum = traces_and_counts((1 << (1 << k)) - 1, k)
        assert all(actual >= lower for actual, lower in zip(counts, minimum))


def append_filter(net, variables, flat):
    if not flat:
        net.add()
        return
    rhs = {}
    for row in range(1, 1 << len(variables)):
        values = {dot(row, x) for x in members(flat)}
        if len(values) == 1:
            rhs[row] = values.pop()
    outputs = block_product(net, variables, rhs, 2)
    for wire, bit in zip(outputs, rhs.values()):
        net.add(wire if bit else -wire)


def check_files():
    h = 2
    number = 0
    for core, left, right in product(range(1 << (1 << h)), affine_flats(h), affine_flats(h)):
        net = Circuit(True)
        variables = [net.fresh() for _ in range(h)]
        for point in range(1 << h):
            if not core >> point & 1:
                net.add(*(-var if point >> i & 1 else var for i, var in enumerate(variables)))
        append_filter(net, variables, left)
        append_filter(net, variables, right)
        assert exact_sat(net.bytes()) == bool(core & left & right)
        number += 1
    return number


if __name__ == "__main__":
    for h in range(4):
        for points in range(1 << (1 << h)):
            check_model_set(points, h)
        print(f"h={h}: all {1 << (1 << h)} model sets passed ranks, weights, growth, and minima")
    print(f"{check_files()} proper DIMACS files solved by DPLL")
