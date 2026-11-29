"""Verify every local truth relation and construct actual signed balanced histories."""
from itertools import product
from random import Random


def pair(c, e, t):
    return [(c, e, t), (c, e, -t)]


def cube(x, y, z):
    return [(x, sy * y, sz * z) for sy, sz in product((1, -1), repeat=2)]


def names(rows):
    return {abs(x) for row in rows for x in row}


def truth(rows, values):
    return all(any(values[abs(x)] == (x > 0) for x in row) for row in rows)


def local_check(old, new):
    cols = sorted(names(old))
    fresh = sorted(names(new) - set(cols))
    assert len(fresh) <= 1 and set(cols) <= names(new)
    old_private, new_private = set(), set()
    for bits in product((False, True), repeat=len(cols)):
        vals = dict(zip(cols, bits))
        old_fails = [i for i, r in enumerate(old) if not truth([r], vals)]
        if len(old_fails) == 1:
            old_private.add(old_fails[0])
        accepts = False
        for bs in product((False, True), repeat=len(fresh)):
            vals.update(zip(fresh, bs))
            new_fails = [i for i, row in enumerate(new) if not truth([row], vals)]
            accepts |= not new_fails
            if old_fails and len(new_fails) == 1:
                new_private.add(new_fails[0])
        assert accepts == (not old_fails)
    assert len(old_private) == len(old) and len(new_private) == len(new)


def path_gear(g, a, b, c):
    return [(g, -a, b), (g, -b, a), (g, -b, c), (g, -c, b)]


def cycle_gear(g, a, b, c):
    return [(g, -a, b), (g, -b, c), (g, -c, a)]


def local_audit():
    c, e, t, h, u = range(1, 6)
    empty_slot = [(c, e, h), (c, e, -t), (e, t, -h)]
    local_check([(c, e, t)], [(c, e, h), (e, t, -h)])
    local_check(empty_slot, pair(c, e, u) + [(e, t, -h)])
    ref = [(u, 6, 7)]
    local_check(empty_slot + ref, pair(c, e, u) + [(e, t, -h)] + ref)
    local_check(pair(c, e, t) + [(c, -e, h)], pair(c, e, t) + pair(c, h, u))
    local_check(path_gear(1, 2, 3, 4), cycle_gear(1, 2, 3, 4))
    local_check(cycle_gear(1, 2, 3, 4), path_gear(1, 2, 3, 4))

    p, x, y, z, s, k, l = range(1, 8)
    retained = cube(-p, k, l) + [(s, 8, 9), (y, 10, -11), (z, 12, -13)]
    local_check(retained + pair(p, x, s), retained + cube(x, y, z))


class Instance:
    def __init__(self):
        self.next_id = 1
        self.rows = []
        self.steps = 0

    def new(self):
        i = self.next_id
        self.next_id += 1
        return i

    def add(self, rows):
        self.rows.extend(rows)

    def step(self, old, new):
        previous = names(self.rows)
        assert names(old) <= names(new) and len(new) == len(old) + 1
        assert all(len(r) == 3 and len(names([r])) == 3 for r in new)
        for r in old:
            self.rows.remove(r)
        self.add(new)
        current = names(self.rows)
        assert previous < current and len(current - previous) == 1
        assert names(new) - names(old) == current - previous
        self.steps += 1


def satisfy(rows, fixed):
    # Independent small DPLL. Each record is a tuple of signed integers.
    reduced = []
    for row in rows:
        if any(abs(x) in fixed and fixed[abs(x)] == (x > 0) for x in row):
            continue
        rest = tuple(x for x in row if abs(x) not in fixed)
        if not rest:
            return False
        reduced.append(rest)
    if not reduced:
        return True
    pivot = min(reduced, key=len)
    if len(pivot) == 1:
        return satisfy(reduced, {abs(pivot[0]): pivot[0] > 0})
    positive = {x for r in reduced for x in r if x > 0}
    negative = {-x for r in reduced for x in r if x < 0}
    pure = positive ^ negative
    if pure:
        return satisfy(reduced, {x: x in positive for x in pure})
    return any(satisfy(reduced, {abs(pivot[0]): b}) for b in (False, True))


def gates_on(x, y, z, table):
    return [tuple(-a if bit else a for a, bit in zip((x, y, z), (bad_x, b, c)))
            for b, c in product((0, 1), repeat=2)
            for bad_x in (1 - table[2*b+c],)]


def write_circuit(input_count, gates):
    f = Instance()
    p, source, target, first = [f.new() for _ in range(4)]
    s, a, b, k, l = [f.new() for _ in range(5)]
    ref = [(s, a, b)]
    pin_p = cube(-p, k, l)
    gear = [f.new() for _ in range(4)]
    driver = tuple(f.new() for _ in range(3))
    reservoirs = [[f.new() for _ in range(3)] for _ in range(2)]
    for c, e, t in reservoirs:
        f.add(pair(c, e, t))
    f.add(pair(p, source, first) + [(p, -source, target)] + ref + pin_p +
          path_gear(*gear) + [driver])
    initial_rows, initial_vars = len(f.rows), len(names(f.rows))

    # Inputs, circuit gates, unused helper, and final acceptance name.
    wires = [source]
    tail = (p, -source, target)
    size = input_count + len(gates) + 2
    for _ in range(size - 2):
        z = f.new()
        left, tail_next = (p, tail[1], z), (p, -z, target)
        f.step([tail], [left, tail_next])
        tail = tail_next
        wires.append(z)
    wires.append(target)
    selectors = [first]
    for i in range(size - 1):
        old = pair(p, wires[i], selectors[i])
        new_selector = f.new()
        f.step(old + [(p, -wires[i], wires[i+1])], old + pair(p, wires[i+1], new_selector))
        selectors.append(new_selector)
    carriers = {}
    for head, t in zip(wires, selectors):
        h = f.new()
        park = (head, t, -h)
        split = [(p, head, h), (p, head, -t), park]
        f.step(pair(p, head, t), split)
        v = f.new()
        ca, cb, cc = driver
        next_driver = (ca, cb, v)
        f.step(split + ref + [driver], pair(p, head, s) + [park] + ref +
               [next_driver, (-v, cb, cc)])
        driver = next_driver
        carriers[head] = park

    replacements = []
    helper, check = wires[-2:]
    instructions = [(wires[input_count + i], wires[left], wires[right], table)
                    for i, (left, right, table) in enumerate(gates)]
    out = wires[input_count + len(gates) - 1]
    instructions.append((check, out, helper, None))
    for x, y, z, table in instructions:
        assert len({x, y, z}) == 3
        pieces = []
        for r in reservoirs:
            c, e, t = r
            h = f.new()
            old = [(c, e, h), (c, e, -t), (e, t, -h)]
            f.step(pair(c, e, t), old)
            pieces.append((r, h, old))
        dense_old = pin_p + ref + [carriers[y], carriers[z]] + pair(p, x, s)
        dense_new = pin_p + ref + [carriers[y], carriers[z]] + cube(x, y, z)
        for i, (r, h, prepared) in enumerate(pieces):
            c, e, t = r
            u = f.new()
            next_r = pair(c, e, u) + [(e, t, -h)]
            if i == 0:
                f.step(dense_old + prepared + path_gear(*gear),
                       dense_new + next_r + cycle_gear(*gear))
            else:
                f.step(prepared + cycle_gear(*gear), next_r + path_gear(*gear))
            r[2] = u
        signed = cube(y, x, z) if table is None else gates_on(x, y, z, table)
        replacements.append((cube(x, y, z), signed))
    for wire in wires[:input_count] + [helper]:
        replacements.append((pair(p, wire, s), pair(-p, wire, s)))
    assert len(f.rows) == initial_rows + f.steps
    assert len(names(f.rows)) == initial_vars + f.steps
    assert satisfy(f.rows, {}), "honest construction must stay satisfiable"
    signed = f.rows.copy()
    for old, new in replacements:
        assert sorted(sorted(map(abs, row)) for row in old) == sorted(
            sorted(map(abs, row)) for row in new)
        for row in old:
            signed.remove(row)
        signed.extend(new)
    return signed, wires[:input_count], f.steps


def main():
    local_audit()
    circuits = [(2, [(0, 1, table)]) for table in product((0, 1), repeat=4)]
    rng = Random(24013)
    for _ in range(20):
        gates = []
        for i in range(4):
            left, right = rng.sample(range(3 + i), 2)
            table = tuple(rng.randrange(2) for _ in range(4))
            gates.append((left, right, table))
        circuits.append((3, gates))
    checked = steps = 0
    for inputs, gates in circuits:
        formula, wires, length = write_circuit(inputs, gates)
        steps += length
        for bits in product((0, 1), repeat=inputs):
            values = list(bits)
            for left, right, table in gates:
                values.append(table[2*values[left] + values[right]])
            assert satisfy(formula, dict(zip(wires, bits))) == bool(values[-1])
            checked += 1
    print("local projections and every single-row deletion passed")
    print(f"{len(circuits)} circuits, {steps} balanced physical moves, "
          f"{checked} pinned input assignments passed independent SAT search")


if __name__ == "__main__":
    main()
