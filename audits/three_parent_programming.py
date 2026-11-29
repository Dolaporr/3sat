"""Construct three-parent histories and independently compare all tested assignments."""
from itertools import product
from random import Random
from balanced_programmable_circuit_history import cube, names, pair, satisfy, truth


def same(row):
    return tuple(sorted(row))


class Instance:
    def __init__(self, strict):
        self.strict = strict
        self.counter = 0
        self.rows = []
        self.steps = 0
        self.carrier = {}
        self.record = {}

    def fresh(self):
        self.counter += 1
        return self.counter

    def add(self, rows):
        self.rows.extend(map(same, rows))

    def step(self, old, new):
        prev = names(self.rows)
        assert len(old) <= (4 if self.strict else 3)
        assert len(new) == len(old) + 1
        assert all(len(row) == len(names([row])) == 3 for row in old + new)
        for row in old:
            self.rows.remove(same(row))
        self.add(new)
        result = names(self.rows)
        assert result > prev and len(result - prev) == 1
        assert names(new) - names(old) == result - prev
        if self.strict:
            assert names(old) <= names(new)
        self.steps += 1

    def outside(self, c, e, t, reserve):
        h = self.fresh()
        prepared = [(c, e, h), (c, e, -t), (e, t, -h)]
        self.step(pair(c, e, t), prepared)
        v = self.fresh()
        first, second = (e, t, v), (e, -v, -h)
        self.step(prepared, pair(c, e, t) + [first, second])
        self.record[t] = first
        if reserve:
            self.carrier[abs(e)] = second

    def bank(self, guard, initial, final, selector, size):
        # Both initial and final names are part of the same fixed seed in every run.
        bank = [initial]
        tail = (guard, -initial, final)
        for _ in range(max(0, size-2)):
            n = self.fresh()
            new_tail = (guard, -n, final)
            self.step([tail], [(guard, tail[1], n), new_tail])
            tail = new_tail
            bank.append(n)
        bank.append(final)
        selectors = [selector]
        for a, b in zip(bank, bank[1:]):
            u = self.fresh()
            old = pair(guard, a, selectors[-1])
            self.step(old + [(guard, -a, b)], old + pair(guard, b, u))
            selectors.append(u)
        for x, t in zip(bank, selectors):
            self.outside(guard, x, t, True)
        return bank, dict(zip(bank, selectors))

    def retarget(self, c, e, d, s):
        _, a, b = self.carrier[s]
        u = self.fresh()
        recorded = [self.record[d]] if self.strict else []
        new_carrier = (s, a, u)
        self.step(pair(c, e, d) + [(s, a, b)] + recorded,
                  pair(c, e, s) + [new_carrier, (s, -u, b)] + recorded)
        self.carrier[s] = new_carrier


def loose_local_check(old, new):
    cols = sorted(names(old))
    fresh = sorted(names(new) - set(cols))
    op, np = set(), set()
    for data in product((False, True), repeat=len(cols)):
        record = dict(zip(cols, data))
        old_fails = [i for i, r in enumerate(old) if not truth([r], record)]
        if len(old_fails) == 1:
            op.add(old_fails[0])
        exists = False
        for additional in product((False, True), repeat=len(fresh)):
            record.update(zip(fresh, additional))
            new_fails = [i for i, r in enumerate(new) if not truth([r], record)]
            exists |= not new_fails
            if old_fails and len(new_fails) == 1:
                np.add(new_fails[0])
        assert exists == (not old_fails)
    assert len(op) == len(old) and len(np) == len(new)


def local_audit():
    c, e, t, h, u, s, a, b, v = range(1, 10)
    loose_local_check(pair(c, e, t) + [(-c, e, h)], pair(c, e, t) + pair(e, h, u))
    loose_local_check([(c, e, t)], [(c, e, h), (e, t, -h)])
    loose_local_check([(c, e, h), (c, e, -t), (e, t, -h)],
                      pair(c, e, t) + [(e, t, u), (e, -u, -h)])
    for recorded in ([], [(e, t, v)]):
        loose_local_check(pair(c, e, t)+[(s, a, b)] + recorded,
                          pair(c, e, s)+[(s, a, u), (s, -u, b)] + recorded)


def compile_formula(source, n, strict):
    f = Instance(strict)
    p, k, l = [f.fresh() for _ in range(3)]
    positive = [f.fresh() for _ in range(3)]
    negative = [f.fresh() for _ in range(3)]
    f.add(cube(p, k, l))
    for guard, (first, final, selector) in [(p, positive), (-p, negative)]:
        f.add(pair(guard, first, selector) + [(guard, -first, final)])
    xs, tx = f.bank(p, *positive, n)
    ys, ty = f.bank(-p, *negative, 2*len(source))
    changes = []

    def block(x, y, z):
        f.retarget(-p, y, ty[y], x)
        t = f.fresh()
        old = pair(p, x, tx[x])
        f.step(old+[(-p, x, y)], old+pair(x, y, t))
        f.outside(x, y, t, False)
        f.retarget(x, y, t, z)
        return [(-p, y, -x)] + pair(x, y, z)

    for i, clause in enumerate(source):
        l1, l2, l3 = [(1 if value > 0 else -1)*xs[abs(value)-1] for value in clause]
        a, b, c = map(abs, (l1, l2, l3))
        u, v = ys[2*i:2*i+2]
        changes.append((block(a, u, b), [(-p, -l1, u), (l1, -l2, u), (l1, l2, -u)]))
        changes.append((block(c, v, u), [(-p, l3, v), (l3, u, v), (l3, u, -v)]))
    for y in ys[2*len(source):]:
        changes.append((pair(-p, y, ty[y]), pair(p, y, ty[y])))
    assert satisfy(f.rows, {})
    signed = f.rows.copy()
    for old, new in changes:
        assert sorted(tuple(sorted(map(abs, r))) for r in old) == sorted(
            tuple(sorted(map(abs, r))) for r in new)
        for r in old:
            signed.remove(same(r))
        signed.extend(map(same, new))
    return signed, xs[:n], f.steps


def main():
    local_audit()
    formulas = [(3, [row]) for row in product((1,-1),(2,-2),(3,-3))]
    formulas += [(3, list(product((1,-1),(2,-2),(3,-3))))]
    rng = Random(3723)
    for _ in range(10):
        rows = []
        for _ in range(4):
            rows.append(tuple(x*rng.choice((-1,1)) for x in rng.sample(range(1,5),3)))
        formulas.append((4, rows))
    total = steps = 0
    for n, formula in formulas:
        for strict in (False, True):
            result, xs, k = compile_formula(formula, n, strict)
            steps += k
            for bits in product((False, True), repeat=n):
                assert satisfy(result, dict(zip(xs, bits))) == truth(
                    formula, dict(zip(range(1,n+1),bits)))
                total += 1
    print(f"strict and loose local projection and private failures passed; "
          f"{steps} actual balanced moves, {total} pinned SAT projections")


if __name__ == "__main__":
    main()
