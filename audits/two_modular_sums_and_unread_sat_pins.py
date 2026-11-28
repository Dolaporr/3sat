"""Check lifted additive collisions, adaptive certificates and proper DIMACS pins."""

from itertools import product


def residue(weights, bits, modulus):
    return tuple(sum(a[j] for i, a in enumerate(weights) if bits >> i & 1) % modulus
                 for j in range(2))


def check_sharp_tail(q):
    reachable = {(0, 0)}
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        for _ in range(q - 1):
            reachable |= {(u + dx, v + dy) for u, v in reachable}
    assert len(reachable) == (2 * q - 1) ** 2
    low_zero = {(u, v) for u, v in reachable if u % q == v % q == 0}
    assert low_zero == {(0, 0)}
    extended = reachable | {(u + 1, v) for u, v in reachable}
    assert {(u, v) for u, v in extended if u % q == v % q == 0} == {(0, 0), (q, 0)}


def check_certificates(weights, q):
    """Compare the signed-sum safe sets with full equal-transcript certificates."""
    m = len(weights)
    masks = range(1 << m)
    low = [residue(weights, x, q) for x in masks]
    high = [residue(weights, x, q*q) for x in masks]
    positive = [x for x in masks if high[x] == (0, 0)]
    for x in positive:
        signed = [tuple((-v if x >> i & 1 else v) for v in a)
                  for i, a in enumerate(weights)]
        bad = [s for s in masks if residue(signed, s, q) == (0, 0)
               and residue(signed, s, q*q) != (0, 0)]
        for unread in masks:
            cofactor = all(high[y] == (0, 0) for y in masks
                           if ((x ^ y) & ~unread) == 0 and low[y] == low[x])
            assert cofactor == all((s & ~unread) != 0 for s in bad)


class PinTemplate:
    def __init__(self, weights, q):
        m = len(weights)
        self.pins = [10*i + 2 for i in range(m)]
        self.variables = self.pins[-1] + 1
        self.rows = []
        self.false0, self.false1, self.h, self.k = [self.fresh() for _ in range(4)]
        for d in (self.false0, self.false1):
            for s, t in product((-1, 1), repeat=2):
                self.rows.append((-d, s*self.h, t*self.k))
        for pin in self.pins:
            self.add(pin, pin + 1)
            self.add(-pin, -pin - 1)
        period = q*q
        for j in range(2):
            prev = [self.fresh() for _ in range(period)]
            for r, wire in enumerate(prev):
                self.add(wire if r == 0 else -wire)
            for i, a in enumerate(weights):
                x = self.pins[i] + 1
                after = [self.fresh() for _ in range(period)]
                for r, wire in enumerate(after):
                    off, on = prev[r], prev[(r-a[j]) % period]
                    self.add(x, -off, wire)
                    self.add(x, off, -wire)
                    self.add(-x, -on, wire)
                    self.add(-x, on, -wire)
                prev = after
            self.add(prev[0])

    def fresh(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        pad = (self.false0, self.false1)[:3-len(lits)]
        self.rows.append(lits + pad)

    def render(self, mask, spaces):
        lines = [f'p cnf {self.variables} {len(self.rows)+len(self.pins)}']
        for i, pin in enumerate(self.pins):
            token = str(pin + (mask >> i & 1))
            lines.append(token + ' '*spaces + f' {self.false0} {self.false1} 0')
        lines.extend(' '.join(map(str, row)) + ' 0' for row in self.rows)
        return ('\n'.join(lines) + '\n').encode('ascii')


def unit_solve(rows, assigned):
    """With the padding signs fixed, unit propagation decides these circuits."""
    while True:
        changed = False
        complete = True
        for row in rows:
            if any(assigned.get(abs(lit)) == (lit > 0) for lit in row):
                continue
            unresolved = [lit for lit in row if abs(lit) not in assigned]
            if not unresolved:
                return False
            complete = False
            if len(unresolved) == 1:
                lit = unresolved[0]
                assigned[abs(lit)] = lit > 0
                changed = True
        if complete:
            return True
        assert changed, 'propagation failed to decide the circuit'


def check_template(weights, q, masks):
    template = PinTemplate(weights, q)
    m = len(weights)
    n0 = len(template.render(0, 0))*8
    spaces = (n0+1).bit_length() + 2
    base = template.render(0, spaces)
    other = template.render((1 << m)-1, spaces)
    positions = [i for i, (a, b) in enumerate(zip(base, other)) if a != b]
    assert len(positions) == m and len(base) == len(other)
    assert all((base[i], other[i]) == (ord('2'), ord('3')) for i in positions)
    width = (len(base)*8-1).bit_length()
    assert all((b-a)*8 > width for a, b in zip(positions, positions[1:]))
    for mask in masks:
        encoded = template.render(mask, spaces)
        expected = bytearray(base)
        for i, offset in enumerate(positions):
            expected[offset] ^= (mask >> i) & 1
        assert encoded == expected
        header, *body = encoded.splitlines()
        _, fmt, v, c = header.split()
        assert fmt == b'cnf' and int(c) == len(body)
        rows = [tuple(map(int, line.split())) for line in body]
        assert all(len(row) == 4 and row[-1] == 0
                   and len({abs(lit) for lit in row[:3]}) == 3
                   and all(1 <= abs(lit) <= int(v) for lit in row[:3]) for row in rows)
        rows = [row[:3] for row in rows]
        sat = residue(weights, mask, q*q) == (0, 0)
        for h, k in product((False, True), repeat=2):
            assert unit_solve(rows, {template.h: h, template.k: k}) == sat


if __name__ == '__main__':
    for modulus in (5, 7, 25):
        check_sharp_tail(modulus)
    weights = [(1, 2), (-1, -2), (3, 2), (2, 3), (23, 24), (2, 1)]
    check_certificates(weights, 5)
    check_template(weights, 5, range(1 << len(weights)))
    boundary = [(1, 0)]*4 + [(-1, 0)]*4 + [(0, 1)]*4 + [(0, -1)]*4 + [(1, 0)]
    lifted = 15 | (1 << 16)
    assert residue(boundary, lifted, 5) == (0, 0)
    assert residue(boundary, lifted, 25) == (5, 0)
    check_template(boundary, 5, (0, 1, 17, lifted, lifted ^ 17, (1 << 17)-1))
    print('Sharp tails q=5,7,25; signed certificates; 70 proper DIMACS files and all four padding assignments verified.')
