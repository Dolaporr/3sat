"""Verify the physical parity switches and the common late-row selection."""
from itertools import permutations, product
from random import Random

from hamming_verdict_projection_audit import dpll
from three_phase_revisit_audit import make_layers, physical_file


def xor_gate(left, right, out):
    return [(left, right, -out), (-left, -right, -out),
            (left, -right, out), (-left, right, out)]


def render(symbols, layers, switches, lists=None):
    old = physical_file(symbols, layers).splitlines()
    rows = [tuple((1 if lit > 0 else -1) * (10 * abs(lit) + 1)
                  for lit in map(int, line.split()[:-1])) for line in old[2:]]
    n = len(symbols)
    a = len(layers)
    first_gate = 7 + n * (1 + a * (1 << a))
    blocks = [[clause] for clause in rows[7:first_gate]]
    blocks.extend(rows[start:start + 10] for start in range(first_gate, len(rows)-1, 10))
    assert len(blocks) == n * (1 + a * (1 << a)) + a*n//3
    anchor, second = 11, 21
    trigger = anchor
    if lists is not None:
        # A true trigger must select one of two indices witnessing a mismatch.
        left, right = lists
        assert len(left) == len(right) == 2
        trigger = 15
        selectors = (16, 26)
        for names, sign in ((left, 1), (right, -1)):
            for selector, name in zip(selectors, names):
                blocks.append([(-trigger, -selector, sign * (10*name+4))])
        blocks.append([(-trigger, *selectors)])
    assert len(blocks) == len(switches)
    gid = max(abs(lit) for row in rows for lit in row) // 10 + 1
    parity = second
    for j, (block, bit) in enumerate(zip(blocks, switches), 1):
        zero, one = 10*j + 2, 10*j + 3
        out = 10*(gid+j) + 1
        block.extend([(zero + bit, anchor, second),
                      (zero, one, anchor), (-zero, -one, anchor)])
        block.extend(xor_gate(parity, one, out))
        parity = out
    last = rows[-1][0]
    blocks[-1].extend([(last, parity, trigger), (-last, -parity, trigger)])
    header_clauses = rows[:7]
    clauses = header_clauses + [clause for block in blocks for clause in block]
    highest = max(abs(lit) for row in clauses for lit in row)
    header = f"p cnf {highest} {len(clauses)}\n"
    def write_rows(items):
        return "".join(" ".join(map(str, (*row, 0))) + "\n" for row in items)
    slots = [header + write_rows(header_clauses)] + [write_rows(block) for block in blocks]
    h = 1
    while 512*h*len(slots) + 2 > 1 << h:
        h += 1
    width_bytes = 64*h
    assert all(len(s) <= width_bytes for s in slots)
    raw = b"".join(s.encode().ljust(width_bytes, b" ") for s in slots)
    assert (len(raw)*8 + 1).bit_length() == h
    return raw, width_bytes


def read_clauses(raw):
    lines = [line.split() for line in raw.splitlines() if line.strip()]
    magic, kind, variables, count = lines[0]
    assert magic == b"p" and kind == b"cnf"
    clauses = []
    for line in lines[1:]:
        a, b, c, end = map(int, line)
        assert end == 0 and len({abs(a), abs(b), abs(c)}) == 3
        assert 0 < min(map(abs, (a,b,c))) and max(map(abs, (a,b,c))) <= int(variables)
        clauses.append((a,b,c))
    assert len(clauses) == int(count)
    return clauses


def unit_result(clauses):
    # The seven printed anchor clauses exclude all assignments except 000.
    pending = clauses + [(-11,), (-21,), (-31,)]
    while pending:
        units = {c[0] for c in pending if len(c) == 1}
        assert units
        if any(-u in units for u in units):
            return False
        pending = [tuple(x for x in c if -x not in units)
                   for c in pending if units.isdisjoint(c)]
        if any(not c for c in pending):
            return False
    return True


def audit_merge():
    n, a = 3, 1
    layers = make_layers(n, a, 3)
    d = 10 + 5
    bases = flips_on_equal = flips_on_unequal = 0
    for left, right in product(product(range(2), repeat=2), repeat=2):
        for g in (0, 1):
            symbols = [g]*n
            switches = [0]*d
            raw, width = render(symbols, layers, switches, (left,right))
            assert dpll(read_clauses(raw)) == (left != right or bool(g))
            bases += 1
            for j in range(d):
                switches[j] = 1
                other, _ = render(symbols, layers, switches, (left,right))
                switches[j] = 0
                assert len(raw) == len(other)
                start, end = (j+1)*width, (j+2)*width
                assert raw[:start] == other[:start] and raw[end:] == other[end:]
                assert sum((x^y).bit_count() for x,y in zip(raw[start:end],other[start:end])) == 1
                assert dpll(read_clauses(other)) == (left != right or not g)
                if left == right:
                    flips_on_equal += 1
                else:
                    flips_on_unequal += 1
    return bases, flips_on_equal, flips_on_unequal


def audit_files():
    rng = Random(39389)
    bases = edits = symbol_edits = 0
    for n, lanes, samples in ((3, 1, 8), (3, 2, 5), (6, 1, 3)):
        layers = make_layers(n, lanes, 133)
        d = n*(1 + lanes*(1 << lanes)) + lanes*n//3
        for sample in range(samples):
            if lanes == 1 and n == 3:
                symbols = [(sample >> i) & 1 for i in range(n)]
            else:
                symbols = [rng.randrange(1 << lanes) for _ in range(n)]
            switches = [rng.randrange(2) for _ in range(d)]
            raw, width = render(symbols, layers, switches)
            base = (sum(switches) + sum(all(symbols[v] >> j & 1 for v in triple)
                    for j, layer in enumerate(layers) for triple in layer)) % 2
            assert dpll(read_clauses(raw)) == unit_result(read_clauses(raw)) == bool(base)
            bases += 1
            for j in range(d):
                changed = switches.copy()
                changed[j] ^= 1
                other, width2 = render(symbols, layers, changed)
                assert width2 == width and len(raw) == len(other)
                slot = slice((j+1)*width, (j+2)*width)
                assert raw[:slot.start] == other[:slot.start] and raw[slot.stop:] == other[slot.stop:]
                assert sum((x^y).bit_count() for x,y in zip(raw[slot],other[slot])) == 1
                assert dpll(read_clauses(other)) == unit_result(read_clauses(other)) == (not base)
                edits += 1
            for j in range(n):
                changed = symbols.copy()
                changed[j] ^= 1
                other, _ = render(changed, layers, switches)
                slot = slice((j+1)*width, (j+2)*width)
                assert raw[:slot.start] == other[:slot.start] and raw[slot.stop:] == other[slot.stop:]
                assert raw[slot] != other[slot]
                symbol_edits += 1
    return bases, edits, symbol_edits


def audit_orders():
    count = 0
    for d in range(1, 5):
        orders = list(permutations(range(d)))
        for r in range(1, 4):
            q = (d-1)//r
            for roster in product(orders, repeat=r):
                early = {i for order in roster for i in order[:q]}
                assert any(all(order.index(j) >= q for order in roster)
                           for j in set(range(d)) - early)
                count += 1
    return count


if __name__ == "__main__":
    bases, edits, symbols = audit_files()
    print(f"{bases} base DIMACS verdicts, {edits} single-bit opposite verdicts, "
          f"{symbols} localized symbol edits, {audit_orders()} discovery rosters")

    merged, equal, unequal = audit_merge()
    print(f"{merged} merged DIMACS cases, {equal} opposite edits on equal lists, "
          f"{unequal} preserved positive edits on unequal lists")
