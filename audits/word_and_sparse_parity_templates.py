"""Materialize low-defect AND templates and check the encoded SAT decision family."""

from itertools import product


BAD_AND = tuple(bits for bits in product(range(2), repeat=3)
                if bits[2] != (bits[0] & bits[1]))


class Formula:
    def __init__(self):
        self.rows = []
        self.variables = 4
        self.xors = []
        # Four parity equations, one on each triple, determine the four constants.
        self.constants = (0, 1, 0, 0)
        for omit in range(4):
            names = tuple(i + 1 for i in range(4) if i != omit)
            rhs = sum(self.constants[i - 1] for i in names) % 2
            self.xor3(names, rhs)

    def fresh(self):
        self.variables += 1
        return self.variables

    def xor3(self, names, rhs):
        assert len(set(names)) == 3
        for values in product(range(2), repeat=3):
            if sum(values) % 2 != rhs:
                self.rows.append(tuple(-x if v else x for x, v in zip(names, values)))

    def linear_output(self, names, offset):
        # The variable IDs 1 and 3 are distinct zeros.
        previous = 1
        for x in names:
            out = self.fresh()
            self.xor3((previous, x, out), 0)
            self.xors.append((out, previous, x, 0))
            previous = out
        out = self.fresh()
        self.xor3((previous, 3, out), offset)
        self.xors.append((out, previous, 3, offset))
        return out


def and_tuple(gray, width):
    mask = (1 << width) - 1
    x, y = gray & mask, gray >> width
    return [((word >> bit) & 1) for word in (x, y, x & y) for bit in range(width)]


def build_block(formula, width):
    size = 4 ** width
    chain = [1] + [formula.fresh() for _ in range(size - 1)] + [2]
    for p, next_p in zip(chain, chain[1:]):
        formula.rows.append((-p, next_p, 3))
    choices = [and_tuple(i ^ (i >> 1), width) for i in range(size)]
    toggles = [[] for _ in choices[0]]
    for j, (left, right) in enumerate(zip(choices, choices[1:]), start=1):
        for col, (old, new) in enumerate(zip(left, right)):
            if old != new:
                toggles[col].append(chain[j])
    assert sum(map(len, toggles)) <= 2 * (size - 1)
    outputs = [formula.linear_output(terms, base) for terms, base in zip(toggles, choices[-1])]
    return chain, choices, outputs


def evaluate(rows, values):
    totals = [sum(values[abs(v)] ^ (v < 0) for v in row) for row in rows]
    return all(totals), sum(total % 2 == 0 for total in totals)


def check_blocks(widths):
    formula = Formula()
    blocks = [build_block(formula, b) for b in widths]
    for indices in product(*(range(len(choices)) for _, choices, _ in blocks)):
        assigned = dict(enumerate(formula.constants, start=1))
        for index, (chain, _, _) in zip(indices, blocks):
            for j, name in enumerate(chain[1:-1], start=1):
                assigned[name] = int(j > index)
        for out, a, b, rhs in formula.xors:
            assigned[out] = assigned[a] ^ assigned[b] ^ rhs
        for index, (_, choices, outputs) in zip(indices, blocks):
            assert [assigned[v] for v in outputs] == choices[index]
        assert evaluate(formula.rows, assigned) == (True, len(blocks))
    return len(formula.rows)


def emit_dimacs(rows, variable_count=3):
    return (f"p cnf {variable_count} {len(rows)}\n" +
            "".join(" ".join(f"{v:2d}" for v in row) + " 0\n" for row in rows)).encode("ascii")


def decision_file(triples):
    # Each row excludes exactly the named forbidden triple of input data
    # when the three DIMACS variables are at their unique pinned assignment 000.
    pins = [tuple(-i if bit else i for i, bit in enumerate(a, 1))
            for a in product(range(2), repeat=3) if any(a)]
    rows = pins.copy()
    for xyz in triples:
        for forbidden in BAD_AND:
            rows.append(tuple(-i if b != f else i
                              for i, (b, f) in enumerate(zip(xyz, forbidden), 1)))
    return emit_dimacs(rows)


def chunk_mask(chunk):
    """Return the common satisfying-assignment mask, or None for a malformed row."""
    if len(chunk) % 11:
        return None
    mask = 255
    for i in range(0, len(chunk), 11):
        row = chunk[i:i + 11]
        if row[1::3] != b"123\n" or row[2::3] != b"   " or row[9] != ord("0"):
            return None
        signs = [row[j] for j in (0, 3, 6)]
        if any(ch not in b" -" for ch in signs):
            return None
        forbidden = sum((ch == ord("-")) << bit for bit, ch in enumerate(signs))
        mask &= ~(1 << forbidden)
    return mask


def packed_body_accepts(blob, rows_per_chunk, table):
    header, body = blob.split(b"\n", 1)
    if len(body) % 11 or header != f"p cnf 3 {len(body) // 11}".encode("ascii"):
        return None
    mask = 255
    for i in range(0, len(body), 11 * rows_per_chunk):
        chunk = body[i:i + 11 * rows_per_chunk]
        if chunk not in table:
            table[chunk] = chunk_mask(chunk)
        if table[chunk] is None:
            return None
        mask &= table[chunk]
    return bool(mask)


def check_native_family(s):
    inputs = list(product(range(2), repeat=3 * s))
    files = []
    tables = [{}, {}, {}]
    for data in inputs:
        triples = [data[i:i+3] for i in range(0, len(data), 3)]
        blob = decision_file(triples)
        rows = [tuple(map(int, raw.split()[:-1])) for raw in blob.splitlines()[1:]]
        valid = [bits for bits in product(range(2), repeat=3)
                 if evaluate(rows, dict(enumerate(bits, 1)))[0]]
        assert valid == ([(0, 0, 0)] if all(c == (a & b) for a, b, c in triples) else [])
        for rows_per_chunk, table in enumerate(tables, 1):
            assert packed_body_accepts(blob, rows_per_chunk, table) == bool(valid)
        files.append(int.from_bytes(blob, "little"))
    # Check each coordinate's XOR difference is exactly the same on every edge.
    for j in range(3 * s):
        flip = 1 << j
        delta = files[0] ^ files[flip]
        assert delta != 0
        assert all((value ^ files[i ^ flip]) == delta for i, value in enumerate(files))
    assert len({len(decision_file([x] * s)) for x in product(range(2), repeat=3)}) == 1


def check_addition_graph():
    checked = 0
    for width in range(1, 6):
        limit = 1 << width
        low_mask = (limit >> 1) - 1
        for a, b, d in product(range(limit), repeat=3):
            carry = a ^ b ^ d
            x, y = (a ^ carry) & low_mask, (b ^ carry) & low_mask
            z = ((carry >> 1) ^ carry) & low_mask
            pin = carry & 1
            assert (not pin and z == x & y) == (d == (a + b) % limit)
            recovered = pin
            for i in range(width - 1):
                next_bit = ((recovered ^ z) >> i) & 1
                recovered |= next_bit << (i + 1)
            assert recovered == carry
            assert ((x ^ recovered) & low_mask) == (a & low_mask)
            assert ((y ^ recovered) & low_mask) == (b & low_mask)
            checked += 1
    print(f"Verified the invertible carry coordinates on all {checked} word triples through width five.")


def check_disjoint_cores():
    core_rows = [tuple((-1 if b else 1) * (4 + j) for j, b in enumerate(bits))
                 for bits in product(range(2), repeat=3)]
    full = (1 << 64) - 1
    row_masks = {}

    def direct_mask(body):
        mask = full
        for line in body.splitlines():
            if line not in row_masks:
                literals = tuple(map(int, line.split()))
                assert literals[-1] == 0
                row_masks[line] = sum(
                    1 << u for u in range(64)
                    if any(bool(u & (1 << (abs(v) - 1))) == (v > 0) for v in literals[:-1])
                )
            mask &= row_masks[line]
        return mask

    examples = 0
    chunk_table = {}
    for subset in range(256):
        rows = [row for j, row in enumerate(core_rows) if subset & (1 << j)]
        core_body = emit_dimacs(rows).split(b"\n", 1)[1]
        original_header = f"p cnf 6 {len(rows)}".encode("ascii")
        original = original_header + b"\n" + core_body
        for triple in product(range(2), repeat=3):
            guard = decision_file([triple])
            guard_body = guard.split(b"\n", 1)[1]
            combined = (f"c guard 1\np cnf 6 {11 + len(rows)}\n".encode("ascii")
                        + guard_body + core_body)
            comment, header, body = combined.split(b"\n", 2)
            width = int(comment.split()[-1])
            guard_count = 7 + 4 * width
            total = int(header.split()[-1])
            prefix, suffix = body[:11 * guard_count], body[11 * guard_count:]
            recovered = f"p cnf 6 {total - guard_count}\n".encode("ascii") + suffix
            assert recovered == original
            checked_prefix = f"p cnf 3 {guard_count}\n".encode("ascii") + prefix
            prefix_ok = packed_body_accepts(checked_prefix, 2, chunk_table)
            assert prefix_ok is not None
            assert bool(direct_mask(body)) == (prefix_ok and bool(direct_mask(suffix)))
            examples += 1
    print(f"Verified the scan and recovered the original core on {examples} combined files.")


def check_scalar_sat_files():
    checked = 0

    def signed(bit):
        return -1 if bit else 1

    for width in range(2, 9):
        files = []
        for word in range(1 << (width + 1)):
            x, y = word >> 1, word & 1
            bits = [(x >> i) & 1 for i in range(width)]
            rows = [(-1,), (signed(y), *(signed(b) for b in bits))]
            rows.extend((signed(1 - y), signed(1 - b)) for b in bits)
            blob = emit_dimacs(rows, variable_count=1)
            header, *body = blob.splitlines()
            assert header == f"p cnf 1 {width + 2}".encode("ascii")
            parsed = [tuple(map(int, row.split())) for row in body]
            assert all(row[-1] == 0 for row in parsed)
            models = [u for u in (0, 1) if all(
                any((lit > 0) == bool(u) for lit in row[:-1]) for row in parsed)]
            assert models == ([0] if y == (x == 0) else [])
            files.append(int.from_bytes(blob, "little"))
            checked += 1
        for i in range(width + 1):
            delta = files[0] ^ files[1 << i]
            assert delta and all((file ^ files[j ^ (1 << i)]) == delta
                                 for j, file in enumerate(files))
    print(f"Verified both verdicts and every affine byte difference on {checked} one-variable files.")


def exact_one_error_template(s):
    """Affine forms are bit masks. Bit zero is the constant term."""
    if s < 1:
        raise ValueError("at least one AND coordinate is required")
    visible = 3 * s
    bank_size = 4 ** (s - 1)
    a, b, c = (1 << j for j in (1, 2, 3))
    starts = [c, c ^ b]
    ends = [c ^ 1 ^ a, c ^ b ^ a]
    raw_count = 2 * (bank_size - 1)
    raw_first = visible + 1
    banks = []
    for t in range(2):
        internal = [1 << (raw_first + t * (bank_size - 1) + j)
                    for j in range(bank_size - 1)]
        banks.append([starts[t], *internal, ends[t]])

    # Each switch weight is the XOR difference of two consecutive chain bits.
    # Read out the other triples in (x,y,z) order, one triple per coordinate.
    equations = [1 << (4 + j) for j in range(3 * (s - 1))]
    for bank in banks:
        for j, (old, new) in enumerate(zip(bank, bank[1:])):
            digits = [(j >> (2 * i)) & 3 for i in range(s - 1)]
            for i, pair in enumerate(digits):
                x, y = pair & 1, pair >> 1
                for offset, bit in enumerate((x, y, x & y)):
                    if bit:
                        equations[3 * i + offset] ^= old ^ new

    # Solve for pivots among internal chain bits. If an input-only equation
    # survived, some visible vectors would have no affine parametrization.
    pivots = {}
    for row in equations:
        while row.bit_length() > raw_first:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row ^ (1 << j)
                break
            row ^= (1 << j) | pivots[j]
        else:
            assert row == 0
    assert len(pivots) == len(equations)

    forms = [1 << j for j in range(raw_first)]
    next_bit = raw_first

    def substitute(mask):
        result = 0
        while mask:
            one = mask & -mask
            result ^= forms[one.bit_length() - 1]
            mask ^= one
        return result

    for j in range(raw_first, raw_first + raw_count):
        if j in pivots:
            forms.append(substitute(pivots[j]))
        else:
            forms.append(1 << next_bit)
            next_bit += 1
    clauses = [(1 ^ substitute(old), substitute(new), 0)
               for bank in banks for old, new in zip(bank, bank[1:])]
    return clauses, next_bit - raw_first


def audit_exact_minimum():
    for s in (1, 2):
        rows, free = exact_one_error_template(s)
        assert len(rows) == 2 * 4 ** (s - 1)
        for data in range(1 << (3 * s)):
            expected = all(((data >> (3*i + 2)) & 1) ==
                           (((data >> (3*i)) & 1) & ((data >> (3*i + 1)) & 1))
                           for i in range(s))
            lifts = 0
            for aux in range(1 << free):
                word = 1 | data << 1 | aux << (3*s + 1)
                counts = [sum((word & mask).bit_count() % 2 for mask in row) for row in rows]
                if all(counts):
                    assert sum(n % 2 == 0 for n in counts) == 1
                    lifts += 1
            assert lifts == int(expected)
    for s in (3, 4):
        rows, free = exact_one_error_template(s)
        assert len(rows) == 2 * 4 ** (s - 1) and free >= 0
    print("Exact affine constructions use 2, 8, 32, 128 clauses; all lifts checked for widths 1 and 2.")


if __name__ == "__main__":
    audit_exact_minimum()
    check_addition_graph()
    check_disjoint_cores()
    check_scalar_sat_files()
    for widths in [(1,), (2,), (3,), (1, 2), (2, 2)]:
        print("block widths", widths, "clauses", check_blocks(widths))
    for s in (1, 2, 3):
        check_native_family(s)
    print("Verified all 584 DIMACS inputs through three coordinates and every input-bit edge.")
