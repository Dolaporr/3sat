"""Check mixed-word proper DIMACS and two independent receiver-private replays."""

from itertools import product


def forms(x, y, bits):
    first = second = 0
    for shift in range(0, bits, 2):
        u, v = (x >> shift) & 3, (y >> shift) & 3
        transformed = ((v & 1) ^ (v >> 1)) | ((v & 1) << 1)
        # With a two-bit word printed MSB first, J(a,b)=(b,a XOR b).
        first ^= (u & v).bit_count() % 2
        second ^= (u & transformed).bit_count() % 2
    return first, second


def verdict(x, y, bits, offsets, core):
    a, b = forms(x, y, bits)
    return ((a ^ offsets[0]) + (b ^ offsets[1]) + core) >= 2


def make_file(x, y, offsets, core):
    k, blocks, word_bytes, file_bytes = 2, 2, 4, 32768
    clauses = []

    def pin(var, bit):
        for d, e in product((-1, 1), repeat=2):
            clauses.append(((var if bit else -var, d, 2 * e), False))

    def name(namespace, u, v):
        return int(f"{namespace}{u:02b}{v:02b}")

    def xor_gate(a, b, c):
        for left, right in product((0, 1), repeat=2):
            clauses.append(((-a if left else a, -b if right else b,
                             c if left != right else -c), True))

    pin(3, False)
    pin(4, core)
    for u, v in product(range(4), repeat=2):
        local = forms(u, v, k)
        for flag in range(2):
            pin(name(7 + flag, u, v), local[flag])
    for flag in range(2):
        start = 10 + 10 * flag
        pin(start, offsets[flag])
        for i in range(blocks):
            shift = k * i
            u, v = (x >> shift) & 3, (y >> shift) & 3
            xor_gate(start + i, name(7 + flag, u, v), start + i + 1)
    for a, b in ((12, 22), (12, 4), (22, 4)):
        clauses.append(((a, b, 3), False))

    ceiling = max(abs(v) for row, _ in clauses for v in row)
    data = bytearray(f"p cnf {ceiling} {len(clauses)}\n".encode())
    alice, bob = set(), set()
    for row, contains_private in clauses:
        for literal in row:
            data.extend(b" ")
            token = str(literal).encode()
            if contains_private and abs(literal) >= 70000:
                split = len(token) - k
                data.extend(b" " * (2 * word_bytes + (-len(data) - split) % word_bytes))
                boundary = len(data) + split
                assert boundary % word_bytes == 0
                alice.add(boundary // word_bytes - 1)
                bob.add(boundary // word_bytes)
            data.extend(token)
        data.extend(b" 0\n")
    assert len(data) <= file_bytes and not alice.intersection(bob)
    data.extend(b" " * (file_bytes - len(data)))
    assert word_bytes == 2 * (((8 * len(data) + 1).bit_length() + 15) // 16)
    return bytes(data), alice, bob


def solve_serialized(data, dummies):
    header, body = data.split(b"\n", 1)
    _, _, max_name, clause_count = header.split()
    clauses = [list(map(int, line.split())) for line in body.rstrip().splitlines()]
    assert len(clauses) == int(clause_count)
    assignment = {1: dummies[0], 2: dummies[1]}
    for *row, end in clauses:
        assert end == 0 and len(row) == len({abs(v) for v in row}) == 3
        assert max(abs(v) for v in row) <= int(max_name)
        if any(abs(v) in assignment and assignment[abs(v)] == (v > 0) for v in row):
            continue
        missing = [v for v in row if abs(v) not in assignment]
        if not missing:
            return False
        if len(missing) == 1:
            assignment[abs(missing[0])] = missing[0] > 0
    # After fixing the two padding variables, all gates in this ordered
    # template propagate. This makes the return value exact for these files.
    assert all(abs(v) in assignment for row in clauses for v in row[:-1])
    return all(any(assignment[abs(v)] == (v > 0) for v in row[:-1])
               for row in clauses)


def files_audit():
    checked = 0
    for core, c0, c1 in product((0, 1), repeat=3):
        offsets = (c0, c1)
        template, alice, bob = make_file(0, 0, offsets, core)
        a_values = [make_file(x, 0, offsets, core)[0] for x in range(16)]
        b_values = [make_file(0, y, offsets, core)[0] for y in range(16)]
        public = bytearray(template)
        for addr in alice | bob:
            public[4 * addr:4 * addr + 4] = bytes(4)
        for x, y in product(range(16), repeat=2):
            output, a_sites, b_sites = make_file(x, y, offsets, core)
            assert (a_sites, b_sites) == (alice, bob)
            stitched = bytearray(public)
            for sites, source in ((alice, a_values[x]), (bob, b_values[y])):
                for addr in sites:
                    stitched[4 * addr:4 * addr + 4] = source[4 * addr:4 * addr + 4]
            assert bytes(stitched) == output
            for dummies in product((False, True), repeat=2):
                assert solve_serialized(output, dummies) == verdict(x, y, 4, offsets, core)
            checked += 1
    return checked


def replay_audit():
    owners = (0, 1, 0, 1)

    def outgoing(private, past):
        if len(past) == 0:
            return private >> 1
        if len(past) == 1:
            return (private >> past[0]) & 1
        if len(past) == 2:
            return (private & 1) ^ past[1]
        x = (past[0] << 1) | (past[2] ^ past[1])
        return int(verdict(x, private, 2, (0, 0), 1))

    def predict(private, past):
        return ((private >> (sum(past) % 2)) ^ len(past)) & 1

    def replay(owner, private, errors):
        past = []
        for i, sender in enumerate(owners):
            if owner == sender:
                past.append(outgoing(private, past))
            else:
                past.append(predict(private, past) ^ ((errors >> i) & 1))
        return past

    checked = 0
    for x, y in product(range(4), repeat=2):
        past, mistakes = [], 0
        for i, owner in enumerate(owners):
            bit = outgoing((x, y)[owner], past)
            mistakes |= (bit ^ predict((y, x)[owner], past)) << i
            past.append(bit)
        for errors in range(16):
            left, right = replay(0, x, errors), replay(1, y, errors)
            assert (left == right) == (errors == mistakes)
            if left == right:
                assert left == past
            checked += 1
    return checked


if __name__ == "__main__":
    print(f"{files_audit()} parsed SAT files on every choice of the padding bits; "
          f"{replay_audit()} private replay and joint error-mask tests")
