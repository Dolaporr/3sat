"""Check real DIMACS bytes and each marked-word edit at a test word width."""
from itertools import product

from hamming_verdict_projection_audit import dpll


def line(clause):
    return (' '.join(map(str, clause)) + ' 0\n').encode('ascii')


def rail(a, positive):
    return int(('6' if positive else '7') + str(a))


def fixture(core, m, order, word_bytes=16):
    # Choose enough full words for short test cores. The asymptotic construction
    # fixes M by N first; these stand-alone physical tests use M = 18m + 5.
    total_words = 18*m + 5
    pins = [(literal, a, b) for literal in (-1, -2, 3, 5, -7)
            for a, b in product((4, -4), (9, -9))]
    transformed = []
    for clause in core:
        transformed.append(tuple(rail(abs(a), a > 0) for a in clause))
        for a in clause:
            transformed.append((-6, -rail(abs(a), True), -rail(abs(a), False)))
    ys = [3, *(int('8' + str(i)) for i in range(1, m)), 6]
    top = max(max(abs(a) for c in pins + transformed for a in c), max(ys))
    data = f'p cnf {top} {20 + 4*len(core) + 2*m}\n'.encode()
    data += b''.join(map(line, pins + transformed))
    begin = (total_words - 9*m)*word_bytes
    assert len(data) < begin
    data = bytearray(data.ljust(begin, b' '))
    edits = []
    for i, (left, right) in enumerate(zip(ys, ys[1:])):
        for literal in (-left, right):
            slot = str(literal).encode().rjust(4*word_bytes, b' ')
            assert slot[0] == 32 and len(slot) == 4*word_bytes
            data.extend(slot)
        start = len(data)
        suffix = b' 1 0\n 3 ' + (b'2 1' if (order >> i) & 1 else b'1 2') + b' 0\n'
        data.extend(suffix.ljust(word_bytes, b' '))
        edits.append((start + 1, start + suffix.index(b'\n') + 2))
    assert len(data) == total_words*word_bytes
    return bytes(data), edits


def decision(data):
    header, *clauses = data.splitlines()
    _, kind, maximum, count = header.split()
    assert kind == b'cnf'
    rows = []
    for raw in clauses:
        fields = tuple(map(int, raw.split()))
        if not fields:
            continue
        assert len(fields) == 4 and fields[3] == 0
        row = fields[:3]
        names = {abs(a) for a in row}
        assert len(names) == 3 and 0 not in names and max(names) <= int(maximum)
        rows.append(row)
    assert int(count) == len(rows)
    return dpll(rows)


def main():
    cores = [
        [(1, 2, 3)],
        [tuple(i*s for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)],
        [(-1001, 21, 2), (1001, 21, -2), (-1001, 21, 2)],
    ]
    trials = 0
    mixed = 0
    for core in cores:
        base = dpll(core)
        for m in (8, 12):
            for pattern in (0, (1 << m)-1, 0x555):
                data, edits = fixture(core, m, pattern)
                assert decision(data) == base
                for start, contradiction in edits:
                    assert start % 16 == 1 and contradiction // 16 == start // 16
                    for offset, verdict in ((start, True), (contradiction, False)):
                        assert data[offset] == (ord('1') if offset == start else ord('3'))
                        replacement = data[:offset] + bytes([data[offset] ^ 4]) + data[offset+1:]
                        assert decision(replacement) == verdict
                        trials += 1
                for choices in product((0, 1), repeat=4):
                    changed = bytearray(data)
                    for bit, address in zip(choices, (*edits[0], *edits[-1])):
                        changed[address] ^= 4*bit
                    u, v, r, t = choices
                    assert decision(bytes(changed)) == (not (v or t) and (base or u or r))
                    mixed += 1
                assert all(int.from_bytes(data[i:i+16], endian) > len(data)//16
                           for i in range(0, len(data), 16) for endian in ('little', 'big'))
    print(f'{trials} single-bit edits and {mixed} mixed edit patterns checked on both verdicts')


if __name__ == '__main__':
    main()
