"""Check the exact five-instruction DIMACS selector promise at 16-bit word width."""

import struct
from itertools import product


DATA = tuple(0x0930 + i for i in range(1, 6))
SENTINEL = 0x0939
VARIABLES = (1, 2, 3, 11, 12, 13, 14, 15, 18, 19)


def render(index, orientation, bits, z):
    buf = bytearray(b"p cnf 19 17\n")
    for values in list(product((0, 1), repeat=3))[1:]:
        literals = [str(-v if truth else v) for v, truth in enumerate(values, start=1)]
        buf.extend((" ".join(literals) + " 0\n").encode())
    for i, bit in enumerate(bits):
        buf.extend((f"{' ' if bit else '-'}{11 + i} 1 2 0\n").encode())
    buf.extend(b"18 19 1 0\n-18 -19 1 0\n")
    buf.extend(b"c ")
    buf.extend(b"." * (2 * DATA[0] - len(buf)))
    for i, bit in enumerate(bits):
        assert len(buf) == 2 * DATA[i]
        buf.extend(f"{8 + bit} ".encode())
    buf.extend(b"\n")
    # The next row's first digit immediately precedes the sentinel word.
    gap = 2 * SENTINEL - 1 - len(buf)
    assert gap >= 2
    buf.extend(b"c" + b"." * (gap - 2) + b"\n")
    buf.extend(f"1{8 + z} 1 2 0\n".encode())
    directions = (index + 1, 9) if orientation == 0 else (9, index + 1)
    selector_fields = []
    for sign in (b"", b"-"):
        pair = []
        for digit in directions:
            if (len(buf) + len(sign) + 1) % 2:
                buf.extend(b" ")
            buf.extend(sign + b"1")
            pair.append(len(buf) // 2)
            buf.extend(bytes((48 + digit, 9)))
        selector_fields.append(pair)
        buf.extend(b"1 0\n")
    return bytes(buf), selector_fields


def literal_masks():
    masks = {v: 0 for v in VARIABLES}
    for j, assignment in enumerate(product((0, 1), repeat=len(VARIABLES))):
        for v, val in zip(VARIABLES, assignment):
            masks[v] |= val << j
    full = (1 << (1 << len(VARIABLES))) - 1
    return full, {**masks, **{-v: full ^ val for v, val in masks.items()}}


def satisfiable(blob, full, masks):
    feasible = full
    clauses = 0
    for line in blob.decode("ascii").splitlines():
        if not line.strip() or line.startswith(("c", "p")):
            continue
        *lits, zero = map(int, line.split())
        assert zero == 0 and len(lits) == len(set(map(abs, lits))) == 3
        a, b, c = lits
        feasible &= masks[a] | masks[b] | masks[c]
        clauses += 1
    assert clauses == 17
    return bool(feasible)


def partitions(column, indices):
    groups = {}
    for i in indices:
        groups.setdefault(column[i], []).append(i)
    return groups.values()


def monochrome(indices, labels):
    return all(labels[i] == labels[indices[0]] for i in indices)


def two_queries_suffice(columns, labels):
    def one_query(group):
        return monochrome(group, labels) or any(
            all(monochrome(part, labels) for part in partitions(col, group))
            for col in columns)

    return any(all(one_query(part) for part in partitions(col, range(len(labels))))
               for col in columns)


def fixed_load_schedules(memory, labels):
    # Direct loads of constants add no information. A later load indexed by
    # that constant is already present among direct loads. All earlier loaded
    # tables stay available, ignoring the register-allocation constraint.
    columns = {col for col in zip(*memory) if min(col) != max(col)}
    assert not two_queries_suffice(columns, labels)
    indirect = {}

    def through(col):
        if col not in indirect:
            indirect[col] = tuple(row[a] if a < len(row) else 0
                                  for row, a in zip(memory, col))
        return indirect[col]

    states = {frozenset()}
    counts = []
    for depth in range(1, 4):
        expanded = set(states)
        for state in states:
            options = columns | {through(col) for col in state}
            for option in options:
                if min(option) != max(option):
                    expanded.add(state | {option})
        states = expanded
        for state in states:
            if not state:
                continue
            by_registers = {}
            for row, output in zip(zip(*state), labels):
                if by_registers.setdefault(row, output) != output:
                    break
            else:
                raise AssertionError(f"verdict determined after {depth} LOADs")
        counts.append(len(states))
    return len(columns), counts


def main():
    full, masks = literal_masks()
    memory, padded_memory, labels = [], [], []
    cases = 0
    for index, orientation, bits in product(range(5), range(2), product((0, 1), repeat=5)):
        pair = []
        for z in (0, 1):
            blob, fields = render(index, orientation, bits, z)
            pair.append(blob)
            assert 2 ** 15 < 8 * len(blob) + 2 <= 2 ** 16
            padded = blob + b"\0" * (len(blob) % 2)
            words = struct.unpack("<" + "H" * (len(padded) // 2), padded)
            u, v = fields[0]
            assert {words[u], words[v]} == {DATA[index], SENTINEL}
            assert [words[a] for a in fields[1]] == [words[u], words[v]]
            result = words[words[u]] != words[words[v]]
            assert result == bool(bits[index] ^ z) == satisfiable(blob, full, masks)
            if not z:
                memory.append(words)
                labels.append(result)
            longer = blob + b" "
            assert len(longer) == len(blob) + 1
            assert 2 ** 15 < 8 * len(longer) + 2 <= 2 ** 16
            padded_words = struct.unpack("<" + "H" * ((len(longer) + 1) // 2),
                                         longer + b"\0" * (len(longer) % 2))
            assert (padded_words[padded_words[u]] != padded_words[padded_words[v]]) == result
            assert satisfiable(longer, full, masks) == result
            if not z:
                padded_memory.append(padded_words)
            cases += 1
        assert len(pair[0]) == len(pair[1])
        diffs = [(i, a ^ b) for i, (a, b) in enumerate(zip(*pair)) if a != b]
        assert diffs == [(2 * SENTINEL, 1)]
    columns, counts = fixed_load_schedules(memory, labels)
    assert fixed_load_schedules(padded_memory, labels) == (columns, counts)
    print(f"{cases} proper DIMACS files, {len(pair[0])} bytes each, {len(memory)} single-bit pairs")
    print(f"{columns} nonconstant direct word tables and {counts} retained states through three LOADs")


if __name__ == "__main__":
    main()
