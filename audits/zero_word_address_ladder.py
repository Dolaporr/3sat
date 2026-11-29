"""Exercise native opcode invariants and the matching fixed-label comparison programs."""
from itertools import combinations, product

from ramsey_dimacs_word_audit import OPS, calculate


DIVISION = ('div_zero', 'div_ones', 'rem_zero', 'rem_numerator')


def values(a, b, width):
    cap = (1 << width) - 1
    if b:
        quotient, remainder = divmod(a, b)
        division = (quotient, quotient, remainder, remainder)
    else:
        division = (0, cap, 0, a)
    return (*calculate(a, b, width), *division)


def check_opcodes():
    checks = 0
    for width in range(1, 12):
        modulus = 1 << width
        base = values(0, 0, width)
        for value in range(1, modulus):
            left = values(0, value, width)
            right = values(value, 0, width)
            diag = values(value, value, width)
            for op, origin, a, b, c in zip((*OPS, *DIVISION), base, left, right, diag, strict=True):
                stock = {0, 1, modulus - 1, value, (-value) % modulus}
                assert a in stock and b in stock, (width, value, op)
                assert origin in (a, b, c) or (
                    origin == 0 and value in (a, b, c)
                ), (width, value, op)
                checks += 1
    return checks


def program(m, k, stock):
    """Integers are immediate data. Strings name registers. A failed test jumps to NO."""
    code = []
    for j in range(m):
        if j < stock:
            addr = j + 2
        else:
            last = stock + 1 if j == stock else "ptr"
            code.append(("add", "ptr", last, 1))
            addr = "ptr"

        full = j < (m // (k + 1)) * (k + 1)
        dest = "anchor" if full and j % (k + 1) == 0 else "word"
        code.append(("load", dest, addr))
        if dest == "word":
            code.append(("test", "word", "anchor" if full else 0))
    return code


def run(code, memory, modulus):
    registers = {}
    def value(operand):
        return operand if isinstance(operand, int) else registers[operand]

    for steps, instruction in enumerate(code, 1):
        op, *args = instruction
        if op == "add":
            target, a, b = args
            registers[target] = (value(a) + value(b)) % modulus
        elif op == "load":
            target, address = args
            registers[target] = memory[value(address)]
        else:
            a, b = args
            if value(a) != value(b):
                return False, steps
    return True, len(code)


def check_programs():
    runs = 0
    for m in range(1, 8):
        modulus = 1 << (2 * (m + 2)).bit_length()
        interval = set(range(2, m + 2))
        for k in range(1, m + 1):
            for stock in range(m + 1):
                code = program(m, k, stock)
                literals = {0, 1}
                for ins in code:
                    literals.update(arg for arg in ins[1:] if isinstance(arg, int))
                avail = {a for a in interval if a in literals or (-a) % modulus in literals}
                assert len(avail) == stock
                center = dict.fromkeys(interval, 0)
                assert run(code, center, modulus) == (
                    True, 3 * m - stock - m // (k + 1)
                )
                for count in range(1, k + 1):
                    for cells in combinations(interval, count):
                        for words in product((1, modulus - 1), repeat=count):
                            memory = center | dict(zip(cells, words, strict=True))
                            assert not run(code, memory, modulus)[0]
                            runs += 1
    return runs


def pack(values, bits, width):
    integer = sum(value << (bits * i) for i, value in enumerate(values))
    count = (len(values) * bits + width - 1) // width
    return [(integer >> (i * width)) % (1 << width) for i in range(count)]


def binary_cnf(m, width):
    rows = [(1, 2, 3)] * (m * width)
    for forced in (1, -2, -3):
        rows.extend((forced, a, b) for a, b in product((4, -4), (5, -5)))
    data = [5, len(rows)]
    for position in range(3):
        data.extend(pack([int(row[position] < 0) for row in rows], 1, width))
    for position in range(3):
        data.extend(pack([abs(row[position]) - 1 for row in rows], 3, width))
    return data


def satisfiable(data, width):
    """Decode the entire physical file, including the three ID planes."""
    variables, count = data[:2]
    pos = 2
    planes = []
    for bits in (1, 1, 1, (variables - 1).bit_length(),
                 (variables - 1).bit_length(), (variables - 1).bit_length()):
        words = (count * bits + width - 1) // width
        packed = sum(data[j + pos] << (width * j) for j in range(words))
        planes.append([(packed >> (bits * i)) % (1 << bits) for i in range(count)])
        pos += words
    assert pos == len(data)
    rows = tuple(zip(*planes, strict=True))
    return any(all(any(((assignment >> row[j + 3]) & 1) != row[j]
                       for j in range(3)) for row in rows)
               for assignment in range(1 << variables))


def check_binary_cnf():
    runs = 0
    for width in (8, 9, 10):
        for m in range(1, 7):
            data = binary_cnf(m, width)
            assert max(len(data), max(data)) < (1 << width)
            assert data[2: m + 2] == [0] * m
            assert satisfiable(data, width)
            for nonzero in (1, 1 << (width - 1), (1 << width) - 1):
                for mask in range(1, 1 << m):
                    mutated = data.copy()
                    for j in range(m):
                        if (mask >> j) & 1:
                            mutated[2 + j] = nonzero
                    assert not satisfiable(mutated, width)
                    runs += 1
    return runs


if __name__ == "__main__":
    print(f"{check_opcodes()} opcode pairs checked across widths 1–11")
    print(f"{check_programs()} noncentral promise executions checked, plus center clocks")
    print(f"{check_binary_cnf()} full binary proper-3-CNF edits decoded and solved")
