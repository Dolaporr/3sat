"""Execute the sparse pulse comparison after bank-local SAT template parsing."""

from itertools import product
from operator import add, and_, eq, lshift, or_, rshift, sub


REGISTERS = ("i", "shift", "packet", "address", "value", "chunk", "active",
             "one", "expected", "aggregate", "payload")
OPERATIONS = {"add": add, "sub": sub, "shl": lshift, "shr": rshift, "eq": eq,
              "and": and_, "or": or_}


def kernel(width, symbol_bits, group_bits, count):
    # These literals are public parameters. The instruction count is fixed.
    p_log = width.bit_length() - 1
    p = 1 << p_log
    packets = max(1, (1 << group_bits) // p)
    split = 1 << (width - 1)
    program, labels = [], {}

    def emit(*instructions):
        program.extend(instructions)

    def pulse(base, destination):
        emit(("add", "address", base, "i"), ("load", "value", "address"),
             ("shr", "value", "value", "shift"),
             ("and", "value", "value", (1 << group_bits) - 1),
             ("shr", "chunk", "value", p_log),
             ("eq", "active", "chunk", "packet"),
             ("sub", "active", 0, "active"),
             ("and", "chunk", "value", p - 1),
             ("shl", "one", 1, "chunk"),
             ("and", destination, "one", "active"))

    def clear_private(keep=()):
        for register in REGISTERS[3:]:
            if register not in keep:
                emit(("mov", register, 0))

    labels["send"] = len(program)
    pulse(0, "payload")
    clear_private(("payload",))
    emit(("store", split + count, "payload"))  # First foreign access.
    pulse(split, "expected")
    emit(("eq", "active", "expected", "payload"),
         ("sub", "active", 1, "active"),
         ("load", "aggregate", split + count + 1),
         ("or", "aggregate", "aggregate", "active"),
         ("store", split + count + 1, "aggregate"))
    clear_private()
    emit(("store", count, "payload"),  # Return to Alice with empty payload.
         ("add", "packet", "packet", 1), ("blt", "packet", packets, "send"),
         ("mov", "packet", 0), ("add", "shift", "shift", group_bits),
         ("blt", "shift", symbol_bits, "send"), ("mov", "shift", 0),
         ("add", "i", "i", 1), ("blt", "i", count, "send"),
         ("load", "aggregate", split + count + 1), ("halt", "aggregate"))
    return program, labels


def execute(width, program, labels, xs, ys):
    mask = (1 << width) - 1
    split = 1 << (width - 1)
    memory = dict(enumerate(xs))
    memory.update((split + i, value) for i, value in enumerate(ys))
    registers = dict.fromkeys(REGISTERS, 0)
    owner = pc = steps = 0
    packets = []

    def value(operand):
        return registers[operand] if isinstance(operand, str) else operand

    while True:
        step = program[pc]
        op = step[0]
        steps += 1
        if op == "halt":
            return packets, value(step[1]), steps
        if op == "blt":
            pc = labels[step[3]] if value(step[1]) < value(step[2]) else pc + 1
            continue
        if op in ("load", "store"):
            address = value(step[2] if op == "load" else step[1])
            assert 0 <= address <= mask
            new_owner = int(address >= split)
            if owner != new_owner:
                packets.append((new_owner, pc, address, tuple(registers.values())))
                owner = new_owner
            if op == "load":
                registers[step[1]] = memory.get(address, 0)
            else:
                memory[address] = value(step[2])
        else:
            a = value(step[2])
            result = a if op == "mov" else OPERATIONS[op](a, value(step[3]))
            registers[step[1]] = result & mask
        pc += 1


def audit(width, symbol_bits, count, group_bits):
    p = 1 << (width.bit_length() - 1)
    groups = (symbol_bits + group_bits - 1) // group_bits
    per_group = max(1, (1 << group_bits) // p)
    program, labels = kernel(width, symbol_bits, group_bits, count)
    reference, _, _ = execute(width, program, labels, [0] * count, [0] * count)
    assert len(reference) == 2 * count * groups * per_group + 1
    runs = handoffs = 0
    for xs in product(range(1 << symbol_bits), repeat=count):
        for ys in product(range(1 << symbol_bits), repeat=count):
            actual, verdict, steps = execute(width, program, labels, xs, ys)
            assert verdict == (xs != ys) and len(actual) == len(reference)
            assert steps <= 60 * count * groups * per_group + 2
            misses = 0
            pulses = []
            for (owner, pc, address, fields), public in zip(actual, reference):
                assert (owner, pc, address) == public[:3]
                # Every register except payload must agree with a public
                # all-zero reference run. The payload predictor says zero.
                assert fields[:-1] == public[3][:-1]
                misses += fields[-1].bit_count()
                if owner == 0:
                    assert fields[-1] == 0
                elif program[pc][0] == "store":
                    pulses.append(fields[-1])
            assert misses == count * groups
            for i, original in enumerate(xs):
                recovered = 0
                for group in range(groups):
                    start = (i * groups + group) * per_group
                    words = pulses[start:start + per_group]
                    unary = sum(word << (j * p) for j, word in enumerate(words))
                    assert unary.bit_count() == 1
                    recovered |= (unary.bit_length() - 1) << (group * group_bits)
                assert recovered == original
            runs += 1
            handoffs += len(actual)
    return runs, handoffs


def main():
    runs = handoffs = 0
    for width, bits, count in ((7, 4, 1), (8, 4, 1), (8, 2, 2)):
        for group_bits in {min(bits, width.bit_length() - 1), bits}:
            n, packets = audit(width, bits, count, group_bits)
            runs += n
            handoffs += packets
    print(f"{runs} exhaustive comparisons and {handoffs} full controller handoffs")


if __name__ == "__main__":
    main()
